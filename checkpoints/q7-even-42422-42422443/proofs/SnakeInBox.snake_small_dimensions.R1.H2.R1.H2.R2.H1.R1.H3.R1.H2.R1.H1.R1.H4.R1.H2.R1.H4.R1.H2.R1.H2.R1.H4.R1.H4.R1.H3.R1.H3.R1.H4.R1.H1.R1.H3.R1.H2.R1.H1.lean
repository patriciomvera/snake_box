import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s26678 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 9150621006130030886998) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 8560009904213916385294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1663147)) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 846758100450377748) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 7674638250666331865110) (lf 1744981) (lf 1744981)) (lf 974899)) (node (node (lf 120407194820747) (lf 7600896326860307644468) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511308765289750265880) (lf 1044959919126413348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 8560289137286418513952) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007675)) (node (node (lf 122606218076303) (lf 136353267253326) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161584323) (lf 1022435876628267088) (lf 14161584323) (lf 14161584323)) (lf 1859779) (lf 3162391))) (node (node (node (lf 335897) (lf 3178841) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 139654889193596) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 8191345238716696985614) (lf 1695823) (lf 1695823)) (lf 16980484325)) (node (node (lf 1243039680132481045) (lf 7896134291938117009438) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 93091568025198314593337380) (lf 846759199962005526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 972894631594852500) (lf 8191210135125922136086) (lf 972894631594852500) (lf 972894631594852500)) (lf 8389599349)) (node (node (lf 12684894349) (lf 8412670159695316156468) (lf 12684894349) (lf 12684894349)) (node (lf 94905178115550791936065562) (lf 1022425978875985968) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605909) (lf 8560289146082511536176) (lf 68725718605909) (lf 68725718605909)) (lf 1139548160517701820)) (node (node (lf 158331889188880) (lf 138553901154406) (lf 158331889188880) (lf 158331889188880)) (node (lf 15369609413) (lf 6493929530858903093260) (lf 15369609413) (lf 15369609413)) (lf 9076843046387410583718) (lf 3227941))) (node (node (node (lf 42334217707533) (lf 3457381) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 1022421578413490188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 7305703368091958116372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1974511)) (node (node (lf 100066162565266) (lf 9150611968144450551838) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638441930775) (lf 1022424877887946778) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 7674674281662374150170) (lf 135804250415255) (lf 135804250415255)) (lf 8523800631)) (node (node (lf 34636831121435) (lf 8486466144289054965814) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860077) (lf 1022424880169648188) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 8117540273311982485564) (lf 69825364451415) (lf 69825364451415)) (lf 8523817073)) (node (node (lf 99517413499043) (lf 8043744299713359953998) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630405) (lf 5903624714399380570126) (lf 1630405) (lf 1630405)) (lf 132506789404901) (lf 3408183))) (node (node (node (lf 13892706443) (lf 3482023) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369614) (lf 846754801915494414) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6107603027) (lf 7231817313704694988822) (lf 6107603027) (lf 6107603027)) (lf 132507191877809)) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 1022435873407041568) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549287205854937112) (lf 8191147090228696973344) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 8121032793)) (node (node (lf 52231030431767) (lf 113262180548666) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705567) (lf 972881979761164350) (lf 69823216705567) (lf 69823216705567)) (lf 140202699579599) (lf 3244301)) (node (node (lf 15503515811) (lf 117661971955796) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 5903651735997144842254) (lf 13758980291) (lf 13758980291)) (lf 811051) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 138553095848026) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 6936804512115580141582) (lf 121509793849541) (lf 121509793849541)) (lf 7584194637)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1022431474555158548) (lf 12550856883) (lf 12550856883)) (node (lf 51132995510293) (lf 6936804516513626652694) (lf 51132995510293) (lf 51132995510293)) (lf 111830139851395718072385586)) (node (node (lf 10805797005) (lf 1474612) (lf 10805797005) (lf 10805797005)) (node (lf 136351858475188) (lf 1022421580158320678) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610379350171) (lf 8560145024297365651492) (lf 122610379350171) (lf 122610379350171)) (lf 2056379)) (node (node (lf 122608365592727) (lf 1753174) (lf 122608365592727) (lf 122608365592727)) (node (lf 8338874188302428700867) (lf 1044959922079203408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 107598678076773038304280612) (lf 3293463))) (node (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 9298276032309361573990) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 7969669061156398088212) (lf 52232104501263) (lf 52232104501263)) (lf 16980484269)) (node (node (lf 14295670933) (lf 116558836432926) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740181) (lf 1022425977131155478) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 8191327228716233981974) (lf 52232775721031) (lf 52232775721031)) (lf 8389566565)) (node (node (lf 14832279693) (lf 8486529193584326639668) (lf 14832279693) (lf 14832279693)) (node (lf 103916399648939) (lf 1022439173015715888) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 7969849224932702535736) (lf 139103053766869) (lf 139103053766869)) (lf 8523604031)) (node (node (lf 11476967587) (lf 117661435084876) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7305703363693911605260) (lf 1630279) (lf 1630279)) (lf 66527500755045) (lf 3211559))) (node (node (node (lf 1207006484530069517) (lf 3457383) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12819243175) (lf 1022435872064864268) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434573) (lf 8117396136133673811988) (lf 62127843434573) (lf 62127843434573)) (lf 17114718415)) (node (node (lf 963870386419851410) (lf 7600869300864496861228) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93696104730989123407855654) (lf 1022438072027676698) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 8117414153830718210074) (lf 135804653068487) (lf 135804653068487)) (lf 17114800375)) (node (node (lf 52229017165847) (lf 138550679928886) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685107381) (lf 1022431477239513148) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451359) (lf 8560280145480326545468) (lf 69825364451359) (lf 69825364451359)) (lf 3260675)) (node (node (lf 98967590576290) (lf 119860592590926) (lf 98967590576290) (lf 98967590576290)) (node (lf 1712325) (lf 5682272792713718054926) (lf 1712325) (lf 1712325)) (lf 136905372803301) (lf 3227961))) (node (node (node (lf 2214731791) (lf 3473779) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672361) (lf 1022425976594284558) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 8559982887014198624278) (lf 6107586627) (lf 6107586627)) (lf 1085498367919587536)) (node (node (lf 10671579283) (lf 112161729380396) (lf 10671579283) (lf 10671579283)) (node (lf 135801968320663) (lf 1022408385884373028) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 8117396142730743578656) (lf 14564384981) (lf 14564384981)) (lf 136905775456473)) (node (node (lf 105014166282395) (lf 9150548933142830039098) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866551) (lf 1044959920871243838) (lf 140200551866551) (lf 140200551866551)) (lf 1144036915530088654) (lf 3162383)) (node (node (lf 3288670247) (lf 125358553464916) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 7674539167076483022862) (lf 14698537163) (lf 14698537163)) (lf 1958125) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 126459138850916) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 7674692289463813898254) (lf 121510062301325) (lf 121510062301325)) (lf 7315693613)) (node (node (lf 12013756563) (lf 94568603549726) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1044959918052671508) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 8560117995003019984918) (lf 119311307530389) (lf 119311307530389)) (lf 2023603)) (node (node (lf 12684845205) (lf 8043708256622689763380) (lf 12684845205) (lf 12684845205)) (node (lf 1531963) (lf 1022435873809694758) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 8560081975002093977638) (lf 122610245001371) (lf 122610245001371)) (lf 8389501021)) (node (node (lf 8191210140627843104918) (lf 1867876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459221259950268482) (lf 1044959922616074328) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 1062977070778040484) (lf 3178785))) (node (node (node (lf 10403029131) (lf 3473755) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 1022399588180606988) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 6493974571253223391252) (lf 114912858267791) (lf 114912858267791)) (lf 8523751535)) (node (node (lf 10256632915856673923090) (lf 9371909846634584522782) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 101716973625493) (lf 1022439171270885398) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 7010483408616565243930) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7852564533)) (node (node (lf 990879889287708812) (lf 9150422830154240180278) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227824150620029098) (lf 1022424879901212728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 8560280143281303289912) (lf 16980353243) (lf 16980353243)) (lf 140203773386943)) (node (node (lf 12013887651) (lf 131955086458956) (lf 12013887651) (lf 12013887651)) (node (lf 1468229559387742274) (lf 8560081960708442816524) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 66528037642341) (lf 3457325))) (node (node (node (lf 13758734477) (lf 3309929) (lf 13758734477) (lf 13758734477)) (node (lf 16040468623) (lf 1022398488803180558) (lf 16040468623) (lf 16040468623)) (node (lf 1513271052884082704) (lf 8560145015501272629268) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 62129856913489)) (node (node (lf 5972893719) (lf 102266124582956) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957911) (lf 1022408385615937568) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 7674737332057157451802) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783975)) (node (node (lf 17044242358287) (lf 1523770) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 1022438074309378108) (lf 12685058221) (lf 12685058221)) (node (lf 69825364353055) (lf 8191345265104976052286) (lf 69825364353055) (lf 69825364353055)) (lf 3178761)) (node (node (lf 125356406571173) (lf 131955220676686) (lf 125356406571173) (lf 125356406571173)) (node (lf 1908945) (lf 6936651389728249266190) (lf 1908945) (lf 1908945)) (lf 1117024664621465828) (lf 3391803))) (node (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 1369155862660448272) (lf 1044959917650018318) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14295916739) (lf 7010483406417541988374) (lf 14295916739) (lf 14295916739)) (lf 1085498367650955440)) (node (node (lf 12550627475) (lf 9298086849239174463532) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 1022420480512458788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 8117414157129253093408) (lf 136354006221012) (lf 136354006221012)) (lf 136905708339416)) (node (node (lf 122606352326807) (lf 8486529196882861523002) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819292319) (lf 1022438074846249028) (lf 12819292319) (lf 12819292319)) (lf 1144036915261587614) (lf 3293455)) (node (node (lf 3825541157) (lf 9298185950421209350228) (lf 3825541157) (lf 3825541157)) (node (lf 8043708269824413548682) (lf 6789122473134578204686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1941675) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 138553901154406) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 8191237152325639897102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177957)) (node (node (lf 1243022086067363858) (lf 1294366) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 33538930286629) (lf 1022407285433204758) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307415701) (lf 8117414151631694954518) (lf 119311307415701) (lf 119311307415701)) (lf 1859795)) (node (node (lf 14832607387) (lf 9150512901047276126260) (lf 14832607387) (lf 14832607387)) (node (lf 32439015923739) (lf 846773493613166640) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 8117450194722365145136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 139104127525053)) (node (node (lf 1297054836638023696) (lf 2064508) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14295802051) (lf 1044959923018727518) (lf 14295802051) (lf 14295802051)) (lf 108203214782563847118798918) (lf 3293473))) (node (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 1022408384273760268) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 8560009907512451268628) (lf 122609439662223) (lf 122609439662223)) (lf 8523735119)) (node (node (lf 100615985488019) (lf 126454441230366) (lf 100615985488019) (lf 100615985488019)) (node (lf 846776247694688404) (lf 1022408385213284378) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610110881991) (lf 8191075029336124031002) (lf 122610110881991) (lf 122610110881991)) (lf 8121147479)) (node (node (lf 990895282853150860) (lf 126456051843126) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224227823600260169882) (lf 1044959920468590648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 7969885255928744820796) (lf 16980353229) (lf 16980353229)) (lf 1148555359906676926)) (node (node (lf 55528894341157) (lf 9150611993433217990732) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 8191291194421656813580) (lf 118211393151171) (lf 118211393151171)) (lf 13282160193960349040680) (lf 3375413))) (node (node (node (lf 9961593097067841052682) (lf 3457387) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040583311) (lf 1022407284896333838) (lf 16040583311) (lf 16040583311)) (node (lf 16174948557) (lf 5903651740395191353366) (lf 16174948557) (lf 16174948557)) (lf 7584161841)) (node (node (lf 3825475609) (lf 113261241024556) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 1022421579755667488) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 8560289133987883630618) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781943)) (node (node (lf 52228882915343) (lf 138550948364346) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135011022429913260) (lf 1044959920737026108) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245099679) (lf 8191345268403510935620) (lf 122610245099679) (lf 122610245099679)) (lf 3293449)) (node (node (lf 10847144912192706764834) (lf 9298185947122674466894) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5167996939) (lf 7969669057857863204878) (lf 5167996939) (lf 5167996939)) (lf 909411) (lf 3522875))) (node (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1022407285298987028) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8117288050842128351254) (lf 14430134419) (lf 14430134419)) (lf 958515)) (node (node (lf 14698373275) (lf 125355869110316) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 1022431475628900388) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 8117504229121800667168) (lf 52232909840411) (lf 52232909840411)) (lf 136904768684216)) (node (node (lf 87421577519247) (lf 126457528238156) (lf 87421577519247) (lf 87421577519247)) (node (lf 1144019321196298398) (lf 1022435875957178438) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 811075) (lf 3227925)) (node (node (lf 7046897705) (lf 138552827412566) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 7674566188674247294990) (lf 44535388872717) (lf 44535388872717)) (lf 1958059) (lf 3342663))))) (node (node (node (node (node (lf 286731) (lf 3359055) (lf 286731) (lf 286731)) (node (lf 1417387) (lf 9150666042126304673878) (lf 1417387) (lf 1417387)) (node (lf 100344827939107644646129676) (lf 7674638246268285353998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9224444023323630321834)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 1022420479438716948) (lf 12550840499) (lf 12550840499)) (node (lf 51133264076869) (lf 7969786155846221561878) (lf 51133264076869) (lf 51133264076869)) (lf 811091)) (node (node (lf 120409073901723) (lf 7822257255745224917044) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 1022413883576811558) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 8560081973902582349860) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2072827)) (node (node (lf 122608365592731) (lf 138552290541646) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624729795) (lf 1022438075651555408) (lf 13624729795) (lf 13624729795)) (lf 1859747) (lf 3211543))) (node (node (node (lf 145138219417616) (lf 3211609) (lf 145138219417616) (lf 145138219417616)) (node (lf 90673421238059478307651620) (lf 9150621013826612281444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 8560289127390813863950) (lf 52232238784583) (lf 52232238784583)) (lf 15906676941)) (node (node (lf 12147925139) (lf 8043708244528061857822) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 1022420479572934678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 8191237156723686408214) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121131109)) (node (node (lf 14832377997) (lf 9298113875234985246772) (lf 14832377997) (lf 14832377997)) (node (lf 94905178124557991190806554) (lf 1022431476434206768) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 7010609525898806263864) (lf 68725718605901) (lf 68725718605901)) (lf 1139548160517701820)) (node (node (lf 1319070) (lf 138554572243056) (lf 1319070) (lf 1319070)) (node (lf 15369674949) (lf 6493974566855176880140) (lf 15369674949) (lf 15369674949)) (lf 9076870067985174806694) (lf 3260709))) (node (node (node (lf 1206988890464952330) (lf 3506533) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8707709976289488437388) (lf 1022424876948422668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 7674638249566820237332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718439)) (node (node (lf 117658348609682) (lf 9298185920734395400222) (lf 117658348609682) (lf 117658348609682)) (node (lf 31339772698647) (lf 1022425977399590938) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 8560117997202043240474) (lf 122609976631495) (lf 122609976631495)) (lf 7986798679)) (node (node (lf 52229017165851) (lf 8486484158687564480566) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 891816086956720188) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 8191327249606954909756) (lf 52232909938719) (lf 52232909938719)) (lf 8389599345)) (node (node (lf 125905692565667) (lf 117661569302606) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712327) (lf 6493920524759159963662) (lf 1712327) (lf 1712327)) (lf 136904835916005) (lf 3424567))) (node (node (node (lf 13892837519) (lf 3359091) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731336846) (lf 1022420479036063758) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5704933443) (lf 7674539171474529533974) (lf 5704933443) (lf 5704933443)) (lf 132507057856721)) (node (node (lf 50031738707979) (lf 126455380754476) (lf 50031738707979) (lf 50031738707979)) (node (lf 100617327796375) (lf 1022438072430329888) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601495457816) (lf 8560081971703559094304) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 8121032761)) (node (node (lf 52231030431759) (lf 8412643141396086767674) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216672799) (lf 1022435875420307518) (lf 69823216672799) (lf 69823216672799)) (lf 122609976598687) (lf 3260685)) (node (node (lf 15503646887) (lf 8412679184486756958292) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 6936669404126758780942) (lf 14698520779) (lf 14698520779)) (lf 1007659) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 1400995) (lf 139652607492186) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 7010591488410552565774) (lf 112713566560397) (lf 112713566560397)) (lf 7584194605)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1022435872601735188) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 7010591492808599076886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056439)) (node (node (lf 12684894363) (lf 138550545711156) (lf 12684894363) (lf 12684894363)) (node (lf 136351858475188) (lf 1022424878693253158) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733439131) (lf 8560226089090658467876) (lf 121510733439131) (lf 121510733439131)) (lf 2072701)) (node (node (lf 122608365592719) (lf 138552827412566) (lf 122608365592719) (lf 122608365592719)) (node (lf 1613893) (lf 1130531063778312272) (lf 1613893) (lf 1613893)) (lf 107598678076771388835266596) (lf 3326231))) (node (node (node (lf 1812062219) (lf 3359067) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511141) (lf 138001326563388) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 8191029990041315360788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906480301)) (node (node (lf 116560313360530) (lf 8043744273325080887326) (lf 116560313360530) (lf 116560313360530)) (node (lf 99517816152213) (lf 1022431474689376278) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 8191345243114743496726) (lf 52232775720983) (lf 52232775720983)) (lf 8389566549)) (node (node (lf 14832607381) (lf 102266795671606) (lf 14832607381) (lf 14832607381)) (node (lf 103916399648923) (lf 1044959919931719728) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 8560145035292481929272) (lf 14832853205) (lf 14832853205)) (lf 69826975227999)) (node (node (lf 12013838499) (lf 119860458373196) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 7674638245168773726220) (lf 56630687948871) (lf 56630687948871)) (lf 57731273498665) (lf 3309863))) (node (node (node (lf 11610988683) (lf 3178857) (lf 11610988683) (lf 11610988683)) (node (lf 11879637135) (lf 1022438071088152588) (lf 11879637135) (lf 11879637135)) (node (lf 1513254010252525584) (lf 8560117993903508357140) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2089199)) (node (node (lf 1677910037) (lf 7822230229749414133804) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 1022439171539320858) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 8191210137324945391642) (lf 122609976533143) (lf 122609976533143)) (lf 16712130791)) (node (node (lf 34636831121423) (lf 112162668904506) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 972880880249536572) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 8191246185913173721150) (lf 69825364418639) (lf 69825364418639)) (lf 3416479)) (node (node (lf 125355869642914) (lf 9298140911126400680014) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777861) (lf 5903633721598635327502) (lf 1777861) (lf 1777861)) (lf 16175145189) (lf 3277113))) (node (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672337) (lf 1022431474152505358) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 6493974572352735019030) (lf 6107586579) (lf 6107586579)) (lf 1085498367919587504)) (node (node (lf 10671579275) (lf 113261241024556) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651925158) (lf 1022413883442593828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 8560118000500578123808) (lf 136903762043093) (lf 136903762043093)) (lf 136905775456441)) (node (node (lf 122606352326811) (lf 126456320278586) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 1022425980218163268) (lf 12819325087) (lf 12819325087)) (lf 1004422578034032798) (lf 3211535)) (node (node (lf 3825541159) (lf 126458065109076) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 8117261024846317568014) (lf 13893197963) (lf 13893197963)) (lf 1941731) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 131956697071716) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 7969840194643703595022) (lf 121509793800333) (lf 121509793800333)) (lf 8389501005)) (node (node (lf 14161240211) (lf 98966650126366) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 1130531059751780372) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330785989) (lf 7010609507207108591638) (lf 121510330785989) (lf 121510330785989)) (lf 2056419)) (node (node (lf 14832328853) (lf 113261777895476) (lf 14832328853) (lf 14832328853)) (node (lf 34638710399003) (lf 1022438072832983078) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 8560118003799113007142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8389500989)) (node (node (lf 8191210140077751713934) (lf 1884262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1459221260487139394) (lf 999920070199853148) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1044961022799544484) (lf 3211553))) (node (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 1022401787203895308) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945487) (lf 7969714097152671875092) (lf 122609573945487) (lf 122609573945487)) (lf 7584211023)) (node (node (lf 10256777031044749778962) (lf 119857371365406) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 846777897163571364) (lf 1044959918186889238) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103367511432038939215151126) (lf 7231844337501482516506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852433461)) (node (node (lf 990895282853200020) (lf 113261912113206) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227824150620029082) (lf 1022431476971077688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717709) (lf 8117423179721670639676) (lf 139103053717709) (lf 139103053717709)) (lf 1148555360443678942)) (node (node (lf 8338730055520019054755) (lf 138552156323916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229559387799623) (lf 8560117989505461846028) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 62129454227497) (lf 3211569))) (node (node (node (lf 112161729912970) (lf 3342697) (lf 112161729912970) (lf 112161729912970)) (node (lf 12819193999) (lf 1022399588314824718) (lf 12819193999) (lf 12819193999)) (node (lf 14027448525) (lf 8560226080294565445652) (lf 14027448525) (lf 14027448525)) (lf 62129856913457)) (node (node (lf 2214797333) (lf 7600896322462261133356) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 1022413883174158368) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 8117504225823265783834) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783959)) (node (node (lf 34636696870935) (lf 125356808634426) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100905971885) (lf 999902478013808700) (lf 139100905971885) (lf 139100905971885)) (node (lf 12913288357382309134366) (lf 8117504248913009967172) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3211529)) (node (node (lf 1368103) (lf 138552290541646) (lf 1368103) (lf 1368103)) (node (lf 1908953) (lf 7010438366023221690382) (lf 1908953) (lf 1908953)) (lf 893027) (lf 3440955))) (node (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 1022399588717477908) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916691) (lf 7231844335302459260950) (lf 14295916691) (lf 14295916691)) (lf 1085497268139327664)) (node (node (lf 14698111123) (lf 7896161321232462676012) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 1022421580024102948) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 8191201133424225517600) (lf 1794139) (lf 1794139)) (lf 136905708339384)) (node (node (lf 105014166282383) (lf 113263388508236) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325175) (lf 1022439174357893188) (lf 17114325175) (lf 17114325175)) (lf 9371950412022486253726) (lf 3326223)) (node (node (lf 7046766629) (lf 119861129461846) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 6936696425724523053070) (lf 1679437) (lf 1679437)) (lf 1958115) (lf 3227975)))) (node (node (node (node (lf 106663500726410) (lf 3424599) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538393350181) (lf 136355548954736) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 8117504219226196017166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980517101)) (node (node (lf 1243039678253408274) (lf 125354929586206) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 33538930286613) (lf 1022408384944848918) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 8191201127926667378710) (lf 121510330671253) (lf 121510330671253)) (lf 1859763)) (node (node (lf 10805747853) (lf 9298086853637220974644) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550665770) (lf 1022420481317765168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 8117504237917893689392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105000063196)) (node (node (lf 158331889238040) (lf 2080894) (lf 158331889238040) (lf 158331889238040)) (node (lf 117111747289283) (lf 6493920523659648335884) (lf 117111747289283) (lf 117111747289283)) (lf 108203214782563847118798886) (lf 3326241))) (node (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 1022413881831981068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606491791) (lf 8560027921910960783380) (lf 131406606491791) (lf 131406606491791)) (lf 16175194343)) (node (node (lf 118208171532435) (lf 138549069316126) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163456660) (lf 1022413882771505178) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804653084887) (lf 7674584209669826576410) (lf 135804653084887) (lf 135804653084887)) (lf 8121147447)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1130531062167699512) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703500) (lf 8117459208518689669180) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9408965512754617893054)) (node (node (lf 10773132750418941878306) (lf 8855473095452583051340) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 127007486173379) (lf 8560226075896518934540) (lf 127007486173379) (lf 127007486173379)) (lf 13282196222757368004648) (lf 3424565))) (node (node (node (lf 1216014781417381898) (lf 3506539) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 855780697633505422) (lf 1022408384407977998) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131955422773452) (lf 6493947550754970746902) (lf 131955422773452) (lf 131955422773452)) (lf 62129454063665)) (node (node (lf 5972959257) (lf 116559775957036) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669479) (lf 1022424878290599968) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 7305703374689027883040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577650871)) (node (node (lf 52231030431771) (lf 112162668904506) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564735) (lf 1022424880303865918) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 8191345275000580702288) (lf 140202699612367) (lf 140202699612367)) (lf 3326217)) (node (node (lf 1324114369164148775) (lf 9298194954321929224270) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 6107553867) (lf 8117243010447808053262) (lf 6107553867) (lf 6107553867)) (lf 909387) (lf 3244349))) (node (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1022408384810631188) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 8191075027137100775446) (lf 14698569923) (lf 14698569923)) (lf 1007735)) (node (node (lf 102815008776339) (lf 131952938975276) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 1022435873675477028) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961290) (lf 8560226086891635212320) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1024123)) (node (node (lf 105014032031895) (lf 117661569302606) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 1022438074980466758) (lf 4765294659) (lf 4765294659)) (lf 811043) (lf 3277077)) (node (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 7969714093854136991758) (lf 51132727140365) (lf 51132727140365)) (lf 1859787) (lf 3375437))))) (node (node (node (node (node (lf 548875) (lf 3408207) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 125358956118106) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 8191147080333092323342) (lf 114912724082885) (lf 114912724082885)) (lf 1941613)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1022424877485293588) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076821) (lf 8191147084731138834454) (lf 51133264076821) (lf 51133264076821)) (lf 811059)) (node (node (lf 8043618172539877081226) (lf 112162266251316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614297269) (lf 846767996055027750) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350227) (lf 8560118002699601379364) (lf 122610379350227) (lf 122610379350227)) (lf 2089211)) (node (node (lf 105014031999119) (lf 1736788) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 999913473130086480) (lf 14161600707) (lf 14161600707)) (lf 57731139018789) (lf 3227927))) (node (node (node (lf 1138699) (lf 3227993) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 9298194966416557129828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 5903633724897170210836) (lf 44535523106831) (lf 44535523106831)) (lf 15906676909)) (node (node (lf 14295408787) (lf 113260301500446) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025196665124454420) (lf 855766399216762902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990910679573102740) (lf 7674737329858134196246) (lf 990910679573102740) (lf 990910679573102740)) (lf 8121131093)) (node (node (lf 14832607393) (lf 119858847760436) (lf 14832607393) (lf 14832607393)) (node (lf 105016045559987) (lf 1022435874480783408) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718556749) (lf 7969840217733447778360) (lf 68725718556749) (lf 68725718556749)) (lf 2089087)) (node (node (lf 2617548835) (lf 7896161338824648720460) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 7674566187574735667212) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 3309861))) (node (node (node (lf 1207006482650996746) (lf 3408231) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12819243179) (lf 1022425976460066828) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125265038) (lf 7969786154746709934100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16040911055)) (node (node (lf 117659959222418) (lf 98967589650476) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638307680295) (lf 1022431474957811738) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 7010609509406131847194) (lf 122609976631447) (lf 122609976631447)) (lf 7986798647)) (node (node (lf 18144022421519) (lf 125356540198966) (lf 18144022421519) (lf 18144022421519)) (node (lf 1423205656064065580) (lf 1022425979681292348) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 69825364451407) (lf 8560262131081817030716) (lf 69825364451407) (lf 69825364451407)) (lf 3162371)) (node (node (lf 125906229436579) (lf 8412679181188222074958) (lf 125906229436579) (lf 125906229436579)) (node (lf 1777863) (lf 8191020979543525720078) (lf 1777863) (lf 1777863)) (lf 136905372803303) (lf 3522871))) (node (node (node (lf 113260302033034) (lf 3391859) (lf 113260302033034) (lf 113260302033034)) (node (lf 1071961176328683662) (lf 1022421578547707918) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5704933395) (lf 8117261029244364079126) (lf 5704933395) (lf 5704933395)) (lf 132507057856689)) (node (node (lf 10404224882845061103626) (lf 138550008840236) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015642742935) (lf 1022439171941974048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248486510616) (lf 6936804522011184791584) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8120901689)) (node (node (lf 88521357615255) (lf 9298086856935755857978) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325111) (lf 999903577525436478) (lf 12819325111) (lf 12819325111)) (lf 140202699579551) (lf 3293453)) (node (node (lf 126456052375714) (lf 119860995244116) (lf 126456052375714) (lf 126456052375714)) (node (lf 13758980235) (lf 7010456380421731205134) (lf 13758980235) (lf 13758980235)) (lf 614443) (lf 3178821)))) (node (node (node (node (lf 1161964990027153418) (lf 3260753) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1532075) (lf 8486529214475047567450) (lf 1532075) (lf 1532075)) (node (lf 130306155323589) (lf 8560117990604973473806) (lf 130306155323589) (lf 130306155323589)) (lf 8389501029)) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1022438071625023508) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 7674674279463350894614) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023651)) (node (node (lf 14832378011) (lf 139650057355316) (lf 14832378011) (lf 14832378011)) (node (lf 16644513974) (lf 1022425978204897318) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 8191345250811324891172) (lf 121510733373595) (lf 121510733373595)) (lf 8389566557)) (node (node (lf 7010483411371519295630) (lf 1785946) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042086981) (lf 1022438076188426328) (lf 55531042086981) (lf 55531042086981)) (lf 130307766132901) (lf 3162395))) (node (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 97318390243469) (lf 1022395190134030348) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945547) (lf 8559964871516177481748) (lf 122609573945547) (lf 122609573945547)) (lf 9298240007367613317292)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 1022435872735952918) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 8560289131788860375062) (lf 48934106488855) (lf 48934106488855)) (lf 8389566517)) (node (node (lf 14832607373) (lf 7600896327959819272246) (lf 14832607373) (lf 14832607373)) (node (lf 105015911276699) (lf 846777891659677752) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103053766861) (lf 8560172056890246201400) (lf 139103053766861) (lf 139103053766861)) (lf 115457101795695841518534718)) (node (node (lf 11476983971) (lf 125358016593996) (lf 11476983971) (lf 11476983971)) (node (lf 1468220762757849154) (lf 7969786150348663422988) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 66528037642343) (lf 3326247))) (node (node (node (lf 13758472331) (lf 3211625) (lf 13758472331) (lf 13758472331)) (node (lf 12819243151) (lf 1022439170599796748) (lf 12819243151) (lf 12819243151)) (node (lf 12396716465226540220432) (lf 8560136008302017871892) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1958095)) (node (node (lf 2214797335) (lf 8043591158634331406380) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 1044959918455324698) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068439) (lf 8560145018799807512602) (lf 135804653068439) (lf 135804653068439)) (lf 16712130775)) (node (node (lf 52229017165839) (lf 113262180548666) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107373) (lf 1022435875286089788) (lf 12685107373) (lf 12685107373)) (node (lf 52232641437727) (lf 8560226103384309628990) (lf 52232641437727) (lf 52232641437727)) (lf 3514795)) (node (node (lf 125356406513826) (lf 9371927887421373104206) (lf 125356406513826) (lf 125356406513826)) (node (lf 1908933) (lf 6493929531958414721038) (lf 1908933) (lf 1908933)) (lf 16712016101) (lf 3309881))) (node (node (node (lf 5435957263) (lf 3539315) (lf 5435957263) (lf 5435957263)) (node (lf 1369121227708629008) (lf 1022435872199081998) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430150867) (lf 6789122477532624715798) (lf 14430150867) (lf 14430150867)) (lf 8892402629997261095088)) (node (node (lf 12550660251) (lf 8412643133699505373228) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925142) (lf 1022418281489170468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 7010609512704666730528) (lf 16711885015) (lf 16711885015)) (lf 136905775325369)) (node (node (lf 88521357582479) (lf 131953878499386) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 1022431477776384068) (lf 17114325179) (lf 17114325179)) (lf 1144036915530088606) (lf 3244303)) (node (node (lf 7046766631) (lf 131955623329876) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 8191048001141289992206) (lf 14698504387) (lf 14698504387)) (lf 2056429) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 138553766936676) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 8191201123528620867598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389500973)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1022401787874983958) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 7674692293861860409366) (lf 117112149942421) (lf 117112149942421)) (lf 2056403)) (node (node (lf 12684845197) (lf 8412643138097551884340) (lf 12684845197) (lf 12684845197)) (node (lf 33539064422427) (lf 1022439172344627238) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675162) (lf 8560118009296671146032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389369917)) (node (node (lf 1318945) (lf 1966192) (lf 1318945) (lf 1318945)) (node (lf 11953940565911115702338) (lf 1022439175968505948) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1062975421309026468) (lf 3244321))) (node (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 1022405085738827788) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439695047) (lf 8117288049742616723476) (lf 122609439695047) (lf 122609439695047)) (lf 8523735143)) (node (node (lf 10256777044238889312274) (lf 9371927861033094037534) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 846777897163571348) (lf 1022405086678351898) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610110882003) (lf 7674566195271317061658) (lf 122610110882003) (lf 122610110882003)) (lf 8523817079)) (node (node (lf 990895282853200012) (lf 117659958689846) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227824150619963546) (lf 1022435875017654328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 8191210156016643063868) (lf 14832804045) (lf 14832804045)) (lf 1148555360443678910)) (node (node (lf 1351717) (lf 8486529206778466173004) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 8560145011103226118156) (lf 14430101703) (lf 14430101703)) (lf 66527500738601) (lf 3244337))) (node (node (node (lf 1171471) (lf 3359083) (lf 1171471) (lf 1171471)) (node (lf 12819161231) (lf 1022401787338113038) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595533) (lf 8560280123490093989908) (lf 132505178595533) (lf 132505178595533)) (lf 7584194609)) (node (node (lf 3825410069) (lf 7822257251347178405932) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 846764697520144416) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 8560226083593100328986) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783927)) (node (node (lf 52228882915351) (lf 131953878499386) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 1022439173821022268) (lf 16980091061) (lf 16980091061)) (node (lf 122610245099727) (lf 8191291225207982391364) (lf 122610245099727) (lf 122610245099727)) (lf 3227913)) (node (node (lf 1324087979945549858) (lf 139651802185806) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5302231115) (lf 7231799294908138962958) (lf 5302231115) (lf 5302231115)) (lf 893003) (lf 3473723))) (node (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 1022401787740766228) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 7674566193072293806102) (lf 14698602707) (lf 14698602707)) (lf 958563)) (node (node (lf 12550627467) (lf 116559775957036) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813353) (lf 1022424878559035428) (lf 31339772813353) (lf 31339772813353)) (node (lf 52233044189211) (lf 8191210140623480274976) (lf 52233044189211) (lf 52233044189211)) (lf 136905708208312)) (node (node (lf 122606352326799) (lf 1671244) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551833759) (lf 1044959921273897028) (lf 140200551833759) (lf 140200551833759)) (lf 827491) (lf 3178773)) (node (node (lf 3825606697) (lf 9371927891819419615318) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 7010483402019495477262) (lf 42336231399437) (lf 42336231399437)) (lf 2056431) (lf 3260743)))) (node (node (node (node (lf 204817) (lf 3473751) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 138554572243056) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8560226076996030562318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933)) (node (node (lf 10182981059645284720658) (lf 138549069316126) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 31339638464533) (lf 1022413882503069718) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679573217476) (lf 7969849206241004863510) (lf 990910679573217476) (lf 990910679573217476)) (lf 1728691)) (node (node (lf 12684894357) (lf 8043735278220454035508) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550665754) (lf 1022421580829409328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 8191291214212866113584) (lf 1810525) (lf 1810525)) (lf 139105000063164)) (node (node (lf 158331889238032) (lf 126459138850916) (lf 158331889238032) (lf 158331889238032)) (node (lf 125907840311491) (lf 7674512144379207122956) (lf 125907840311491) (lf 125907840311491)) (lf 9076870068535266394310) (lf 3178789))) (node (node (node (lf 7453250302387237781643) (lf 3375461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 846753702403866636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 8560036929110215540756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114734831)) (node (node (lf 118209782145171) (lf 139648580960286) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 846761398985261082) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 7674638252865355120666) (lf 122610110881943) (lf 122610110881943)) (lf 8523800679)) (node (node (lf 18144022454295) (lf 138550679928886) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504365) (lf 855787289937690684) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 8191291220809935880252) (lf 1826911) (lf 1826911)) (lf 8523849849)) (node (node (lf 10773348923201055662114) (lf 9150621000632472748108) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127008023109831) (lf 8191345237617185357836) (lf 127008023109831) (lf 127008023109831)) (lf 13282196226605860044840) (lf 3473717))) (node (node (node (lf 1216014782356914191) (lf 3539307) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1071961176731369638) (lf 1022413881966198798) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 6936669408524805292054) (lf 1728595) (lf 1728595)) (lf 7583965233)) (node (node (lf 5973155865) (lf 117659287601196) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669463) (lf 1022425977802244128) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 7674638256163890004000) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 34636696838159) (lf 9298077849736501100602) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148511) (lf 1022425979815510078) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245034143) (lf 8560280156475442823248) (lf 122610245034143) (lf 122610245034143)) (lf 3178765)) (node (node (lf 1324114369164140578) (lf 9298276019115222040654) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6107521091) (lf 8191029986742780477454) (lf 6107521091) (lf 6107521091)) (lf 909355) (lf 3277117))) (node (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1022413882368851988) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 8560009908611962896406) (lf 14698569875) (lf 14698569875)) (lf 974947)) (node (node (lf 120407194820755) (lf 138550008840236) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511025036863824265240) (lf 1022438072698765348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 8191327234213792120864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1040507)) (node (node (lf 122606218076311) (lf 1687630) (lf 122606218076311) (lf 122606218076311)) (node (lf 13356277955) (lf 1022439174492110918) (lf 13356277955) (lf 13356277955)) (lf 1876195) (lf 3293461)) (node (node (lf 3959791659) (lf 8486529212276024311894) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 8117288046444081840142) (lf 51132458639373) (lf 51132458639373)) (lf 1859755) (lf 3440973))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 126458467762266) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 8560081961807954444302) (lf 121510062301387) (lf 121510062301387)) (lf 8389533805)) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1022425976996937748) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 8560081966206000955414) (lf 48933972254741) (lf 48933972254741)) (lf 679987)) (node (node (lf 10805797013) (lf 113261777895476) (lf 10805797013) (lf 10805797013)) (node (lf 12416630964) (lf 1022420480646676518) (lf 12416630964) (lf 12416630964)) (node (lf 122610379350219) (lf 8117414159328276348964) (lf 122610379350219) (lf 122610379350219)) (lf 2056411)) (node (node (lf 122606218043535) (lf 131955623329876) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161633475) (lf 1022439175163199568) (lf 14161633475) (lf 14161633475)) (lf 107598678076773038304280644) (lf 3277079))) (node (node (node (lf 1006739467) (lf 3277145) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 9298276031209849946212) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 6493929535256949604372) (lf 52232238784527) (lf 52232238784527)) (lf 16980484301)) (node (node (lf 117110136283283) (lf 9371873817837565493278) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447603) (lf 1022424877619511318) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 8560226081394077073430) (lf 1761367) (lf 1761367)) (lf 8121131061)) (node (node (lf 12684796045) (lf 131953475846196) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559963) (lf 1022438073504071728) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733455565) (lf 8560136028093227171896) (lf 121510733455565) (lf 121510733455565)) (lf 8523800639)) (node (node (lf 11208532131) (lf 116561923440716) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 7231916387398939181068) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129454243941) (lf 3162407))) (node (node (node (lf 1207006484530044938) (lf 3424615) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 11879669903) (lf 1022431474018287628) (lf 11879669903) (lf 11879669903)) (node (lf 1712209) (lf 8560081965106489327636) (lf 1712209) (lf 1712209)) (lf 1958119)) (node (node (lf 117659959279767) (lf 7527082324569524437036) (lf 117659959279767) (lf 117659959279767)) (node (lf 34638307581975) (lf 1022435873004388378) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 7674692296060883664922) (lf 118211661586583) (lf 118211661586583)) (lf 7986667575)) (node (node (lf 34636831121431) (lf 131953610063926) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399665325) (lf 936852083230507068) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909873183) (lf 8191345264005464424508) (lf 52232909873183) (lf 52232909873183)) (lf 3195139)) (node (node (lf 125906229502117) (lf 9371909873022863589454) (lf 125906229502117) (lf 125906229502117)) (node (lf 1908935) (lf 8559955861018387841038) (lf 1908935) (lf 1908935)) (lf 16175145191) (lf 3178809))) (node (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 1022424877082640398) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8191048005539336503318) (lf 6107619411) (lf 6107619411)) (lf 132507057660081)) (node (node (lf 10404368998033136959498) (lf 7822338316140471222316) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135802505322647) (lf 1044959918857977888) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248486494232) (lf 7010591498306157215776) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 66527500640313)) (node (node (lf 88521357615247) (lf 8412670162993851039802) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911309471) (lf 1022439173955239998) (lf 105015911309471) (lf 105015911309471)) (lf 140202699514015) (lf 3326221)) (node (node (lf 2751782949) (lf 8412697198885266473044) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 7231817309306648477710) (lf 13893198019) (lf 13893198019)) (lf 109412288176133264657432618) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 9372081016405773746266) (lf 1400971) (lf 1400971)) (node (lf 114912724033677) (lf 7010609502809062080526) (lf 114912724033677) (lf 114912724033677)) (lf 7315693645)) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1022439171136667668) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237843) (lf 8117396137233185439766) (lf 121510599237843) (lf 121510599237843)) (lf 2023635)) (node (node (lf 10403094669) (lf 112162266251316) (lf 10403094669) (lf 10403094669)) (node (lf 16644513972) (lf 1022431475763118118) (lf 16644513972) (lf 16644513972)) (node (lf 122610245066907) (lf 6789194543922755797030) (lf 122610245066907) (lf 122610245066907)) (lf 8389566525)) (node (node (lf 8191075032088930599054) (lf 138553095848026) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857246274) (lf 1022439175700070488) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1062977070778040516) (lf 3277083))) (node (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 1022398488668962828) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 8559982885914686996500) (lf 114912858300559) (lf 114912858300559)) (lf 7584211047)) (node (node (lf 47832447049751) (lf 8412679154799943008286) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 1022438071759241238) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 6936696432321592819738) (lf 52232641372183) (lf 52232641372183)) (lf 7852564565)) (node (node (lf 846764701211852940) (lf 7896044233139708969014) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911211163) (lf 1022420481854636088) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 8560226100085774745656) (lf 14832853197) (lf 14832853197)) (lf 140204310257855)) (node (node (lf 12013854883) (lf 126457528238156) (lf 12013854883) (lf 12013854883)) (node (lf 1468229558850871362) (lf 8117360102938608271372) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 62129454243881) (lf 3440941))) (node (node (node (lf 112711552835723) (lf 3260777) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583345) (lf 1044959917515800588) (lf 16040583345) (lf 16040583345)) (node (lf 1513271052884099088) (lf 8191210134026410508308) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1974385)) (node (node (lf 3825410071) (lf 100067101294636) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091763) (lf 1022407286104293408) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804116066455) (lf 7674728324857902694426) (lf 135804116066455) (lf 135804116066455)) (lf 16712130743)) (node (node (lf 52231030448159) (lf 116560715481146) (lf 52231030448159) (lf 52231030448159)) (node (lf 16980091067) (lf 990895278759051324) (lf 16980091067) (lf 16980091067)) (node (lf 69825364418591) (lf 8191327250706466537534) (lf 69825364418591) (lf 69825364418591)) (lf 3383707)) (node (node (lf 1026919682631049378) (lf 125358150811726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1777873) (lf 6789077437138304417806) (lf 1777873) (lf 1777873)) (lf 16712081641) (lf 3359035))) (node (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 1369155862660481040) (lf 1022438071222370318) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14698586323) (lf 6936696430122569564182) (lf 14698586323) (lf 14698586323)) (lf 1085498367919390896)) (node (node (lf 14698143899) (lf 8486430109994477797420) (lf 14698143899) (lf 14698143899)) (node (lf 9076626847213796245654) (lf 846766896543399972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 7969840204539308245024) (lf 16711885013) (lf 16711885013)) (lf 136904835801273)) (node (node (lf 105014166282391) (lf 138550948364346) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 1022435875822960708) (lf 140200551866527) (lf 140200551866527)) (lf 1144036915530023070) (lf 3260687)) (node (node (lf 3288670245) (lf 138552693194836) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 6493974567954688507918) (lf 14698504331) (lf 14698504331)) (lf 1941707) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 131956831289446) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 8191210130727875624974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315497005)) (node (node (lf 1220629) (lf 116558836432926) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 1022405086409916438) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510599237781) (lf 7969840199041750106134) (lf 121510599237781) (lf 121510599237781)) (lf 2056371)) (node (node (lf 14832328845) (lf 8486430114392524308532) (lf 14832328845) (lf 14832328845)) (node (lf 34638576115739) (lf 1044959919260631078) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029609626) (lf 7674728336952530599984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852565098911132447113276)) (node (node (lf 1297054836638023696) (lf 2031736) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1459221260487196741) (lf 1044959922884509788) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 57731273252903) (lf 3277089))) (node (node (node (lf 13624270987) (lf 3244383) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 1022407284762116108) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 8191075026037589147668) (lf 122609439694991) (lf 122609439694991)) (lf 7449927759)) (node (node (lf 10256777044239291973655) (lf 125354929586206) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 828761849185206420) (lf 1022407285701640218) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441748119) (lf 8117288053041151606810) (lf 119311441748119) (lf 119311441748119)) (lf 8121147495)) (node (node (lf 990895282450497676) (lf 1490998) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224218816401005428890) (lf 1022438074040942648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353237) (lf 8117450201319434911804) (lf 16980353237) (lf 16980353237)) (lf 1148555360443547838)) (node (node (lf 55528357437477) (lf 8855464088253328293964) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503909063) (lf 8191237151226128269324) (lf 15503909063) (lf 15503909063)) (lf 66528037642281) (lf 3309873))) (node (node (node (lf 1215988393138315274) (lf 3391851) (lf 1215988393138315274) (lf 1215988393138315274)) (node (lf 16040386703) (lf 1022405085873045518) (lf 16040386703) (lf 16040386703)) (node (lf 16174948559) (lf 8560289130689348747284) (lf 16174948559) (lf 16174948559)) (lf 7584161873)) (node (node (lf 5972893717) (lf 112161729380396) (lf 5972893717) (lf 5972893717)) (node (lf 135802505339063) (lf 1022420480244023328) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 8191345245313766752282) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781975)) (node (node (lf 34636696870927) (lf 136351925076026) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 1044938474623098940) (lf 16980091053) (lf 16980091053)) (node (lf 140202699612375) (lf 8560226106682844512324) (lf 140202699612375) (lf 140202699612375)) (lf 3260681)) (node (node (lf 1324114368224616482) (lf 9150611994532729618510) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 6107537483) (lf 7674521152677973508110) (lf 6107537483) (lf 6107537483)) (lf 892971) (lf 3506491))) (node (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (node (lf 16107577516) (lf 1022405086275698708) (lf 16107577516) (lf 16107577516)) (node (lf 14430134467) (lf 7969714098252183502870) (lf 14430134467) (lf 14430134467)) (lf 958547)) (node (node (lf 14698111115) (lf 119858310889516) (lf 14698111115) (lf 14698111115)) (node (lf 31339772813337) (lf 1022425978070679588) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278171) (lf 8191237162221244547104) (lf 51133398278171) (lf 51133398278171)) (lf 1121531562716496056)) (node (node (lf 122608365609119) (lf 125358016593996) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1022431477910601798) (lf 17114325151) (lf 17114325151)) (lf 843875) (lf 3195157)) (node (node (lf 7046832169) (lf 125358687682646) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140421) (lf 7231844330904412749838) (lf 51132727140421) (lf 51132727140421)) (lf 1958091) (lf 3293511)))) (node (node (node (node (lf 335889) (lf 3490135) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 139654083887216) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 8191327224318187470862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177901)) (node (node (lf 1243039680132456466) (lf 112160789856286) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 33538661720085) (lf 828744801452490774) (lf 33538661720085) (lf 33538661720085)) (node (lf 990910679573217428) (lf 8117423158830949711894) (lf 990910679573217428) (lf 990910679573217428)) (lf 1126035161941164210)) (node (node (lf 14832378005) (lf 116560312827956) (lf 14832378005) (lf 14832378005)) (node (lf 94905178124558541550600218) (lf 1022424879364341808) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 8560280138883256778800) (lf 51133398294605) (lf 51133398294605)) (lf 139104999932092)) (node (node (lf 1297054836638023696) (lf 138553766936676) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14295867589) (lf 8559955859918876213260) (lf 14295867589) (lf 14295867589)) (lf 9076870068535266394278) (lf 3195173))) (node (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1022420478901846028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 7231916391796985692180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194319)) (node (node (lf 118209782210711) (lf 8486529181489698734110) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930791) (lf 1022420479841370138) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 8560081968405024210970) (lf 119311441649815) (lf 119311441649815)) (lf 8523800663)) (node (node (lf 18144022454287) (lf 112162400469046) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 882808887701962812) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 8560226102284798001212) (lf 52232909938767) (lf 52232909938767)) (lf 8523849841)) (node (node (lf 10773348927599102173218) (lf 8486457150283939741774) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1035945575865442498) (lf 5534689832924518449166) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13282196226605860028456) (lf 3522869))) (node (node (node (lf 10671480971) (lf 3285391) (lf 10671480971) (lf 10671480971)) (node (lf 1071953479747289230) (lf 1022418280012775438) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5839167571) (lf 7010456384819777716246) (lf 5839167571) (lf 5839167571)) (lf 132507192074417)) (node (node (lf 1269787) (lf 1409068) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 1022431475360464928) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 7969786161343779700768) (lf 66526426882133) (lf 66526426882133)) (lf 66528305946681)) (node (node (lf 52228882882575) (lf 8043708259921224646714) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216705591) (lf 1022431477373730878) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 8560289163674697580624) (lf 140202699612319) (lf 140202699612319)) (lf 3195149)) (node (node (lf 12282290339) (lf 8043744303011894837332) (lf 12282290339) (lf 12282290339)) (node (lf 13893214411) (lf 8559964868217642598414) (lf 13893214411) (lf 13893214411)) (lf 811083) (lf 3309885))) (node (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1022418280415428628) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 6789194535126662774806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974931)) (node (node (lf 102815008776331) (lf 102266661453876) (lf 102815008776331) (lf 102815008776331)) (node (lf 94300641405253634983526424) (lf 1022439172210409508) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357895706) (lf 8191345248612301635616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007707)) (node (node (lf 105014032031887) (lf 131955220676686) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624713411) (lf 1044959921408114758) (lf 13624713411) (lf 13624713411)) (lf 1892579) (lf 3326229)) (node (node (lf 3959775267) (lf 9150611998930776129622) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939109294114947140) (lf 8191075022739054264334) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056395) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p26678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163a753c6cd09d61bd2752c46d09413a8e4e9854514113a861e283cb07113a7e3488e9d860e1bca4d0c46f0d3d262e4d083ab131532ce5fb8c7302a232ca74dccb718f205445fe4e998c7e11543374e9789de1bc274ac63f0b9e115c3344dbd81aa36f2749c4b70de91ee62ba883d0f72162415085a505e61bca748c57f1d113a3e3648e7c9d1b1b246b447b190c21ec2745c3db1ad903963c680e49d1317143658e7a9d0f171431d866a86d30da473e4e8588ce150427e484185261a7a41fc2a10f7b210443087bc8f5f088c41f88710f5d363e6c786889d0706e45784e8183ce2c5a732ce65004539fe123824d067139f631e87349cf718ec2cf4e798aca379a73bc57d0b92163a73ac4eb09a139ce4308840901b25441b088988f2f113c0cf880d10be1e5a3aac86f0eaa008a71bce37004539c641f887110f923fe410878190e61e02432c87b10ca1a22468c8ff11a20cfc46248ff86820d0c47f484783321e1642387849cdf01d40d04e6d890e139c735c09b1cd3208c3bbc8750eed399e1c68974904b20944378e629ccb390c3a94e638f2a0682730c9e50a4a26aa72fc5230a42269a72ec07d0165270e4e189d50a7e27ea4e1c5410a8a270a72dca0b1cb327242a589f29caf266c4c6854113113956011875510de1ed41384e53931a14844c24db3941226cc28f89ee8ebf36cc3af47c390e21f0a728c53b0271393e358886790e2219c3444e4d90de2092725c7910ed321cc3b44e498332391e412884790de1e522ccc6bd0c6a135c2cc84d488871af431a84430882166629e83a90e5a211c2cc4e458f2a066240ec6c3096220742cc48099012390e43a875e8beb1a2c2fa85cf0cd239061e786f0938b15042a289c49c7f1f443e04e3d89ce102e011840b104d38de71b87549c77036c27384511c73209471bc86f10151e8643787a09c6b07f41a0831e9c6709d432082609c630c7c71385029c5f022c0614e198e0e145c28a85f71c3138b61048205003535c61a68d709c570a441478dd89ad31c143258d689c531bfc13f80e11af613f4713c7d90fc620d2712c7050da2190c39a4e138d8e384a3fdc7070ff5388e38185370e3537fe6ff8734903721c440d48058c6611242f38805085538863f187d8909321844244dc98e020d7c6e44e1f8e0209fc1ae831a9c3b0ef42ce4e1b9b1621da70cc68f0e75385e384871c9baf1c241b6864b0c0614441f783ed1bae0ce2401c8851005375e1478dd69c2b17ec34c85189c2702bc1664e1187561662707c39b0035383630d871c8a4f0f8c23785270a31359e3848d65066e359c14782911bb9382e384871e8f1b21cc3c64e098f2e381e20580229acb1c2430082110426359242bc7950f9321bc3e4480590ae21ec40247cd90721f32702c4670965380e384836d0e71380630e86689bff1a44198485990b2179a6f3c63d0e65376e30f83e91bcd21e6384869d051e0a446ed851a8e971d2c43c4dfd841a180a6fdc063088537de3158df69bf3081c1a68df780a208fa415c885105537d61de84ba9be7186c31f86689be314dc38f4def869e1c2431385390e4137b631e87389bd7022c0644de98e120a241b3833289b311c4239801a89a7136434784d29bcf18fc3014de587d60f9c00d4de38afe19141de86d70b45369e1ef8da69bc31b4c3994d6986da1cd242ac3730e691d3e3a788550bcd20ce4198d691b251d363a688329bbf21ec4164ddd87de376e1f6801a9bb30f941f0801a9b1336244164dd78522006a423c847111137562c085830035374e23a85590a351ffe43087fe9b4f18ac6d34dd188c2147c27d4dcf8afa18842c84dcd80c608341b58260908f21c44234d6f9ade179a40ec84910c220726e5c5e71062218442c4dc984fe0c6a6e3c4750db6156405f84da8ff714a438d440189f6100441588850ff5348632e86571a413716415888510ed370e32381e49b83020c0554dbf8c8e365a6dec3010eaf008c3e5840b90be1d5a019c0330816014a6ddc1a7039936e616a83069b6f034c03f8099033636d63bb8db390ea1e4a6d8c4750a2902260378196810f0224043869e9b5f0a0c1984dad81821b6c0614d6385020bb225dc6d91ac512d625a84bb0d3d36ae0d381ca886b10d46d4c3c10786105221ac4350705369e38482070c05369632583789b4707d417e4da18a22180a6cfc2030c5613261f1860289871324261869e99f7196432e8cfa9b3b08c413b4d9b85720c1a6ccc11b02420ae23cfc8750f3d365e0d381e48fdf001401183ad0ea21f3e43987ee8cf31bec33b84ff063a20ac33c874f10ee1c5a33bc6fb0f9e1f5c3a7874d10ee20cc27e84ff0cee175438b4d958e06188438e4d938dfa1b041b1872c9b23364438b88770e9e1f3c431831b0bc21a226c8c5d30bae1a2418d8d8f90ce21c43e94d8d9002179c3a6885a9b1722143e74d898e96221a6b9c5750d6218446b94d878afa163a6c2c78510de1db26c1c6db0d3d360638383e30a3135fe05481328e471c0c31387229afb0f2c3784d7b81c20c8a6bcc70708ea15541f485129aef15f41d285949aeb221c3e8c87b0fa135ce0dc858a9ae3081c19a4d6f90f6215a6b6c6ff08c2148427d4d6b8dfe038418f4883910a220a6b4c74d1119359e28c869d066d359628c847b08fa006a6b1c57f0c8e078c2d1438387060efa6b0c6d50e75) (q (ReplayFast.packedGroup 6 0x1a442fc87349ea7183c7a94f8f8ec61dea7c6c3651f17083419c4f8987ae100a7b4c6cf1ed13e1e0f182f09f0b09ec1654f83841a3d0a7c0c3051edd3dfe05782ca9efb18a438e4f7b85121a7a77bc4dd1ded3de632286d7077a16727bbc1b90d6216227bac6cd0de13dce2f283229ee315d44334f6f85020ad2435c86b0e393db636a864b10a93dae35b88669ed30c1437a4f678bae1c5a7b2c281060a0aca7b1c203047d3d8610182609ebf080c3014f5d80de01227adc0e106413d66236869e9eaf06e41504f5588c213f27a9c38d0b153d461a482831e113d3e1a48dae9e9b0a0c75e8dae9e9702a415a4f3384fe0d747994f499bca180a7a3c6d70d3d3c063228f009e8b177c27d4f318d5a18547984f43867204641984f418d921cda79fc02f00353cf631a86c51112364a79dc6391b253ce630987169e6f02bc26f84b29e6b184c7654f33906a1d34710888d10d217746c9483381c221c427e85dd1065071e0e3859094371cf450d4f3186861c5a362c5770d8a219a50fca1b0e7a287a797c0a909413cb60fe83411c3d3cae70481969e531d543b64e1384fe384a793c2790661381605786c71c093c9613f831c9e470f7c2b5486b8bd217c44354f218152127a78fc5e50a053c76236849e9e370e6c24e4edf85060ad2654c34d1dbd307e6548145183d3c660e386250b293c5e1f18efc9e2b18a41ab87209e2719343014f118796128a787c20706613c361f1852f0a313c2e141869e9e13083419b4e379c6e1132783c2071b5d3c16108821309b13c0e0e0823a9de31b2c7784f01877a10f277fc6d10c861cca77ec62b00a2106a77dc7e310153be61c6860f106239cc2c34ef78b4a1bc2778c5c31de13bd6237849c9de703e46b34ef18c8e1672777c1ab03913bb605482851c1e128a40ac7ff1029207e40f885a8d471a8c23384df1bad3bae32186d1078a0f4c2ce4ee988da1272773c38f0fc2008a772c6210e35163e2e6858e8743188c1d08d869dc71bf41b0827d0e5a21944434ee186761c5a14bc2970b11375e1c68dd69dbf081c19b4edd86920cda76dc7530f56075276cc4b1103620ba76bc20d06613b5676584fe9da709f418e4ed183721ee2767c5a91b23183c6c84dd78a3e375c41d4ecd910e377c41d4ecb9b8a1c5a764c6150e2d3b1e01a80649d8b192c761c6c90e653ace3108e229d2711bc2894e858c96378273fc64b0e7139e631183a51b0d38ee3248de08a67189c299871a8e4714e43914e358c4e14e438d4e3188ce148c714c3d709f538462308dff87b613ea6ebc48b0fda20ba6e8c08b018109ce3a987b704e536461c685869af7183438b49a18d9222163248732887f17dc21f483b87ae20ea3dcc6b10f71166637e859888871bf4221487b841a375a43ac7011c6120161ea880488031bfc20048738df6364240ec577103921c61ae8e288b1f15f42c7486f80ee38ea436c6c31c2121ae3828dfe90d31c046bd48638aee3aca430c68f1d25217e38389a086d31c141b448558e0a215242ec7091cfd21663828e7890a71bf4742484f8e0238d241dc6ff1ba10c7e380831e8b0f15d42c3459b8aee166a3adc8850eb5003642f800c8fd3217c3f447a390be1e8a3b1c85f0ec51fd642f884e8edf217c3b747f390be1fd23bcc86f0ef11f8e43787f28f8b1f8c3e247bf8fc61efa40fc83b103d205e41d8816900320ec400481390c221623ddc8710f751fb643888128fc31f843f648518fc2214a414c7e11051203e3f0880e8ff31f843fc4839907221423efc8390fbd1ede41c87b68f5720e43d547a590721e923a3c8750e8d1f9e43a87e68e8b21cc3a247a790e61e9a344c86d0d11216e4358688905b21a4344475b90c61a222f3c85d0bcd1d6642d85e680471d6c01147538eb2008a3a8c75300451d263a88022801b1d2400647478e8e00323ecc7d90fc6223c39646818a920d84070831d0d0e1bf418f85e50d021774396888710f620b4281431b8e020c6a191c70106450c76380831c86431c0419047178df61c5a396c6fd0e5913fe37f84fe8a071bfc28144fb8dfe13ea27ec6ff09f9140637f85008b1315d42c4458b8aea162a750c5811d413a3e3828e8e9cfb1c1473e4e7b8afe39ea74cc61d1d3137e63158df89ae31c246b84e33840638ca6f6c7051bd938363818e0c9bcf1c146f34e038c96380a6f0c7051bc137c63818df09b9b19346e64dd38e0e374a6d8c7071b6136be3848dae8e6f1c1439b47358e0a1cd239cc7050e711cce38287328e771c1439d4d618e0a358228bc7070a2d1456383851486731c2419c451b8e0e146a289c7070a25146638385188e3f1c0c38f41b38b0606ca1c4c5810711168e2bf85a28b2315f42c845938afa164a2d0c57f0b41167e2bf859e8b3b15fc2ce43318e120cc2199c70906650cd63848334866f1c2419b45958afa1652390c7030e411c76381871c8e371c0c38d4a0f8df6283a293c7070a4d39de30c8e769c2b1c1c70a47458e8a0032760c0370c053afe34f80951d713af62fe821304221a7c75dc47708f2006a75cc5fd1d7139b606b8e6c9d7317ec01e8dd49d6f04e40998eb58062014a759c6350b3510be2178eae9d631a343784eaf806e0192744c57f03c63a22756c5c90de13aae30881b904453aa650485491175283e37f86fd141d3876366863f0afe171470e458f9afa) (ReplayFast.packedGroup 6 0x61c83c51258ff2008a891c64f08b544862cb81da9fc304ec0cc4fb380524452049c0931fc1005600780151f6502d605a911f888a0ec2841c48706f63f9c8418392a0b34164270511d8dde0c2a88dc3b121be0e4a82ad055033144660e4905d039939ae32b845089c739ac271511782ea068a88ac07307f20112889c6d5203144460148044a1f7034c0a490faa21f1b4c2b08e60908f033409e884701654436295910b88de1462858c7cd0f113f460658fd1216144262b5856d0c92441e36a8734a20b0594717510382d6068a880c06700b143fe09d81a2a1fb406406150fb80fa431287cc4af07590b5e16b82cf0d3d43de2378514a1eb192439c4fdb9c863f6a879c3fd008943c61bd8ee6a1df26b45028523142943b605582a90d3d43ae0698fd2a1d3109c0a68058a1cf109402c50e582a2015a871c0d71f9d43861bd8597075d437e3f387f09cc3192439d4e5f87be193421e4e3b8ac238ea6d9ce5f1cc236ca72fce5f1b6543762ae8512848f091c12886029f3f05f47174765895a02ca023c0470eca3e7a86dc07f053a0262856c1eb2159391e0cc8e4709c1436625e80c2a1af1eac0ec50d5819a020409e88470161434e06b848521a3026c73484e0a19f1314047c08f018543361f48518a197079c0d281bea19310e476350c788da13ac25050c5833236d404d50c38056015a860c62906ae1c7285fc4ad156542f64c885a7132542ee01a8dd4a16f17f485b509b860a41ea597c95115db0d7c49b4a7fa1362bb4597829f14fd42e60348a6aa16f41ec12050b58f9e0eba859c0cb216301f405850af8d1a1a6c0b9816d05e142b615f82fca133169c4de4e81a1323a0458050ab853e3e7a854c0db01a62a2a853c2d903c942963bd809aa14701bc850c0290085280e03c806b14d528062be857f140628044ff509f82ea099284ec29f1241426e84d8a83053229e284dc29b053a2bc284cc1f303da2ba284bc06f00ee291a7edc7771fb5425624d8413074d2c5e158907a96072c0c59581e9162d2c0e0fb81ed1605424e54384ad14e5422e03780292115424603f8e6ca11f204c3ea8320a11b2e0c32d8b2691ff02cc47f84e0a117010c3afc75f033142268448a110b62285a844c5a90b5a284a843c58515b5421606680b2a1071fa43c350818912248259ad0810dc21b8c59a508196721b945c8507f8d1a1a6c2bf858303ca0dcc176507d8bca140283dc57d0b06073283cc4331f7d41de41c8752a0eb05b417650739712197459550718b9e19a2080c68d07a2390207ec10101fa3752837c6b10b0a0a8272cc72513863962836cb7d171e12b4558506b84ea19aa834c08520cf00c46ea5065906a388418e506381ee03cc00d440b88161382830c5e90be2098282fcdbb20a641763128d86a0b712fc06250598fd2209a82bc4c7099e1a7a82ac7930eee0262829c1a70391414614782110661413e31582409acf03e42978d668cc3199c330860290f31a7443c504d88ce140a825c38d205d41261ef84551e01411e00a81cca08b18ec2e28668a087060c2b750418c363cd61a5871c8ce738c42918f348ce319cc2f4867090db15dc436503f82ba2fca43cc51b07de21e281ec50f1acd398e3aa8e629ef71b3c3848f7aa07702bc64947b38ac602fc269426d80e209b40218e430f6540e636b859ca06f178418c8864a06b1b842455033902620b2818ce73106140be2c383ff1002210a6bec3cd1af940b613d875aa0570f3437850298e0a1b54813c2810d3d40960fe831aa0470e9473b4243850e028c15a4209848608fc0e0820900354086237852b1e41358e36783051ac5407e1d284a2838f18940e34f4d8e123d3280ed01d0186030425b82e10dd123d647a88f70a4223f280ec08d011e1ba6374869ea03701a409f8196a033023c046869ea02f0f7c3268f5ea02b0eb4809c7f90ee5404600a816d03be030220fc4bf0185105e20f85ef082d403e142828b060d40361478211066d402e04c900985fa1f343be438f86f6026c7f6838ea00f165c0eb50058c4a1642801c59703ae0ecc3fc87aca0031e9c0ea4fff80de01f47e7cfcf0ea13ff6010801f104b20942704ffb856202aa222c7f90f1510fe21f84449ff30e3c3f087669fef0f441e786f106193fd636486f29fe73fb404d4ff18d1e127a7f7c64b06ee1ce27afc62b1ebd3fb63f0877e9403169c5004fb785023eda7f5c6d50e6d3fa62f7860104753f9e06b807d095a02d27f2c84910593f8e3d381d69fc3024434f4fdf80fa026a7eec1ab03993f6e04c8fd98002010a7ebc2dd05a21a7a3b2c7a50ec93f560d481ca9fa701fc04d4fd18f063f3e3bb809a9f9b07643d3879c9f87009c7e14fcb9c861daa7e4c73d13313e6604c8f9901653f1e2e089929f8b0b0c49b4fc380b21dac72180449f8300a402180e70f1a1d727dfc02f00c93ef634d868d05dd3eee0548fb983960ae27dbc6cf05d53ed601780529f6713642504fb1810202c27d7c06b00d233727d6c2af061d3eae01580589f5301dc0368bee9f4f0af41864fa5890a026a7d1c2d5018d16fe3a988390b7d3e8616a830c9d773aec26a4f9f834a06ea7cec22d0395360e38482891b053e361448f8c9f3702647ccc7770f053e5e0a88bf49f2b08347a74f398d563ce27c9c36d041a35a434883389f23117c79b4ec98d563b22199c333066a))) (q (q (ReplayFast.packedGroup 6 0x29a6f0c5571bc147ee1ba9106a3f31b541ba8e7ca3ef1784432514781da3e32786c55f08fb03bc8b4447b87c614bc7868e1508f611f48a38602a3eb0a0c1a4902ca3e709d41018df69f3701f40658f9a9cc3159c73051e789be479a8f8c0ad096547be1a7913ea05b0db476b4d8d8d7640b2321c6430b3922c66c688b0a3d31b4c325856523d147b61b69184a3d7192c8f4c3770e75375e2308dd6a3cf0eac2584f6184063d848c98fbf23cb069c11e51e387c6106a7a8c0f91ea111e62bb863707b6204a05ec0bd08f202527b5c5771ed5478634a86991e15477e07f80fb1ba947763bc880aa3b717ec34f51c584fe1aac8e24ebd8d9a0a0c75e8edca3b3451434f51d78d561bec22f88408bc31784342831aa3ab0fa428b51c588be47123aec7450eb90cd62d28334a3a714fc74551d18d9e0c1437b433585e61bda195c20d06720cd414782911bba0caa8e7c5211ea946562909194a39b04f43af4edd85063b72316c58d0c593dfe3638f7ea3970dac19a51c98d9616727c4c38d1f11471e1ea8812a38b1b1c43947998f3206fa404c8090895016602c8e4b9c9606623afc02900de1d7a7cdcf9b0161415603f80d320a946766da8198908315dc8ce41b3851606ca00bc017003221028a3c20f228d470e22488b09f1312347c48097007e04ba328c38d0d5e15d41eb851f0c1239cc3ff88131b2219441ff4f8786e23e1a8e0c4750d3d46fe31b874e9f13147c7c451bd851a006a280c5012377179418f46b78d4a1ada8dcc077108d46de7da8130a36b1f4c28085df10cd467636188668d6f15dc35b918ca2e30a148b84dcb8c861b442cf48358e0220bc41a88671c4217841914d018a3e467243ac0e110e931f638080e10a3e0f5c6e54c019a0230040af8c7ca2e308148b851b38bde180412051b19f7e04d28c7d18f020946be32583731ac116562ca83cd0b2146b678c83cd038d46ae049810489931874264458b8a3e162a6e5cdcb233931ce0e0824097ef2fdc0af8c7297f731dc0af8bfaa3532fcc637815f19e5326e045913a86ff0dfc1f84bfd97fa31e40af8cfe982b305464d814d17a130560a4814518293c1e02881389783309461b815f17810d1e1a38f06a34f151c41d51a5829a2f32514c5b11451468e19c85f90c021cec8d0c68f0a35467e1b68f8a8b171abc1c6858b233b11841eb8500a3371d6c41e458ba062162a8ccc5c30d96167a89fc365227d465e1b591848b27170c77883c10b253e1e36c8f86a32b11842804387870e11fa195c69d065614628c9c06504c946460ef825ea31f004c23f518d8dfe1184432518b839216521b3c28906ce0ce26fdc2751b9919363268dfaa31308341b58338a30f187c3374f03840a3c0a8c2c20d1b5d460e04180c2a303190413a861f0cd608ec2d28589836a16220d9c20b03be06ca2c4c60d0d5216228bfc3e30a2d45f68bc90630a2a145c23e917b87de006a8bcc47b07da144a8bbc3e300a245d6315841ca2e307040d9508f8e02423a8a6c2030c3e180a827c1cd209d3b561eb85231da9385e3148e16a04b09f419e90248f1f00343c780e68bff1ac43ea87d31ce61eec2c486e3054116662bb8598888715dc221403b8bfe00ea131c14b04c5138e06b84e2808f079c02350c581a64312805c0d520153cde3638f369e7b1bf479e4ebd8e123af2402c609100910061eb8400a253019c8a648478102211a872c06d225140de01590e49fff03347ff501b81b2406a2f1c5e3206d40f6282903c9f231b1c7c848338a9220ca6ebc6af1bad44ae13f9170a1b7035486d50e980da44aa873c06d21cd437603690e88ecb03443b250ab83ce42aa803c0d301353f0e0338fc29e6707b48034a1b8a923cca4e3c73f1435029e1aa89c6802b029c00a50c987d2437285bc5eb216d3ede0c090c89f5f0c147db486d8c6e21b27d4c06d1f5d3cee03c8fa89cbb154479d48638d7a218a42cc0cb1cb917d6369885886d31b541b445ed8bda17d28b9c64d00c609928b8c1fd06be0c6a01dc093007604128a2c287228945be6ec8e2b01e20cda868c0d721a13d8e13a8f62a2db1b246f3516b86ae36528b4c3e30a5e145a1a9c3530e39459e1e0859ca2cb362439651638db2168a8b0c22d04ed457e26080c4a2bb21943e082c8a2b7125434f512f895244ba8accd87039506f60f68585034a06f212bc20f04ae3b028abc43322ab060476351538c9a11027d2c07f01ae3e928a8c1f901ba1d528a7c4a909c945361fe8fc2a29704fc86147998f4a1e628a4c03b0072180a8a3c20b00354516142801a80b71da402d4f0b8c7e0f7c30e86029c7f184c1eb852307fd0b3613f82cd1c7e0c6a4fac7091e15273632583770e69271e29c8720916b03d40788dd491630f541ff48a78d1e1bd233dc67b1162229c29f88b48cf719ec4e3854713e919ee2a685431399098e034876d00b9096e13185f904b5179e33e867b0bcd450e3a08a1ca28337541be869f051e006a89fc2891dad44f623a85570a2520761d585a910393f4603e8fd0a1f30dec21190f89fbf032c7ef513b85aa030289cce43222144de30c859093c716144f151358eaa1db402b500380ca10848015077a0ee16ea899c027226535de3118d76a267019c022513186f60eb2897c423075944b60d281d48ebf1d7c022512b8056439a894c15721cd449e37084e6a0f3) (ReplayFast.packedGroup 6 0x23604680c88637327418d4d2986823cb464ece1b0e2d2d963dd82a096c314bc90243b987720e2235ac6b5228628824e8c6310c72274250fc4751e8d067643e887710ce20ac7a2419b833600740ce487b88aa3802435d019019121a63e8874b1ece0c6a362c0ef0a2d1ade7df915708351ad636e8743143d15361f4914c86a741f4191433386660d4c2da86b51336263423086ff06a60ccc17d89370d761a941a78def0a9a385c6ca8e0b12ea237c4c8851d07ae185c2ba838d10b61d6c3a68801107a1d0490583ff1b2226544be84470b4a37ca35ac35306660d3c435454d869e09e476b43538a9a266c35a83330c3615344cd8353131a254417d893706be1ce419943538a9a266c35a854d133621a42a089890a8a25f429e833312a21adc23082fb126e09fc38086bb0d4a186c1a9899320923de44ba85a50b8226442ba919b1b210d4e1af827f0e021b143e9887b12120d4c38e88df067644aa43dc70104fe1b143e985770d760be4812915d11be074c101917290d30ccc4a8854d0d6e0bec49b899b06be09fc35d86a50dba12043a089950c3621a4278898909be48bc484830905f234a2434c4610e02186c434897d0ac62d948c68867110e20bc396883b0c6a25d4824899290d3118431c872d110e377c8fb920b06761474390481f8d4a3b3a35bc8990d4a0bec49b86bb12a215344cd86b7131a0d7c1998741132a186c39cd22f0a6224243908ee506ae40d44c846b78a921ce22a6c9510d6e153240ed1e913111ade35b853d1fdd15364a886b7113215344c685430a8e2624887897c8a9b254435b853d05f61b7424092170e6e13c44c4868f09be153235bc81d103e0bec49b827f08c238944c986b710323fbc17d89370d7615942b3898923ce25f240fc2fb126e1aec35288990e7220764c692030e021b7424084f116c2262239cc35d04fe1c0423080e1106a140c2efc5e50bbe363c434433393320ccc39e899a866749044c4881d131a474c40e898d103e2544920898909be117c4cc82fb126e1aec3528333103212c479b889924361b444c983ab0e710cce2908ddf0e9635b48e785d501be3b84199481d903e254492089891332207429e87370d2203e48d1481d89be117c3a1923f1c4a265434689931bda156c4be8637103a264430c887a903f49044c48c9d131a207c8e9c53d0a7e43d44be481f993a263417d893704fe49044c4845f0dba120427889990df61a9440f889924361b444c986c5105e474c39cc97d0c92159c39c521ba47e266264ed24113121b7424084f113321bec5b0853d0e8637b44ca454d8a7a262449b88990a9a02bc1ae897d193a0fa46f5851a96c30bec49b881f2436226240fc27f09be117c35d86a506ba3cdc5b0881ea4832664369923f8e8639f673e8994906b0d7413f80e110690d2e1a58daf0be23cd291ec6110eb148ee71d897ca47336ac177522d8e82266a915d20112f91ef60dc8f770f7a0a928f7c36120490bee91682fb23de25428d9cdef12e9459e4c689510b6b0d3c90942fb85f616d281ac8df0bff18442ff42fba4561d04916853124561a944ca861b105a264478089090e420cec1ab88df05f618442ff845f06c226246e388989e030d54390482d8a623b9236cc867105e13ea2ffc27d067a40940dc85fe8d6b1d044ca46a3871a40d46c845b5a4561d044c6846124561ad491686a5132a186c2da853912ea0f5c351833b06ae0d5446f890903fa185c17d827d13221efc4c986d922cd1efe37e87be8d47263491685b50a7225d49159239105a26242a086a2905b242413e922d0b6a14e44ba83d70a3a118491586b50dfa1a9491d89910aea183c1c6882d10ce39cc3ff882f1ea6364420183ff1076482c0da81b90b5200fc223853d12fa237c4c991b31e0148ee6ca922ca47348b44ca861b245d1efe2bb8635206516d691689950c36118491586a524720cec1ab835511be242491a82fb84fa07f435a86fd0aea18440dc882d0d1239cc3d887bf1eee3aac11282a10b6a01c417d8e54a4731c8491652379b1620f291acee5132148ce1aa871e8d471a8c918cd95132148be1aa871ca45b48b44cc447b8c821c1c30e847a909f0d044278ec8a45b1cf4915cf6d133548a639a87370c9215aa913c61f047948960ef82eaa2f71a7431283ed0a3545e68bc917b0a2546f607b83ef0a35464e0ef91929b8f371c1e291bca37f15dc8df52238a8222b2508c5b1142144f61f1913ca4431a9422f84df0d722d2c43351778a5e45da8ebd1d710f93d6e6c58f5a9227244c487521f81f232a290ec52510e546f636d8475017e156426a4625851646f22e5c6250c8209d42e5866a9adf03bc6b74927a42e37840778926a303080c8c05211879a0f2433649278bee4842489c9270892244a90dc55f1fdd4866369869ea42f480c6d28de08a2f0fa428b4db18c361c6a28bc55d0a2d35be2ac8db0909f386c42745e18fa217846b752158a26046428d52138a621c7a908c4750aae146a907c61b069e1c728b3c63b0b82459c6c349f38a9e27ca906c3c90cd1482e2a28e10a3ef1c043e891f69b1336246ff49d5a41627542a8854913912756505854713a9482e45e88b30a8a2292904c6411bf94536320914ca40f0f1c269520580a204d2901c6d30aae1cda6cfc7050c96367a900c55b110947fe2b28736a3fb03b42b540a78c4e)) (q (ReplayFast.packedGroup 6 0x22c85d52679f92265a1b3c5f10bf219aa109c2fb130903fe10980ff06cd49961eb83db12e5498e17d8996a4c3265439f8998a4bf11b46c1525d89d61bc292dc2af060d496631f85ef085a19a292bc3c5079e10f28e4c5c52391255e4aa89590e86255a04ec09d000e06fa1eec3dd0a054956367885e80b3009c02c525387f6109c7e1488b81060302111c8870fa222243dd888b0f6239cc30881fd04fa0cf435881b91eee372411182a1240a0a940fb8dbca37746ec33c459f8382167a3a0c6bf0e81384e1ae8e12a4a304fc60b524f88de14ac8e5524d8da227322eec54108ce1d047678323110e1774396524b84fa1ab418d51db8d7e153c39651d98e0e17ec1f791d88a371c1c8ed851a9d0b155c74252498d7a1cb26bac68f0a1e1cca342cd7509bd1a0e2b38fee8cfb013420e45e78bce171a33ac6830cea19f43428872a48f21fc7398f76a48b09d4320861f1e6a490e1e8866ea483183c354923f8a461c5a91ec5750e0207f491e5221851e084419c43e187c24592607cc0f19da05146494c09861a0ad227fcc09028a322227ec82b110613fc27e85db0cfe1cb28e0c7072381486e1b085510e593b760768edc8b3f07146d585a3078e167a90bc5a910d9485623380e10a053d8e30f8f62a42710540968418a417059c76352098c7e10f2902c22500e2088a3cbc0db00ee1e5a42bc85705f9480e08b8414a3ff151c74542198bca0862458c38d11613a2e74585211d9547de1a491969b1f1bf413f8d8f1b9138fe3608a1a9a03038468088311ce61ffc71f4f8988c23e2271fc38d1b22195c71f51e98cca180a072c0e50ee9459630e900290a715048b28852944f16b42d38a268433086420151e78d92163a7a9c83b20623d4a8e9c52f1af1472e1f4855b0a25471e36686f6a2ef0e6c8bb51ab893a047c250458f8c32163a8a4d14923553e3e7c78fdea36b003c06151b3806a04127f5c55f22d93de61ba8fea8f6706c414943b58ac6018c7bc83b50f653de61e283cf087d24be23684eb09a924b64968f79125d469e364873aa347009c02b51a1878a10fa8c0c0c701821b3480c478583321e14859515d869a443a8a1c34f1be144ae1ef84550829443e10680ed2395439630e91890d3638ac8014b659e620d0c0dc8b6510f93b7e1a480a91dbd3c4e1068f12a193119c29f8dfea13f11bc8644e659cca428a83ec53f0ce506d60da899aa0d70d546f8504987ae204a81bcdcf20a6167a801c7092411132638384c89f8f00ac8724f9980d640da26fc6bf09bd287e3838a1e9e2f14bc78b4f538d5e3d4a7c8c6d323fd36463578d909eef18447bb4f8583da400a41fc6111eee06e441f4f738c3a19aa7b5c5371e293d9e2e08e789e93034c7e74037806e0dfa7a3c5252389174e2308521033a1c5c2e985d510ce20bc6b646438da2190a6d2d1f70f8134a630a8d288e6f1ccc6d2873691630f54458435386ba0d4a7a2c07d1f312d860778b609adf14c46b74ecf8fa2377c7674f3782ee427a79ac61f0c8241aa77cc63f08813b8631f8f489daf14ac87b48ff81a223fa767cf730a053b3630991c69c3717dc20e4d8d8e0207f430588129b133b343964a1b8b8e15146c448e58716128a43dca1b09fd1ce639c890a903f0f0426b48118a5635ba3fec2030c8209d412e47419c42223c3eb874d08ce150439685db0a051ce61a888e4836b1cf40da89988daf190412f41b58e8206d44c289950d4b186c71146a38c7e21ea2e3c6390a8a1cb226fc6390a961cb21ffc5c70dae18ec1db859c866701341f2841a85f70bec49b81b5836a0ffc1a78333036a1a8c1b7889907fe36544c88739131a1a944be8e3b09bd1a9639c898d07fe36544c88333036a1a8c1b788990d4a151c3fe89751bae469c3708ef889bf262426f85431bae46ca3fec1b51bde0ffa351c3ff036a0d3c1ff81b513361d044ca861b1e6a242439c898d08c21bf43528d950e42264428e85751b1a20f440886a323651ce61ff85b50369172e1a688de8b230be47c243ff836a0ccc7e4836d133506d61ff833b0b22254413f833306b61a941ab835511be242417c90250fa61eec15081b5037226442cac6210b290ffe2c88d95132215d41ff895104fe1c0435d86a50e4625d42e5898d08c2219c3ad882f107a20ec40f853d1dfe264a2e5d2130b2326644a886bb06660d6c35287391132172c39c859106760ccc17d8da5113226641ff895104fe1aec1ad86a5124e262422f91c523ee149440c89751f220f8c29e92150d1e1cca39cc3ff06ee0cca2c8c99912a21aec199835b0d4a22642c885cb931a118429083528b230bec44c899907fe254435d86a50dba120449384f11312117c39c88df0b221d0c4ca45918b22172c4c8473984fe1c041a08f2d24421f4a2c8c27f0e0215d4433875b0fa620f4796918111bd0ffe4a8899b1c2e0ffc19d827f0e020ccc1ad86a506ae0d5446f890922560be43a087d3132a1eec30d82a10e7206d40dc898d132211842c88f6b1f8d0ffe70b899b1b2a26442ba827f0e021aec352872312ea183c1c68e1b131a118428f83d710ce1d6c3fe883d0e820ffc6c88995088e169430d86410cd1386e29887410e42186c4ca4e179f92266a50fc57f143d382e32390388d471a9435148b98b5a22e21a9c27f0dfe038441a91b506a538063c8819a9be7156c1f491a12401) (ReplayFast.packedGroup 6 0x2a9c5ad8b1f21660984065816102a62dcc56091571f6e2db45b580791fce1d445b781f725ed002e58585bd154e032c83a8751068e025c1808a431b36002c5b64d9b8d3615f42c1807900ee2c7c56d8f9d0242366a005c5bd154e2c2c3d487f1079e0f0c1e88b6f16d62dd42568f330b2e002c1d84301961616f455380cb20ea0c0458f80710ea10c062de8aa70ed60c04533806725d6468a180c30125a709345ad4301961616f455380cb20ea1e0c16390b302a605845608b7322ae0c043a845bd8b7a2d6c9718b1f25a6290c97a92e8a5a74b8c58f8347060e0c3458587a9012e1a6c2be85831f3a2bd46cd81a503ce36740eb85cf16ea165c5b583c507862dbc5b680d725a61d4297ac76b068e0c345858067234604ec06384ed25f54b8e2de8b5b0bfa17cc133825f030a4b8c58581e925ea2b6c0698750a5eb16f45ad85fd0be6099c12f818503454b8e03a92e284e301e432e82708b7b16f42f985fd06b609722dec34716162134183830d25ea2db496985bd25f72dbc06b90750ea116f65b686dd078a1bbc5b58b750b2e07b432b85bca5eb1a347fb52d38d3615f42c1807700e62b6c5218f9d1b310d1e585868d0be64bd416a8b5b068e4b4a890c07703310d1e15e87a9068e008406b8b6f078a2dac89092f787a62dd21a3c2d516b60af43d4857d0b0641d497b8b75229e07540d28af520f6072c156834716824bf4533806b00ce4bea97ec57f0b0242ec560831312d6165c5b5843909960efa97bc2bd0f524bdc2be858307a22db43a8807300f24bee5218f9d163d41d62be8583003e079c0f481ed15ea2c7c5ba822b1f3a41d452152f7a25a2bd297ac2bd16161e0c346869b154e0bc406590b325da2c7c0f4813b03462b6c03a8750a5e312ac2578b6f078a2daa976d2e925d704ec0a292e383462b6a96ac57f0b06079412482d904960af45ad8aa714ce0574859514f83da1d4283ac09720ea00fc8a7830f216e173c13b514f8d3615f42bf83050572174413a929ea0eb208c3c981a115b60c341e386dd0dde2dac5b7914f16e6139425384ad154e1d5e0b880c6860301cc5b642bf857e1d5c56d42bfa5e20afc83a92e303d615f42c183010f8e1f2c3d381d5034a381c57a806f1f3a290a3abd2f1057e41d497181eb25d61d5c17f83d10f8e2dd43d381db0b2e4b5283ac0d9019e2b6c553808325ce4a1a76dcaf5034a3b6a15fd2f103d60af416182bf154e2d6c041888b25da04ec0c2817b15b6299c56080d925ee3ca4861475796da0bcc34d857d0b0641d414a875700ee01cc56d8a431f3a048415952f185e64bcc97882bf16b64bd456d92f7150a2bd414e80d503d6381c3e592f9a5c60c0a97bc06925d14bd617992f325e22a1457a829d01aa07ac976807b25c602643be87cd06054bce34d822b056a41ea978ca8501aa07ac57a81a5053a07543d387c705f941d60f5907b15ea06940ea87a70f8e4bc456d92eb20ea2a1406a82fca0eb41ec57a92f115b64bac0f581a503aa1e9c3e382f325ea4bcc445808320ea4a1a97ad07b25e22b6c97a808302da4a1a97ad07b15ea4bc456d92eb03d606940ea87a70f8e4bce55380cf05f94bc65b6807701b22bd40d281eb1db54bae14a907b15ea0a7497552e3a5c60f4c3728b6e8eaf07ac3ab82fea5df381c3bd52ed857a0b0c15f8aa716b605bc06052eb85322a1408e8b40a5d3093453352e782da068a972c121168149e62fd85eb24f23ed2971c6e316e94b8604c829525bf0a7496ed07b15e94b6e58b907b150a0a5496cc0d301314b5e94f8215008544069588b0aa1bb009c86e910116da10a496ac3c316d503ae0758dd4a5a72dcc39d92d18e52266a139c8e10b4e09ca967c06900ea2972947c5fd0bd64a3a966c5a9132d4b26964813d027e294a965ca9d010629f28efc69b23bd4b2654b815114ad4b1e2c18581006a021400d52c584fe0c6e0fe831a8f73362c3dc52c386f2061404a426d804e09b2960ce4b21854afe3c88196a57b2a6c559859715514aee95c8b76a56b4ad456e52b99712165c58752b78afa1604295852f074d4ad6568859715cd4ace0c18264a56315fc2c181e4a55f2dac2c28af6a55b38546d951dfa3be4622955c68d1d3a0c22954c5eb254f1c74092871aa10f421c573527fa4fe2c9245ac5fd0d3622d2952c183066d4a8e0b981a2a46f3ddc91b9024a54317ac38e812d0e354a7e2be858303954a7657c8a3707f22bd294dca4307f62db210dcad304362b5a94cc231022a3e341ac5297947e2d041fc8b48a52b28d4569821d159d4a4e0e582ad047d4a4655b8abb043a28ca947c04b048122d645a8336a51b0e2c250528b8be617ac33752898d1a1bd27decae90b0a2c2a741c3431d050bb6346869b05da09247de5087a10e2b3a943c11b020e3ae2942c5eb0e394a0e14e900a8b371b0c2cd528183e2398a33ec5fb0bd619f293ac5830b0249d2150c27d067e0a8293fca7d090e2c7a93ec5eb0242048c390527b8d1a1a6434d8693023e043475f52798246105293bc68d0d321a6c349816f02d23afa93ad0631c2941d6346869b034605cc83a5273822202940938eb8845715f42c1822b039542368468b96a4e305bc0d1526f95fa16145b8526d8bf61a642be85eb0b020f241e5841b093e0e9a732cadb14862b0403780d31cc949ae34692698dee2cd659a8996a177)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c2c1858120f60a5415a809900f601fc00d8ac10062290c3da913287b309cc3bd800b166203541ec8af521762b0403f8099052a41ea1ecc2730ef6002c59890db21762b0215fc00b166201e40368b1f14ce0afc1ec427381122db43d1827300f201b41808b1f14ce0f661258b0a84e7002c59880d51c0d09be0358e0681130224560807f00162cc406a8273052a02643be87cd012e1a6c15b826f0afe402c15e8d97161642b41618b5b154e0f649388ada87b30224560807f00162cc41398295012e1a6c15b80d501321ddc3c992f31cde2c7a139c00b01122b0403f8b3101aa09cc04c877d0f9a09bc97c4347805201c4021427380164b7c598408980162cc40448adb04e60a6c0858b4084e7022456d800b012e17ec34c869b0bd6160c2c0827314860f6457a82b7068e2d0485b8221021a418c5b884a3083a2334465851f118d0f660448adb04e6002c04b85fd0afa17ac2c192f307b2073c085823e87b3002c34d8097056a0d1e04489a284e702240848ada8113002c59880d5012e022403a806f00d22c7c5218a6725e604548ab90bb14fe2dcc55392f102923d12137c1f91db502260058b3101aa06840058b3101aa025c3ca804915ea4bcc58f81f50ea901263ca80d503e21d52005c5bf163e366c56d807501a609bc04484470016390c04b85fd0afa17ac471851d022e04641398a43047e0d1c470804900863f6c35883d91ccb183c81748e38d3217ac2c1858116e2128c38d89851332418c290898c84e72c7c0fb80750bfa15f42f5857f022e0464521823f068e09cc4714e5588420eb26cdc5bf163e09bc044800b1c86025c2fd86990bd6042c084810d1682290c20e8b7109461c8410f80710086009c53391570a2636ca2dfc26f00161ddc2be85830b7e290c0188f9d022a2bd45a0829f02123d722dfc26f0016390c73285bf14ce009c0218215253e2bd41108b41134639940058e430b7e299c0138043042a022494f8af507a22dd40f985f30bfa034c3aa8e070eda1e1c8d192d51b3609922dfc5bf04de002c3bb80351caa3d7656d80d3013201ec6ea4e6584de01bc0338adb14ce39560b381a28b7f09bc14a907b15ea0a7c5a085bf00de268e0858ada8b7f0224137800b1c861a342f985bf0086009c533915716e61ccc4cd872925a516fe14a907b15ea0a7c5a08089042a0f4413b864f03722dd40f9826f061e1b740858adb01a616fa137c08913460f441378b749347002c560807f01121ddc72a426f8016390c560826f14863d7458f8089134639927aec071068e4282732ce6515b60a5483d8af5158209bc521800b1c860c3c18386dd1eba019c533824b1f6f42bc0d14f5d83e6428410a81b904ee193c2df4e65958209bc521807f00161ddc721857d01a6428c96d809915ea06e44c8426f958201fc044800b0eee399456d80d301320a5483d8af504de07cc76dc3d116e9399673292e500fe002c3bb8099052a0a7c96e4e659346022272ac0991347035c3b7c3cf16dd09be0448ac100fe002c3bb8adb01a6026414a907b15ea0a7c5a0826f163e0f4495592a1253109be56d80d3158201d43aa876d04de452c533426f95b6034c03a8ac10112025c34c869b0b061604017801b012a41e45b981431e550226005879f04de2c2c1808089163e07a43b78adb01a62db432e8e548edf022458f800b0f3e09bc585830116da390c2f985eb0ede290c93e812102462d045b8866f0cba1c544d1476f807e0d1c850804915824a6c0868b70868f15f42c18215043a072c57a408980161e7c1378b0b0602390c0448a670ede290c0138e6515b6010c10a929f068e2bd2732c08914ce1dbc521802700161e7c1378b0b0602390c06992d715ea079c3aa87950332052c5ad8d9b82764bb409f8aa719362b023b7c08914ce002c3cf826f16160c042be85831f3a2bd40f3876f022a2b04015812115b6034c09f91348edf160c2be8f9d15ea02241378b0b00161e7c3bb80970be617f434d8b4105720a7c85582150ede00c4560807f0132032c5538db904c91dbe2fd85eb00a6105408b812315822b6c138c07f25b10226005879f04de2c2c18087770ede2bd41388adb01a602240178dd500f616f45a087b7853e02622dec5fb0bd608c409684151f6902261378b0b00161e7c180876f15ea079c1388adb01a61d543ca8e43148616f45a08089042a39947ae87b5a5361e2608c8b7081132bd40f3824d04ee2d6c76d82bd061a3a3c4cd836301111dbe0058e430afa160c83d81cb1f3a0a5410a8a431fb642840658ac121762a9a138c00b0f3e09bc5858af504e2290c1a3c347168216f611090aa868f290c005879f04de2c2c1808e43021604945608b7125364442138c12124f209c45a0430196da15f42c1807900da01cc03b8b1f14ce290c56d81211f3a49e45a08af504e30854855426f96da09bc03c806d163e092c533426f84de4ac416c8aa701961d5470387b50f0e4b541388b1e84df4ac41698b5b05b22a9c2be858306021e243c387b70ede09bc58f824b14ce05748d1805d148610947ce8b6b15ea0f1c0f98b7484df4ac42be857f0b0607bc0fb8af516ea426c0e585d1042a193c1374301a5620b4c5ad82d9154e0af42f985fd25aa42cc58f826102c2054c0fb8b7315822dd47db8b6b07a63f9c5b7400b8be617f43c1800b25620b6416992d5057a) (ReplayFast.packedGroup 6 0x6c03d88ad042a068c938813b017605c439d899b0cfa009c0218fcb21cd22b6240869b0afa15fc2c181cb1f7623244638af115f622b48718a7f214e3a02463c8c7169a2d640f990e2919328bc5418a79044222b4478833f11a5215e02a841b021a17f42fd803d256e160c2c0927b00360fcc34685f3034649c409d80bb02e21cec7e1867d13351ed62fd85fd0d3615f42c18109024649f4090811b066e2d4454688091dfa3ee42be8583039e231c57e405b8bf60ea402a844700da002c2f5851d00b61ed420d8109023629d440483331dfa215a463c29f115b240448d83411191215e2be85830b020f341e5801b03962b34563807b156e035c24281f31f9d202634c857d0b020e9c1e5849e883717ec2be85eb0b02106c1d3926d014a4a1a3dacab50f6a01b451a802707f6202402247b58a3a17ec2f98055088e11042f581150e42274c08a87898e2a2b5a3b9c4bd0ad5016e28e86990bf6037c28c802b075217cc02a8447088201b42be858100b60fcc1d383cd0796127c3c490e70ee6203c22789c90a4615f42f5857f24e60294390928713b2276c2d38ae68f13147434c85810afa0fcc1d383cb093e1e2493980a5250e2b5a3c4c51d0d3217ec06f85190bfa1a6c2f5833b066e1c843c4896501c2272a3c4c52312be02a419f891080b701b4015844b00b6201a3b7c6e5132d19f672c8a4c8b7f12b447f43d9972a2dec2578aae8603266c34686990782136c72c42c3a0da0b0c25484ab15510b0e5bc84af15590a6e045906681ff2b9c570868d01fd08de7e5804281ff1bc4044c6e1132d002e0058a8501fe129c0448b6f0536044c095811f02522b045a08adb1486036c11b90a30ec239340dd429b80162a1414d808301121a645b8849d24ea19f214dc0ff01121a342fd86990bd62a9c26b829b05862dc424e83010e4236a46d9430181120a6c5b8800b150a03fc1618699093a0f6456d84a70222049c1808ac0811303fc27480888603290c0378846811303fc04484bd154e0a6c5b882c30bf617ac2df80ff011212f41808aa687b317ec2f583d88cfb17ac6ea80ab0cfa3c046d945bf9b660f3c20a4301853609ca14cc2ed132d03fe0058a8501fe460c553829b16e20a645858301078a2dac1e98b750b2e0b0c3b780a50b7d0c060058a8501fe460c553829b24ea0c023b7c5fb0bd60f3c20a871b1b6516fe0058a8501fe460c553829b1baa19f45b885eb0afe1c6c50389af0a46286214cc00b150a03fc8c18aa7011215fc2c182c305320792180c00b150a03fc8c18aa705362dc42fd86990bd612741808adb07b3046c08e841d0e4236ca180c69900162a1407f9183154e0a6c24e8b6f16e202242f5857f060222a445988ad0a3e12b444f843516d50a6e0058a8502260a6a161c00b150a160c2c0927520c60a6e08f8ac115b60c0414d4299a3061a342f9856d20fe0b4c39a40ff8112002c54285fb0d3217f42be85eb0afe160c161808302e23e7c0628189030e375456d8ac1057a03fc5ad8a67007a0134094812700962dc428c8b410e420c4c6d9896b015212740e783c515ea2dac1ec82d91662036480d81f10532215a1eccb0b0b2e4bda161caa707b20b0c56043d980162a1404280ea85870f64044800b150a17ec2f580df0586047c08d811d02ea2dc420e87211b66029475c42c381be0f6409d808900162a142fd86990bfa1a6c2f585830b022b6c066829b16e20b0c0938b41066e1c842df876f16da10546d98199014a12743c883c50ed22dac8748f3f14cd1dbe1e18b6b108e12b43b745bf8afe01dc03a806916da2c7c53383c303162dac1e88b5b04962dd41898b0b0b2e25aa161c13b15b60a6c06f8a43026a01bc86a82bd0b7e2cc416191008b7f002c92d8a848537033414d43d98276002c54284f301de2b0470a80810256047c0948b4115b6290c03782371f810c060058a85027a051456092c714cd0bb62be857f21110afe0418dd484e717ac38d408996e602245b88273158213d42fd86990a2615f42f58583057e43047808300857f17ec2f58089057e10745b886990a260bb46d94301839e2bd45028925037223da176c0890d3212745b8827315820afc2fd85eb083a2dcc27a851313560f3c94d42bf96e602245b88273158213d42fd86990a26002c54285eb024e2d043908715141109ce0058a8504e6043c521427380162a149638a6716e6041c56d814d21ba1da4700408996e6002c542808916de044c095811f02522b045a08adb1486050c06d827281130f3c0058a850112047c56d408996da2dcc0058a8500ee02245608143057e03645988b1715ea04ac094819b1682290c3c982211c86428215fcb7301122b040a1829b80162a1409581291682290c139d08b046f0854110929f15e906ee27082fb09c9022600581131509002e044800b1662025c0fa81f1163e4bcc57a408981122db40058b3101aa06ec553807d057e290c11b80990ef609cc3d1807906022c7c58582ed256108de0058b310afa160c14a829d05362bd45a08237039d0afe0dd8aa700fa02245b6800b1662035403992e104e7002c59880d525dd06ee0448b6d00162cc406a82730ef60afc1ec8a670ea2390c3cf85bf15ea0a7486d8099158201ec00381bb20ce290c899822125361e245a045bf81122db415f800b166203541ec8a670ea2390c139877b012e)) (q (ReplayFast.packedGroup 6 0x16042098f9d074e2c0c24083c125623ff416c87728ecf008400f80551d024ac416982bd05b22da455981470f09126e07f926b001607341e48055162e0f04740811325620b6422887b5162e3a0495882d9003e07cc4708a99108e2ada228cb9103e62bea07fc00b039a0f2402a857d0b0203fc5c08b9100ee114424d9095074e292408983f3158e4444476876688a303fc02a800b039a0f245c080770afa16048548a8b0eaa1d443b0877708a212041d383f308261fbc524445181fe2a2c02a90a9001607341e48b8100ee23bc5638451022e2922228c0ff00aa002c1e490a915162e0403b926b11de2b1c3a887770eaa1e547ff900703322ab403d813b217644ec536814b16c50ece89c875081ff002c47b88f100aa15f42c080ff07e60e9c1d980db0902234a1d9c00b079201542bf807700ea22b4591824b2576264a07fc00b039a0f2447b80550afe03fc03b8075115a425c591841304964aec4d740ff839a002c47888f70766015406d80ff08a2202c3a880231c86203c88883c91cd6238a228c05501b63824228480b80aa036c011880f10151146210800b079201542be8581212a2a24543842514a23f847df40ff839a002c47888f700aa036c2be85810ea2008c7218777101e1fbc4058413074e12042058e3d119a1b74228864f0b5a03fa405c00b079239ac52347efa4d61a34022800101320a54378830e8767015406d800b079215f42c083b309020e9c20990970ea2008c721880f08962ddc5239111158a011489987ef14d612b485d8aaa8767015406d800b07920ecc47f88cd0896202c7269126919b129c02a80db00160f242fd85fd0afa16045bb84a9095a2e1c5558f9f158a23bc5449095057e233401e48ff80160f2402a869b0afa160c03b8075115a425c5bb8b23119a104c7ce812d15122be415c8b49053e243a1d9c0db09c220843e7840b00ee01d44568b7716460ecc12592b891ef0f0400548f180160f0402a800b07922e2403b80db0afa16044788a4f0ea2008c3aa8e43101e1e540cc813b11ee0e9c1f980452266112c0128a710842019247bc05501b6002c0e683c9171201dc3aa8795033204ec3a887770902126c2058a91094e1dcc803807b018523c602a800b039a0f245c4807701b615f42c0909508262a441d3848108161d443b98777053643ac56648ef80fe3f3a476c80f1cd5238e5448113158923862bf8583162e3a0457b81e5095a0b6454c48d39c0e209c89348cd894e12b42548aab170e061c8c147bd8d621ef2464c44b1c721382404c13f21d1073600583cd00160f240e646b580ea01bc51d42ed81b6033455641cd80aa1ad4456800b039a20241768b9116022cac06d81ef1cc50bb62f985eb101219b434682ed0de2265a404c5eb0016073435a88090be619a413b48098bf615f42c08efd074e20240529273251e375235ad26b001601541e0868d0be61a642f58eb10e36265c334926305da1ad439987350316232424f80a5258e44ec3da48c993da1d0c4f741cd8bf61a642be85830b02072c0e68efd1e420e9a456c077217116a64f585a913d1215e17d891e8f6b2b345c48ab323721dce5c890bf16fd03fe2be857f137626f42d889b481132b64567824b15a2069403d8a770d321a6c54b8095058e04548008ad70eea1eda02ac0550016022407f43018cae41ca044c00b0796002c1e6800b0ee6022488b85eb0be619a475883010d1a17ec399899b078210f44e392a90d6a2772268c16d23050c061e483cb079a02242f585f30cd23ac421083c10d1a1a643da81a301d605d40b6885709a21ccc18082c3171e1b845004857a56e38523dacb8916fe108c88b8b98811329c4758808914d9015602a800b07920f041e687b5079617cc2f58eb1100f19a414c47b5971210945bf47738792002a2d5d2671335113607581a28837108472c4177948a10a4526405b82ee1cd202ac00b00b601541e08adc80ab002c1e4805481d703a4075405580160f3402a841b0f6a01542f985fb0d3217f434d857d0afe0f042208b7f150e215c091880907e60424028812124fa14645618b45066e16ac22689db12d60d0447745ab93b223b41a08962889b01b42d385ab089a38dc40380cb01ae1da45548b791f5604ec0ac877316f9215e02a83c1150e17ec2f984410f6a01b42be8581148a009c42b880907962de406b927b021a049475c8ac3116a01ec1d384810a6e3f4c456877b042a1d8c02148578bf617cc02a844110ad1ed61e08b7680b70154005805b11920f243da841b8236047c20d47b5879a0f241d485f300aa17f454487b516be233413292b107960af416c8b81155605747f38fd10f06390c46948cd8bf60ea42f98055088217f41308b3315122e24346869b0afa15fc9798af9056e0a7448b89150b5224641e586f68f6b17ec2f980550882233412492bb0afe2a241e58b8111c626fc24287b511c1238e34c849f0246238693b81a2919b17cc2f5866d119a2c8a469c57d0b02120424283a717060fcc2099133148d23365c4865912fd1dc63d587709197055c0a88a4124e228c2464c3c915bd19f616c92b080b7002c02d80ff87960f3407f405b80b619f400548c786821c5a246c45f091919f62fd83a90be60154223844100da1a342fe869b0afa160c2c087b508360f2c0868125023e4adc01e833710ae0e9c29b83cd24f6) (ReplayFast.packedGroup 6 0x425c1e88a4f078629142cb800b0afa15fc1158a370b0a267204cc19b00ee002c1c5857d0b063e7404c88ad0b7a2be4017824b16922c3c07380ff158a03a415f824d15122d7c14f81411b6d03fe2c1857d1f3a2be4005838b0bf617ac8348a8921560854901805281d301dc04c8aab158a04f420980770132066c456802f1baa01ec1258b0f003a02c416380fe81cf01dc04c800b0b06066c2be8f9d15f222b41258b0f034a00bc6ea807b071616f400e879d0f461dec0748aab01ce03fa074cb49057e1edc54440e7803e0b1c80040998b06066c2be8f9d00d2002c34683d1013229c452c8585078629a407383cf14da06f49588249057a29940ed829b0cfa295437b8a5f01d2050437389d711820eac05f89fe83b729945368a69032a002c34686990afa294c26b84ad2106051c52888af20d206320dec06901320f3c53683c314d2002c0cd83d114e2160c2be8f9d14b21614346857f14b6165c0de86f1144506f61e886e114e103a65368a710d1a15f42bf86f714be1b9c51140e7879e02642c1819b0afa3e740348a590786039c14d842114d2002c1e88a710b0a17f434d857f08ae03a433e8d9d14b6298c19b90e10b2e1fc44b5879f21960cf40de40e980d202641e88a710d1a1bdc14c40e780d229a400583d114e2161434686990afa294c1e78a6d09ae12b44fb40e3803a0eb204cc3c30bd6066c04c8115022e1c84005838b20d21a6425185fb22ae144c14d80df005e375403d824b07a2160c2be8f9d00d20074346857f09b6038c21080e703b603a45398a8f14f229ec54385850b2e12bc4fe41db955e2e540a483d881d30074005857d0912026c3ba877b0f9e1fa407489e713e2148c1cb40e980160e2c95790e11f79039e5598b01074e2a445ac8b7f029212bc14f8f4481c700bc6ea80e900c902ee360827f0bb902660178dd50336092c1e885830afa3e74346869b08a2076c032824d10ba10c41e180bb20f202648f58aff25a22bca05dc07b001617ec34c869b0afe2a5404a8a9915362aa495e8129034a0dec799896b0a32038c3d44099801610c42c2802f03b6066c0328dd504961a3434c869b0afa15fc15f90790176146c8f583c3133602645478a7b09362a1a04cc02f00ca1a348f5899b0d361a6428d800b0b0a04ec6ea807b049615f42bf8099053e039c5aa8b07168a126e4e285971419039e0058585005e375403d824b003a04b4118805307e6039c3f587e10f561dfc04d848916262dec0d28f3281cf002c1cb839109120dec5bd4099803a007c2be80990eea1dec3c687a3219606fc55c8b15000627140734431833600bc0ed824d00ca11441e8868d15662da483c91eb25a22e620edc451005e375403d819b07a2160c2be8f9d0d1a17cc21084330862126c0ed824d0e764b445b441db8b06066c2be8f9d07a200bc6ea807b08a210842198431093616fc0a181da8b7f092c0058ab9156e2b0c87081a50fee1eac79941db8b06066c2be8f9d084210cc218869b0d1a092c00f800b071617cc2fe857f049a1cec19c8063133616fc7de8585255e438457985970fee25ac3d5835f03b516fe2be88b681c7002c2be857f034a16143a380e31419126e34d868d0d32146c0cd824b001617f42be857f162a2bfc5658ab116fa2e640d2849b06f616142cb90e1117e28343f881850e8e0ce40718970893705041268b6688a3114409d813d02923efc2198aca875b0eb40594451833600bc6ea824d082601ec0cd824b003a02c41e18451058e2d743b283cf16c5114603d8b0d0eca0f3c58844138f0238021ecc0ad003a002c210843308620f645bd80b306f60eb63c387f30759066e03a80770d321a6c96786b5164600bc6ea8413015a066c5938117025202520cdc07500ee2c8c005819b09060f3c592419b8d6a4b3c28e802f1baa002c1c5869903360294251419b80ea1ad496780771646104c0cd813b02923efc2198b288337104c056802f1baa01ec2f986990bfa1a6c44b819b1652455c0c58abb012a0ce458e825d0bfa15f42f5812701462c6c6dd831315d608ec4818967037223520cdc19b0f221e0484284af07862c82209c02f1baa4b2c54e829b20f22aec5948143082643ac3bb87930335104e54e829b0d361a3434c90790a3600bc6ea92cb001612042448b2708223ed4860853a874f2b3453891571731015683d8a368017002c1e58054839b01fc09f90c481ff09345af405580160f342be858324d603fc02a8b9108a207dc0f68b2516223e743c292b080ab126c07f926b0016073402a857d0b0616043b381f703e61dcc20983a709020f043da92b105a619f42df8f9d153a2c842568ffc8b7f29e45798a9915ee01f40a385be8f6b15f42c18b031f3a3a023b9c0ff0ece07b424d926b00aa1dcc24d80ff0ece07cc93581f70fde007c33e87b48fdf17f42be85eb0b062bac949907a8f6b4ac415e82d300aa092c3c28a79146e2bcc54c8a59028e468c6c290b28f0b15f42c181cb0456426c7b182988ee71dcc010801f0afa160c53d8b0314723a0454d907b03960a5410a8fdb0f2606640a2814714b6093458447738042007c2be85830cfa29ec51c8e8120f6072c14a82150f091d9e24d80ff0042007c93580550afa160c548876720f6072c14a82150ee6293c3c2cfdb0f2606823b9c49b152201540e6926b01fe002c3b3857d0b06))) (q (q (ReplayFast.packedGroup 6 0x128c04a8aa30912038c529806b00822a745598f9d153236642c2909c8083007c03683d11555007e003809900160e2c2fd85fd0d3617ac00f811b021e04a40938ab515c61c8456b83370082015456f841500da0fdc52b878912ba0c4c05b40558132001c00f811b0b0615f40208f9d021e049c56b85eb02521c84571800b07160f44843805507861c5455a92c90afa15fc4618a25031a092495a40558b0615f47ce800b0716046c1e890870d36043c2fe8127066e2b5c2f581290e4215fc12580e307864ad4051896b12520cfc5124041800e007c08780990236049c34c85fb02521464569806b14ae038c05280a320f617ac3908ae30bfa08ec567821b11e9007e0038099003a002c1c586990082042408a811714ee2b8c251807d0912026c3ba87cf003e2b4c035807914ae2b7c1e1915701d62b745728fbf06f612bc72a401f81322b5c53b800700160e2c34d857d0b063e7400f8acf0572022452b40418082001c04c86990d360254071805514ae01b41e78ade80ab1a6434d80950082001c005838b024649f4251805500da0f3c0b340558d3617f409083370d3217ec091851900160e2c25180e30afa160c52880551f3a29741e78a0280ab002c071812314de12240908a6324fa1a6c2c185811b3205dc52c4041800e002c1c585fb0d3217f434d857d0b06160425080411f3a007c073809501d2048c090927d1b32146419b805514da29445378a6314b2121c0bbc29f12062474491801b0682148c025804d11cd015634d80070082007c07380e902421a6409185830afa3e746cc927d00160e2c250806d02ce0f4402a8b9115162bec5a68b8d0b0a0a7c84041678d3217ec28c800b071617ac20a8db3170501562c180070afa3e7434c800b071612840b383c307a201545468a7921262a4424189e280ab002c1c5857d090e01545bf8b4515ee4abc84e405580fa0152074c099003a002c5708a7714ae2ad4243807d00da4b2404d8adf0eea0f0c3c0876515b9039e2c1857d1f3a1a64005838b0942026434d8109022a2b8453b8acf14ae2b5c15c848701130a7c036892115be0f44843401f8b06001c2be8f9d0132007400f86990d36038c04a8109049a0222020c09900822b4c5708a7700f201f456f83c315ba015625680548083001c34c869b02120254071804101d229b425680e681d301b40358b23164a0f0c2568b2081cf297453483c314050106020806b14a201f402a8a6c81c7160c2c08f3e80ab002c24390d08083002c1c58b2514fa49fc03e90d0800f026400e800b07161a642fe85eb00aa01c407380e902ce0f0c0038b2115a62a7459284ad2356038c08f812514fa49fc11f807d071e010447940e380160e2c2fd85eb083a038c593400781d2039c02a8067013205dc00382bd256206f454b8a5715a20b1c05bc24d15b1001e07480e7078601540338099003a001c1258a5714a629b453484ad034604ec05b878b016b20a40dd400782ee03a41e880e70786026400e801f0016066c0de8ae115a24ad456e837b095a0ec405a87f7000e435a0dec3d10d1a1a6c2f581a31d620c3418782f1245e0dd42d5419b81d20f4407381670786015403380990d1a1a6c2bf8a9714a64af495181a305e205d4161894082ef03a4073868d07a249a20b3c68d0d320f0c26b40e981ce0154038806700e6026456f8a6b01d22c8a07fc6f50edd03a61258b0f17022aac34686990d364a8c0d18b5f05e205d41638b8709aa12ac49a40e7878a039c02a806700e60f3c535809915be17cc2fd91170879039e1e7805500e601c4591806714d6092c587809915be2aac34685f30d321a6c2bf83d3078a4aec95181a3089a2d7c17881750a360b1c5c384db0e66270c4a140e387fa120c4d2405580aa291404c8a3501d2038c0ba8a2d00da0f0c52340e381d20154522868d0d32038c2fd857f0b020f0c32683be81c70f1426a405594621a3434c83a901ce28bc03e80550a7a136c07484af0a7a002c1bd83a9013228d434685f30d321a6c09d80e302ee28b40b981670e76146c20d899a80ab026451a8a4d00aa28b40ba80e98132068c51a405581ce28bc005837b1462026451a838b0bf61a642f5806d00d6291c51d83d1149e03a402a84a3083a292c07f8585146e4a7c11590c1034636cc077813681ff002c24483930fc21dfc7ef4055813228d4517801d021a04945198a3f11963d1414a829f00a903a603680ff148d039e51880e7095e12b45268a4901d228b403683cf148d039e005837b1462039c523806d145a4b1c519808103362934211815501c5066e0368a2d01d3026488b8a3481cf026451a8a31003a039c51681071466020446580b30f1620a41e781bb1491039e04c8a3500160dec1d48a310d1a1a6434d92c71466020487f80e30842039c52684db0a36047c005838b0d32292c1e784f51492127424189de81cf1a3434c8175023e49d41e784d70ad50266005806f00d2066c04c9097145a0f441258a4f14720f0c522837b0b2e039c51880e91466020409e81bd0762111484241bd8786291407fc4ad079e2922074c00b078629141bd92c722ae28bc5268149095e447c42c40e780de02640348a2d21760264037819b00d228b41258a39212e0f4452783c3148a165c2fe869b0afe28cc0738a3f066e25ac189824d1481039e04c806f033601a4516824b1472) (ReplayFast.packedGroup 6 0x20ac7aa80df12ca3e2c49549659f1a25423f6c8c31321122e1b185210d56118473b85c907163cd446f8ec910fa1fb424584dd0de21b3c49b45cb8b962542128c521239e371476441c98ae209441268734835306a40e449638bf617cc2204961884a3f1c80983ae853b00d401c8260813b035414e809c92bf036c72344e3895a01f427146c38a56144a10dc13f04350b162ba827d0e021b0c8cd82c492bb150441d495b8eb63b423fdc0ad1d3604f40a28bea8a5314a43fd85ef2215229e45384a0831b06340c880630ad124be4978b9d00e2310a497c07300f22e6a45ec92f117a27ec2a18a0a9287191448d432384fe0c8a4a0c1ab039d106e13e833d083524c62d285be925f24bc4f988b2925f15249114299867a0a62475c44911d524b6366892e89ab13544ad49299252197432c8cd4925332f432b8cbe924b196468e49218d9a2482491c179025d248690386f0923f169c91b491d8c223b4248dc6cb0b8640da14cc27d246e40942d287d50fa61be473987bb05e60a6248cc9c31cb5218e633814517d9094e129842f0c05210618286f287db0fb48ec47598d3e12742cdc38b00150b162d38f76852f0e6427784a083c7266c23689890a56263429a89750a82078c295845d0926123c29b8a0f058a24744cb869d0d1e1cfc37889090d5a1afc2d28613053e38c419d8343067e20c4417874d1ce6223414b89911cee170c4b688fb142e081c198835b11d90a5e14b823e858b247424789971ed2166c48e899703c614ac29b8a0f091e124c347845d0a6a1bc44c6926112ea24dc2d285c50a8239dc4c98e31132220c4417874d0d522124420888d10c60b14476459b88da26220f1c91d0a5614dc507848f08da1a3c34e845d0a6a14744cb89f9141226cc48c83d703c620c43a688490d7e1bc42cd88fd0c2e1d6450c85c50b86287450a86311235166e93085a5111a171450c863511da166c1ad81d30ff9247629b8fc892372234396923d06b6246a3acc88d0aee18d4476875906b607f448dcf8312dd24662a08a0883c7282471489b28173078c05c49179e22127a48ac4eb132d24460c4888a921f01fc941490380e2381a402c337201a1a6c1488ee08db315dc1d5880481d7055c07545d98bb6176436c4901a22a0fe47fc47898f123bdc6eb48ff85020aca255c4bd084f05c48c14371810212ac059405d884e0172105c0671c961fca05cc64522c60eec031837104ca083c1058625003602e47c348f78d821b342758ea708da16fc17985a5059602b42cc48f38b8a390482244b18d0e0c721cbc6cb072e17141d486f109ba12c2478c42111e224c46fa896891e31714744892c91db18d492448e78dfe4122472c3d10741238e2e4866891c3175427d48d58d921bd20e3c5c9038d234e356829e919b09f43de48af82a6033c16088af2162368a2cbc16f0b2d0e9e46683a71a360fe468c43a787fa0e9a466cbaf17560fdc5d348cb82d2068a464c6910de9231e34c88e50015230e3548d7a91831c1490c48bf8d2e0a4414782071dc121ae34c868f0d2a21aa45bc1a7045a3e748ac861922c122be06780b0915b034425684251191174e37d85d28637185418d48ab867e492a2eec6bf0bb922a606c81a0912f1aac8ff42198bae0862429c6bf10a521763568b64908f1aac74547bd8c221ef2215c449085520fe3848f1285431ab41504301888e0c02405c615118d162e31c921a88ef150c70243eb8c1e162a030c3eb00c111a60f3912c87bb11a41ee43e18b020f821dcc47707711fce03391a2817b0a3405e47ef80223d8235bc1810d6d067637f819c8f7f1af43df47e98df63b323dcc6b1107d194637f8650807717ec01d46098c12470a31dc3f90c750bc63668f58809f0e9423984d91bb2013c20e408f811e0bc23dbc13f17b51ed61ef91528f4711b4275849e8f3b17a42f784408f1b052c0a38bdc8f1320ec8188d908f0f115430e83df082a0e2c00590028f0b365c36585c51e6a163c6d5443b887610dc3014773897a031a3b7ce4903751d9e93188a88e77036c0cc44cda19e3f5c06080c7099a406227cc28109f11bde10f834689f31b6c7ac432388c21b04318835f231a1a2481988871c421cb427c8322816704f405941cd80d2073235ac2b1208e3fea339c14d0331154623686cd1ce908862a585511155011e11080468c7701bc888442b87aa18cc21545bf8d9a49722dec6971c5637f22cbc2d523023e822c9c17b193513d66da81a089b703440594061841e018401e44d588922582257c6472332414c2c9449b8d561484765919488a30f2420e444d8bd21cd2218c743132d106e81281b90f71104e74885c50d9e3a3c16986f287b31ac47ab43ad8a621c6a1d3c3fb1a2d0e5e31d91c8871f09ec11f4313871a149418943758d96171474e431b86be0d0496243139e6239c46b942c38d96171437842bf8d82363a14fc5410ce50a668378d72847f15d472742378c263b5210dc15902a231ea0edcbff02aa2f2a0dec68f0945066e6588f9718e105de36489cc82cf3224691814719c903ee30a831a81d7009c0338237234502de13e86b30a4a184c05b40e98db60a048e040e7871a35ca05bc33f193a0c72044c0fb0522462202ac157218501066e084910d3d007e307904a800f0264005838b0d321a6c2be8583000e007c54b8123023604240908aaf14e6)) (q (ReplayFast.packedGroup 6 0x96c10f892900aa196414a82eb12d201c403f809f0ef61d8c85086f7043a13d4156865d1a7d015632c82430242048c12d821f04ce24a40548295090225a403f809f0ef61df43ef80550cba357469f8ca70e2a032c1a2826b04d1015632e8295090202a412d8969043e099c494807f013e1df43ef82430242048c6ae8d3f0e2a0d141358054853b3cbc2cd869e84d309a4703405584b6090c14a84810152314c10f8cd500fe027c3ba876917162e240218597053a3534239846d00aa030c0b68c1c843f090c12d80a9021a042c0848659052a120417589690cba01c469f8d5d0e2a087c1a287db0fba1de43b18fd9013d090e12d80a90902196467d8295048625a239cc14518c516766298d5f21f6329a27ac65d1a150eee00a859b20310ede0c091b284b70f3c12d43a39eda031a1bec3050b55096e12d80a90792129425081e300861a3c32488551fed096e1e7864f08b614d412d434781a6467405043038d1e22140f142e7829a051465642cda28a006c0d382b8858305340a28c2a8577035c0658c7684df033406d8c2884db45c402584d884b702a41e484a482df022c06240eb8152245a021c659008605bc6758075090202a462580d3052a03aa0b7c1f502de0d5414a848104b60354050877d0f9a25b4181425b808602a461c80d900ea07d4731416f808602a414a848102de33ac625824380ea05ce06980ea82df010c7a5869d01520a5424080ad19f601d406c896901d713d405040ad87920f3c25040398e66060c08280350072097a021c0a9052a120405680eb1896010c090810b024a2ecc6618d3100e201fc014809f0ef61d8c88890f307f634b41e48d2e808702a462584811e960aec69386910d3a0a046df8d9702e60a742ce8c911766087c0388043004a009c0149145181a330c1dd920a81d702a414a848101d605bc15e82811e96048406781f512aa0bf45cf89030f9505be14a81f501d6033c24080a9015a05bc090810b0486096c7ef877d0f9a0c0c1aa896c84b7033c0fa8b9f185e01c412a8bc702a23ca43f9424384de3f7c3be87cd0ef61d8c06781f512aa0b045da825b043a34241668d9682df03ac05680a91e96090c15d86910d3a0a146df8d970b3a05bc24080a90d3a0a7412a826d1fbe1df43e68dbf0d22365c2ce80cf03ea0a5418182e7026e14dc70b837703450bae32e8bba85cf1a7408683c51e4109b60fa8c4d173e2f1c10f826c82df033c0fa826701520a54240816f04de3f7c3be87cd059b25541818e2503690a760548123122d09be6288c2f010222ba0b7c0a9021a0a74251837d003503ae0fa80ad01520a5424080eb057a0a0415b8f4b034e0d440908125039625540b7425b976a0d1c666416f8152231c5498c2d173e315427c82e921fa04ec0b8816d18ae2f1c1d19253094a0f3c62940eb83ea02b40e98edf01d6096c1aa833b090202a40b780d5052a02843be87cd06b6193c4aa83030dba1aec4ab8743059a07f439c425b890202a476f816f01aa0a54050877b03ea05cc12a826f17bd05be5488a93185a05bc4b240eb83ea02b4075848101aa0a54050877d0f9a02a44aa8303036a38946cb82b70d221c2a075c267015230b462892e7178e05cc1a8812102162e7c61780eb043a30ec6d590610746361a0b9c243057603146cb83b71c1502b612d80ad1a2612040548c4b1fbe1dd43b4829504ce24e41738d2b034605a40b98cc31f323032173c2c705ce3e6c69381530216330a056c48104b602b47ef877d0f9a033c1338939052a25aa056c0ad015230f47e2825a815b02a412d80ad05020bbc7a5868f024a25c479042e79fbe1dd43d382c71f3607540a98003198604245d9821f00e2010a12dcedf0152259c616825b0152259c6168a9315220a041738f4b05d604947f88971879e25a632e8c5284b702a45498a9104ce4b9c12d8c5102de031c060896906f1096e1ad825a92cf3b7c13389711922259c1ad92e704b525c61338939052a120406a80a10efa1f344b5c96b060525b63a1899892d71d0c835899892d31b4c1438f5892cf2ce459d8d2b192205bc173896586f2031c06086d320310b9e0b784f905ce43f24aac0d5201202824a6c61d2255251e2f585fb08310aae155869e927708b40294939927224ec0fb81e91a2524ee49c8d0f03da345249cc1eb03f207d468849358c0614448a444c5898a21aa495c0d9250121d61eb887491e7196463448f197e632bc0a88c6e9107317c658814517c9086e10d81570282054c5e5421b833604fc09e8bd283b7002410d813d02862f72004c0090436076a004cbe118b2057c65c40019cda121c00080091201010e7c780429103016c0d147ed8d92068c02d85e9254d016e02d87328e4f0e248a2470b8c961cd22edc4671db243222e5c0e11056362c78f8d6a86a71b1c233852306a516f636588f28177038405d44fb8d3616f2245c5490a42122c27d874d1102223476488ed13261c2c39292610b56171479a88de89f71524245873f08c2148439e86ab1c223d5427d80df01c217542ed871710ee220c47691db1b261c9c2e5897e8e4f1c2c4c489930e4a16ac70e92608b97172c49d8933126a387449c45cb9f1a25ac478894c89171c2c39285ab0e4e1cfc1b083630a92122c4a38955227e3e3406f82510b951c9e35585490e4e174c13c836106c60d6c29087ed10ee) (ReplayFast.packedGroup 6 0x21ee04180c490e335242c28d0690ab25d44cc8525130907060e0801a9083227c22488a48e4f03dc28787270d3d20a641485090abe068c09748298272440c09b48258292308a3efc7fb18c91f761e081bc8f9b0f144b147cb87be45d23bdc5eb0bfa09023bcc9cf089226b23aac7050186444c06345ad8b6216b44da473783fa423a375c8d113311b66325825e8d1710a4894462d81a63caa1c4c01b09b20e222d7c98b130513d609882310265139e5138a291449138e06988ee838b44647ee81c480e3138c03840ad8c9e244a021c64f0ba202b42d780431a290aee27382ba808702b402144e7819a036463f865b1921138e03a877880e31de403c807117490b7e0a38c4e835f06bc16f829287770eec09e814319590eee634814919b10c0e843929511f10b6e44f82db1165066e420819a85b7148c45d42bb819a03646464095812a375200bc581002d0ade0a98cae853b01dc0668f2a852f2f9c0a28c6084db05345e4426b994a04f4668421b80ea1baa0cdc19b04362f840ae8c5880ab01543754243827a051c0a48cca845f01fc862405580f20152056c1f703de07d40568d04800b1d543b083fd21e600147734217842e2662021c0ad0085083e4a081cf038b160c34f40ada0be24e2021c1f103f2340a01ccc0b028e2f3a00ac26b0a6e09a439b80150072010c121405f8a6e087a021c7051ed21b241dd80c1018a06147c8403984d614dc13480150c9e02a41358737008600e429b821f03464a8c0ba8f40808714d422d83c908660c0c250403984d614dc134826b0a6e087c39b8f690dba017c01c80430ef2120414a80a9038a3114618826f184e02b449b80af104907163e6877f105205cc66f82bb09cd010e00a873704d614dc10f87050d92010a0c9ccdd197a04f464040ad988a1b6461840438a6a02a4096802f1f6a1f7c054829d052e451200ac26b0a6e09a400a90ff04d614dc10f81771131005613580150e6e14dc05480ad0d1e0f443bd401584d61cdc0548193094211b434780150072017c3758537052a120410f86dd1ed21bc406281c5078e1f74107822f1886300c0218c80845f1bac0b98c3f07f213d2107cc3118d6337c2718cda838b1cdc054819309421a3c135853700be1a6410f86f103c611c434e8015025a0ae40e282cd0096083a0e2c0a904d6017c39b819309421a6429b869d025a0ae410f80150d1e1bc40f184710d2a09b40e2419384d614dc134826b0a6e087c39b86c92055017e39b826b0152193c117810d034609dc0c9816d00be092c8b884d91e5e0e6400d91450129064e117826b03461cdc054819309421a3c4e681e2832718b4117826b021a1cdc29585370716124c005887b0c9e09dc10181a30d16220c18690291fae0b5c27c82db22e615a40c9422f913a21c43e5862d0e6e09ac29a852b0a6e02a432782b7079a1284347869903c635a445382ad045e215409748a781520ae41a882768db309bc36c489d8e6e09ac29b821f0de2220e364826890e31cdc135853710e121ee1e6877a8f971cdc13585370152193c3e588718d3a3cbc1e686910ef51f2e096916105711b6672484e68c5b09ac39b8537043e2354134417f806a05fc08245b7886222ea2d9c6d9132d08be117862c8b5f16dc2d985af144507362cf81cd0f9521564e6864b2291210610d88830296051c5e447f39e6e47aa3efc47108e60b3413647dd97362eb45d084e317511f6e32b8c868f9b3f7c05080d719051f2e6018657180d1df65d8865717551dee378821e8ef31de4037807717551de65d1807319b91d8e36788408e8705140a48c0484d709ac39bd06b09de087a37bc21f1fea09a2375cfa91e76300a36cc5ad1421195666e865719c5167e6238657188509ae13580a91fe21bc4121459b97de31ac0af8ce089eb3114621892f184e2f0c4568c4086a7338c6238c07039a32fa135c0a9048609ac377859a868f1bec4ba899313121b644be426b87a6090c0548ff10de9090e835821f88622662021c145068d00e601c859f0486010c37b86ef0dd602a410f84a109ea078a10fc3cd0085085e4ba8523131900e612180430dee1bbc810830520d6087c135859f0a6a124c01c8f1908da1bac74689cd133226444ba8989131a24dc4a888990d520d4a01cc21f0b3e14d428e826b04861bdc182847308e21a6434e869508ba010c37790210dd641ac13380a91d1a27343258ec50e6a14f41ad80390676085c47e889d131e24f44ac81fd10e1085e32e86550e6e237c4ba898d12a2226410b88748073192c39a8e8d0572083c01c812f1f6a071239bc975131a148c200459f8486010c37b86ef0b3d1bde02183d3043e1bdc12181e31eda0c3237bc0430b3f02a42cdc3cd0949087e02183d3043d16361eb887a838b192c107825f038a3f5227ac9cd03450d1647588e8856f1c14134426ba0d609a63278261a4c2266a121c04307a6090a12dc99904af0d0446f4243808602a412183cd114d090e327804320423b7c13380a9043e1a7415b8f4b079a12940f1812d023211b423984710d321a3c34a89cd1eda192c39b856b00c2090c2e88d970389090e347859f09b1087e02183cd1e5d07162c681c50242006a107c64b0e0a069c6d5801b0b86163410782571b2e0dcc130421d81a60aea090c20f1d82097a035c44912f901560358bf88087099c05484810086))))) (q (q (q (ReplayFast.packedGroup 6 0xedc03881a9000a13c41e984810caa13542878ec7006a43d43248e031eda09541868939078a120421e850d07763d22287c03d045d141622081a9000a13c412483b702623b1c2cf8884849306a42788249000a3bfc8d08441076e06a427883d30902231c3aa865500e2087c77285b300d61672220c3b703450eee03d807d00fe04144798c5a876f00147f742498a6e0922117c92900e2195411784d4849306a410f4229907a362c18e41cd8b361d0c8d28c84832700240c98657077506a60028ec480770f2c1e78416800b001401d81a90226044438f821e8353001401d808509de07340d4855b1d1a0eda0d4d2c7030206a20e6c03b000a021427786c90e0a0734324855b079e0f141e987cd08820e1c28241cd8076001404284ef01561b24089870507960f1439380050766060c2b541a98e0a1b24042865d113e08a487641738352180a01dc173007600142788115039908e612484f082e708e4327803b079e001427884810a523dac29b910304ee3b9403883d30caa143c1ad84d5132e26440b9903512a114a601d821e8a1f1c6c2f4859f0e6908e601d84f100be001401d910302720d3c10f403b879e00ea114c50f231d00ee1e9803a82ff24dc7098988807700140bf811702ee08a41d3800502fe00c43648705114e00ec28780930c0a3a8400d4229800a05fc36487050796045c1d9822924ea143c11c83c50e4d08a60bb817f0a520ecc39886c9000a3ad408a81170e3e1c142b58229049a091411a87cd1d1a24d20bfc17f105200ee1d9873102ee1b2400287050ad63a3401d417f876600140bf850f0a121b2438292750de60b5c153417f8766001419386c90e6205dc382856b007700ec1e28441049a05fc18080928c0b1bcc807869e8a531b2474b43b38d921c2a002c3cf00090e9e1f18f22809301240d040058c9e00141d3805104ee18141d943a7800a0e9c27886c90c961cd43028f6d018e068c294852f0ad60f4c1e287b5049a0baa32ec4f10c530f4c3794605874e05dc27845d3933225f44c68847130916be35585d28a530f2c20b443b8a6616da1d3c00509de09221a3c69b0d323afa135c03d0b6d0926299821e846725444c9899111be247c484421b8bd2386a02ac21b00a90016119800509e1064e3fd8193027e1ce20c9cbe9027a2f5a002c0050c9e10ec13b8f7d07a608cc0028177034610ec32782770c963db406383c50d921cd4124824d1d1a0f3c29e83cb1b9641741d3855b113201ac0c987fb04d616bc1a38951217a0c5466a406b80d625d2282c6f3010e43b21d3c53b074d10ee1e78177076718141e983cf03460bae01e8898845314ec11442bb9172265a119c4ef04650a4e46f8343121108e637982d71d3908ce00281cd9be2087a0d7c1af052606c412f4193992a30440a88cc6807b1954494813d007a19743ed403d8caa064c32c8778800b00f427881cd000a00f424b864f04ee08cc021c71b043d001601e83cf039a0f4c49484f1092e072421d871b0c520f1429485050ad61e747da82eb23063b9477584810796068c7d6865500e20aec2d980a900860ecc00282391aad14160e6803d09e2125c21d871b0bd247ec43d8ee5079e0f4c77583cb0a090bae3be865905d5141609d8fad0152047409380430caa01c415d8f2a839b073401e84f10a6e10ea0e6c03d09e2193c0e6850508351c6621b82468a0b192c28241cd807a13c40e6859f8d1e245a0e6c43b0e3617a439a85050c5214a424083cf07a607342b583c5236e1e720e6c13b03160732282c3cb037a22021a9cfbf02610736494865506a619640e643538caa086c4948353045e25a226ac59f0cb225a221dc03d043d0d160668aae807b1b2401e83d3052e0d121d3cdb3245209343db4297855e1bca11cc65d074d08a66d981c983922342056ccb3052e04fc09e8bd4807b05dc27786c90c9e00f46f99229015a093413b81a31eda031c1ab853b1b661eda056c4ef007a37cc056853b0e3248bc3648f6d07a63a72056c3cf007a192405687ed0e360d5c09885ef1f6a0f1422040ad89de00f46f98db3079e1354364817724521c140d18131015a08a460d8cf91176334a114c7050f6e40740e4c65d11d102b67da8239040610ea01ec1770d92193c2b580ad0a0e14140e4812d0e0a09dc11982291eda192c01e80c7012a180a3bcc7df125114160bb80ad0c9e116c2b585050d921c147b683d309aa0a9e34f86f3054e3a72302c75509ab0f4c18040ad8c9e05dc0d180ad083713d413b40ad82ee15ac0d18e150c9e116c36488eb0e363b943aa85e90c0a18a439a835b015a04c41aa834f1f7e074426a86ef0ef2086c20d88b3198224ac65d441b9126226c448841b11291de63fd889889ab1b241a2cf6d1d3902b638d86290c0a3b943bc8355069e02b426a841b068923ae27781770ad6068c70a875502623efc42a87b6917704fc44c48b3917622ca474c6571a3d234668d86591ab922ee09f813d0cba2f5a459c8b3027e04f45e648b397de054463547fb98ea2fe40a88cb48fbf04f465347b791321f7c3fd87b71d350c0683983010cb22c8a32accfb0ca922be66b813d195522b60a3814b17a1209623791ca85cf0b9c4128bde914f0f2c44e4727a4ea144439348a58a1214ea44fc0f923f922762f585fb0829220e2f585fb08390e266ec8e0f0711025634d86990129) (q (ReplayFast.packedGroup 6 0x74c0bf441b8a9a266c4cc841b0e7a265a2a6c1c90305106e0c18b61033a2152200c99912a216b41a088df038221541f9c4591e2d0d0e2e786f080673bd4019910a847f11ec42a41fb992e051460941c98e0e15342b841a988de072428a419d88de03bc88585f70c3e173c24e83c904ea19b20c7c7071bb5060e130823f033a193c0fd83431a8233c40c1818f0a7a15b42b4813b084226244c6899912ea1e5c2338613080200fc0d48134831f351c45e80ed026a04cc6f48fb510f6063a0c1c18307e6351a0c1c56d030615a21f9c8bd1bf624621a1c1fb033a0fcc2d58e57131226344cd899912ea237c71884670d7e0d0c417874d1212206c4468397132623b41ad918487e707ec11f819d141e16ac1f989190ad22e4c4c4898d133626644ba897d1c62119c35f870f105e286c433835b04f23c3a1f9c61f040e1c2420d88051e1e037c1ad861f131226344cd88530c6a09d4743899283071c24103861f083620140c18f0e83f708fc0ce8a0f0f0e24642b48b931a8e25f44c4898d1336266486483db0c721afc23387130e1e20c44178a1b1026219c1ad81fb1e4d08fe1308217133208fc0ce85b30e221e1c1f984810ba50fce0ce85b3047e1e1c2b48d4319e616ac36e83f30c9e21bc22c8d3c8b671e1c48c423f8e2a26620e0cf21015235fc34e847308e204e415c8031038106762d585b3033a26244a889991cae08fc6a3856d1ed224dc11a91c51a6626140c18d7e847f26644cd8951131a14844c280a91f0204cc49b823501be1d04792419d8b6608fc5a78a0f131226344a8899b1332242472b86bf08ce09f4356885b033a1d344708716847f16cc11f85aa8b6f1be43678306847f283c4c4898d12a2266c4cc89091cae085c29084670d7e1ab413e898524c21c4481189910aea08fc432875b111220641cb899323e623b446f82350d9e3b422d9c5ab0b5a3da42d982690b5a283c4c4898d12a2266c4cc8e57132a24dc11a84670d7e1c3c1a0827f0bb2237c39681c711123dc44c845b38b5a26344cc8521042e25444c28999068202a478388de8b5b26644a8859f867e24222cecbff02ba31ea0dac1b5126d166e482894b11ae23344bb458780160ff41fb8a468a8b002c1c5805111050b7e16f8c2a8a670f4c1e786708a5324cc17c89068a1f261c282ca13071a26c2273c9850627237c484897506262642194c29106523b8226ac3cf0cdd12e62f785f70cdd11e61b08958888303b4872443d8c1a23e221dc4610f7d0d5e7578246846b2cbc4cd403d8c9e00f411a835704ed0b6e295803484db0914127860284672ff416d8cab028a30820acc15917e908be4cb82fb134d076e1bd83b08013076c0048863029209b201ec3d3079e08cc21d8497007a0494096813b09020464117403d846610ec2768119024a14dc01e443b89da08cc21d812d025604ec08c8125132e0bec117443b8466049411984ed087500f601e85b688771d9c08c803c816702040594431a37a45ea11cd2751b6508ce276821f09da0f4c772835506ae0d3c1148e230bd208e436987350e660d6c25c86430465073623a8d80807b1954494803d028612f40e6441b8d3622fa208c0690ce5023e34e808e80b3034c02c440f982a46a20edc0df03b502ee1af80ba87cf1bfc23c406d8c3616f202ec06d00b90dc606d83708167033405942218a8a0882137c0d304dd0ee61f383b88777183c7c443b78d3a3bb202cc06f00b10e8e384914085d718048b742e78f2a22a216dc149029a2f6a15dc99b04d725f42a2898c847348b448a423589da087a118ce53133108a69318984839b34844928d5e839315b42b883e9221506f60de8d5b177a0fe46ac40718b5a01c20dec1bd176e0fdc5dc41bd87f60ff46aa41a981da064e07c856c80bf034c62440359bba442a002c00500be268401a84f08087010c457814302923192021ccb718f2055467f4035800a017c4d08035092e192492b85ef008501c684c89b880bf06a42788035000a017c8c18f7910f5017e2208035092e126432780051dfe06a402f83d31fde01c413b905d1e2a0b9a02fc1a909e200d41db9183092e11041e9805f0e3e04441e782ea80bf0f3c00281a9006a11041e983b7230609ac76381cd1131015638687150452161a01ac005006a3fbc1d1403580aa001402f8035037a015408b8441000a193c03883bb03920f4c0c941c9835200d41db80550c9e09dc2db823504621c720dec4410352001477f81bd07a60edc02a807109e214cc73c82e6837b06f40d4803500aa11041db80051dfe01c41e784f107a6064c01881151d6a24ec6f8900505cd017e1e7805e837b0edc0d4803509e206f408a8df10b6d06f6220864f083601561e78005006a06a4220805509e20f4c01e91af022a0c346f886f680ab06a402a83b709e214dc2db4055835200d40028055110a072411c840f037a13c211cc2391cbd072602a8035076e0f3c00288850d1e472c8d083d31f6a072478a82da80ab06a41db8055087613c202ac3cf006a0edc7df80051dfe06a4220805509e20f4c42084810caa0aec2ce43bb8822116a02fc05f21e908e63ee84f0806b06a411c803485cf10c42db84e7049107360e6865904930b9c600405f849a468201ac1a909e206a402f803480e3093473f4035806a06a432782771e2a087a01ac3cf076e0e8c28282490882) (ReplayFast.packedGroup 6 0x2c4c1fc80468147000408980038002002c1c585fb0d2617ac11d8419000610f470a8135055e37041768189000f002c5718b831592292c55783f92399000e11d825d0bfa1a6c19b85eb0e3a000458b877b0d1a1bc42d2800b071617ec20c80970afa000c05486eb252e166a001c23b04ba1a6c2f5871d00022c5c346800b071617ec20c86990afe160c29d80030a360c1405181e51d72001c0c3888a84bb04ac000423b8002002c1c586930afa04a421e889d03810716005838b0d1a1a64349857d055a0712026c56b06de15a2000c1010a2e002c1c5804d113a08ec12e80010b0e269c24184891515097628b800b24ea1b742f5811520ce1c8403d8db304ba2e3211dc04d1c2a002c1c5889d0a2e1b742a2818984e636ca026c04d0a2e002c1c585fb0afa17ac08b84190381038e26580c6809b013436e85fd0d3615f42f58583056e0cdc38e84690b5a0ae47ce812e812b026456f807915a501362be868d0a2e1b742f985fd0d3617ac2c1804d056e0cdc234812f0e3a16b411d83050396038c6fb87350a76249c76181891f45013628b800b0afa025415b812f009a070215bc51700160e2c2fd857d0bd6484c0e0425f810a1a4c05581130879001e176877b0be617ac003825f0b5210dc838827684bf001c12f4003962e37041768003060d097e00587511cc6390c56f8ab51f6628d2001c5fd0d360cdc3bd800305a61bac15b863a80070af400385fd0d360cdc3bd80030b521bac12f463b80160e2c56b9297147e1d7c55f4003800e000c7318ad08b532b3c0f38ad0886f002c0d08e630f2610dc7218a3b164618ec55d425f957e4354551425d9cda2a3211dc69b057217f42f5823b0dd5038e2f986990bfa1a6c2be857f0b06426c7ce81e504be097496180e288d3002c5a68a8321222afa176c2ed0b5107563468693049619f41a3400380161d443a98e430f560754234800315f2445451b40018dba002c5c68b83151a000452547558d1a1a4c6dc824d068d016e02d82608b532b840688a96886f07bc0f48ae88867265c17d85a8848f10dc31f8433048e19ba32fc65f23d11d2e26c849e8e871c1c6d041cd8ade07342b847338c32462a306c3af1df6113a15bc60d0e660adc63747418dc61b9469346e38dc61b8469244ff89fe339239ccc5d028a2f8a399c14702823172306cced192604f466240558c1a0152398c03d00091c4e2df83c70aa11c3e366846d218e13ac40f470b8d9a13b437a46f7a54a0cc2339c21f132919762148faa893b135c1e0849c8cb306b48f2405f8cb2036402f465999d2035461a42f9932e0be4484426f88da135a10ec26f043915160058a8d159242445c6421d843a15140688c248cab24dc4cd898d1c7e25f2311c5c31b0d0be617c89368bbb215c4cb406b80d62652294c529130105ce0e8862302e508960dc86110449040e08185dc8ca307f438091be8b9b186447143a18b9a0e82321c5750d62256a1c7c6c7071d168e31885a28bb73da46b184dd23e1168e35f85411b11140634784a0888f1abc1c686410c3e09d479a866f0b4a111c73241e18c8e07842d1404f8c56013a258c4b10a0114fe23386b90a7e0eac6ff85db10622124370886c84cf18440dc86a31d32169413387af1eed181635682368bef11c478d45dda3be02241b590032442377200fc6af003d176613e85dc8ba7174c4cb443d8d1a10f220ac55d0829174e91689948b7b190413a91868b6714b48bf40fd8d321a3407e42a78ec60a9a262c69d098903f634d80fd0a3515762f785f70cd1100e92c8ef885030a042018cf48a9b0554658816118b11516137821d1865145e34c928d0015137e005838b128d13167828338891b02a4183443d8d361a643ac428188060a0220dc41b0282494220dcccb02962fb2201c4030486319c0a78c5e82ab05540ad8c708807050409e8ca0880304fc09e8bd0877f0b045e24319982e32840a28cf4850332e40a98c7a847f189c8f1421991ca116a0e4c46f093d067630a843c806700cc2f5872104c2067401986990d361a4c34687590bd61c840e441d38a8a36ca0e4c00b071615f44c689991cae26140e08521129a15a45ca41c19322399c4c2419da4ea00ca0c7c2190ca100ce38f8032830715d4380827d233635ca0bfc281060a3d943679238806709840c18ef3030626244cd89990066063c2d5817f033a351c2a5897d01de47520cecd41133626242ae897d038208d40ce8e8913260eac69d83c1077e34dc73b80190b9e26440e58870833b15740ce41c192fa262469984df0312221c64c874b095a230c69d8991078239da0cec99b12fa18e45a789510e02262435f80ef16c206746648975130a184c355845f0e2e21fc43e87e90632219a0bfc99b12a2262444c854f1a8e07240bf88de831f26644a889890b5a0d0446f81c1130a498c35581c7132218340c780ef16c2145c09a813312ea25f401f809707aa0e3420188150919063e2d6899b1312254444c83610a9e3da449b8379015e354464f8571098a37ac866403383061004019818f01de11f487b8854831f266c4c4895111320d842a781d31a6a0de4320827504063d8c8be818f1f7e4642019c183080214f420d81d3113203bc09a8033047d074e46f895102ff266c2d5836103fa05fc70f9025126e3da4484417f86c21f4c71087c3111e23b44c98e911d12))) (q (q (ReplayFast.packedGroup 6 0x19a20a5c14b1915073e8c1819a839727042a788a2838b1b8c3a08d44836f0b348b84189877e2f020c1c00106ad05660ac8bfb029a05245ec4159983e33f20abc36312790276140809d0a9a090c62f415585be30da08ec14f0a99042e085811d02b6053c0b18be0823b042c20d8cb902ae2ffa085c10b023a0564658411d828605345f2410b883633d2080c403087d03f61c18da881f71ac40c140a38d3a10c201ec535007902760a18154813313b4490408f8d1e023a04ac52d047d02161138fd480e31c1c393405f8d5e0eea02dc0db0edd012635882c4807b0a1c1db400b83e20272003c1f1121d000601e800700021a342f98273110216aa003c03d00160e2c02d8189000e0f3c02d400780be01c42d285f30bd6001c2c38048800f160c2c0803d00be01c404288c7014a006c05492750b4a049c02588b50b0615f40e7803d0bd61c84375800721dd0216000857d0afe10ca038c05b079e016c042803d118e120400585830b020f4c5c480a50152006c0128071149e24041bd83c516fd01c601e85eb024e012c390807116b1021602f805b07a602141e78b88810b000400583f7045d017e02d83cf00bd01c645a86ea80bf016c1e9803d172e00042f985eb100d016e01e80010afe1a4c21e857d0866017c349803d087a002c2be85eb0afe2e5c5738b910132120c06d89e924ea279402d89ef1b66074c29188f500e23cac20590f10a86129c5bf8435173101c62be8583036e072c580405f807a0004005838b0afa15fc2e8805f08b2227202fc3d10d2600f421e805f00b608e202fc0010d2600f421e822f0afe15f42e8864f17060f1c01e800b0d2610f4000899705f62b8c5c680db16f60fe452580990d1a1a6402f89e109c2135c410829b0f9e1da43b78ac92262202409d84211f7e29ba02fc001132e0bec349803d087a2b8c5c680db16f602642bf89eb0756113c407879b0341016e01e8272809319a4000857f0afa01c44db92cd137500f604283cf000202141e88b35007a4a1402d403d807a04ac096811900920d5402f404980021a342f980490e6a16aa042c5eb01461c7407d80a3007a0254000869b07a6498c07e8129010a41ec7a58984810b1a6c159877b010903f6000869b25e60ad453f85170bb903ee04a83d30002498c005838b0d320c3c79789848147002c1c585fb0bd6484c0518537001615f40e040a38256028c04ac0010be617ac334867280bf0004187405b80020c347b685aa807b00f4095805a807b02542f5871d012a017c000800b0be615f42f585390a6e13c401e84d50a1d025604a80a387a6017a04ac5eb0be619ac000867280b700042f985eb0e3a016c335867280bf000428b822880b700042bf857d0ba217cc2f592428093000434686990d361a4c7d0824d1d7d011e1a080fa8003040402d800107a6017c02385eb0e4217cc334804880bf000402d810d023e048c26f8001008e17ac0d1871d09de017c07e853a80b7016c02385eb0e42000434686f10b9e012202dc68d0002011c2f5871d00160e2c34c869b021a047c8d5812309be14ec28d805f0345011e02d83cf008d017e346869300bd011e04a80470bd61c6c2f986690092000204ac3d300b73ac41e8868d00b61bd202fc17502e20d1a02dc001023a016c000868d0686367413b85f30bfa042c1a8875503aa0c1c7db826480b700042f5928b008e1c6c024c68d0be6016c0d14047824a0002003c00b15e216145ac40018d1a028c00083cf038a01240548001000e17ac38e86ef0be619a404a800b0716227402f84ed008d025600083cf0092000400385eb0dde2c5c094877b0be619a413b80948093001c04a869b0afa160c11d82b91f3a04e404a857d0b06001c34d823b05723e742f5800100160e2c2fd822b0b0608ec00380950bd61c742be869b05723e74003800109de012211dc001079e071600086ef0be617ac33480070e3a0714183422b879e10620e2cf6d04c106261e7889c812b00041e78001012a1a34314409580021bbc180928b132902162be89091332264474188de8093160c2c0853b20c604ba023c00504c1001e005838b008e012411d8001079e011c2f5871b0092049c000868d010a0a5c08884ef038a37045718345000d0126023800100920f3c4534049808e231c00085f30bd61c6c02483cf20e249d46d98b83172e195c04a4049808e231c00085eb0e36062411586ef24ea36cc024418980020f3c0c4423b824e220a0e2c111255906260c485eb0be60214336804700160e2c44e830100be231c0938587136106262f585f3010a19b4023908d012b011c5cb800b07161a342be86f3038a49bc509405f812a27b2024cae3166e2a3457e805f01320122023c12b008e1a34051c0850de50256005857d0a0902161e98000808f046400083cf00021bbc0e2800b071617ec2f583c5025a484c02381d500160e2c2fd85eb242617cc334857d010a1cc41308e2303810216005838b0afa15fc4d88a1714264a7495d858507f2293a023c0010dde17cc2f5866900160e2c2fe857d012a08f418083030bfa17ac11e800b071615f447d89b114264a4494e838d0b0a06dc2718a9080030004944400384b62542000c10100022c5c005838b0d2617ac2bf85830b02000c088808504be0a5418281e5014610f444e8721021e49d400d8db3004a2e0c57e8a4b16a2) (ReplayFast.packedGroup 6 0x35c06880dd15022a84596810705b22af458281d90f52390c0224057852a0ac402b4045823e046c5a78a3d0052011487983fb167e0f245a345b787962cfa007c00f1542032c540857b0af2041c08d83cb079e2af451e8b3f168e0204014875d222916a6014841f823628f20ebc1071579015e0df8aee801f0af400e80210af615dc007813b02ca05b455e8a610056075c58281d90ee2015a0ebc00f02da29840b88b5302760b6459680d51502047c08d8b4f147a494c061c3cf168d003e15e80210af615e42bb800f14c2030c03d808b01062af4540802b01aa1d1c59687a905b2076458240c3857a0084515857b0af215dc061841f1b5a129c25b8b4308360ec43fb87ab03b2075a007c021145615e42bb800f0186107c6d684a7096e2d0c20d83b10fee1eac2cd81d7960a0b641718b2d00820354540400f804215ec2bc8577001e020c0328a810842035459682d9160a075c3d687f9075e169e1e28b428b3715ec2bb81d68b2f05b416c901107a60f1406381e51b8640e22c8c9890a9e266a1ddc3bb1d4d147e4cd836106c625447c68936889f09d4101922687cb148422743e186f60f841068f8d0c820d941f280f12326006a006c00d2149017e0dc851f01ce0fac42180df1002205c02f45878a8648522c2d2471e61160e16f88d488270d3c6f8898487070f7c1c143898a92226207ec41301fa0a2c1468388889b147c4c2420981521132102c111122d03ae237852b01d5012e1028c728027004c007804b0411024e7aa8984810f021c049812e8b03068c09a457f8db6106a2bec5310d89156607c8f8c8a9b038413e833f20ca4132129c61f1e6a171412945459bb2096a1c3c61d058a0e1c115452d82922fd2260ca1f0981146e29a8f208a2f36c40928e0c8a1f36c408c8e0c89a70cfc43944338a4610ca260c56f1bc615b2248cbf7029a05245ea417387be00542488172803f169c00f44b38ace2684339417382e635da24ec3bd1de1101631e82c4839f14ac2af84048267073c099449785361bd20f0c6d103c112460288535074a1f2a226c497060e1bd2225ccf718320514651441987823ba2170c69105c10dbe20c836f0e06112c36685d288970e741dd8ea70ba510661b784eb0ba50dbe1b786d3083213a4170cf1d073a0b8448844198da60e7a090c12100c90e7e226871a873b11b424e42eb83fa0d8419e88748183030426080c685bf13ac002424f810603148af824e859b460c44580831b8236b425b841a852f40547d542918922089a136c0cd1f61093e25b829684430fec22591dd01350866445918305ba0b4425b8226807709b429a824f05be0d3410c900d01da41441038d6700a21c2414882210076129408383c3227e0db4445856f09a600ca148c26d0a6a0144148403b8a6a00ea136c34d04324034076826d00a20b340d18138859b14e41a6821920a20db48f9826084db09b40554291873e105a127c34d043237e4127905084330864136c29101e232a210cc34d05d637e43158709043209b46b8421980a20d34103904f05d618ac38480f5003647cc166839d04321062216c5251e710b6e07c82da87e313b48e340b181020b1c05842cb85961b7c259425d815213c2060c25d0181094e13a82030e0a0adc36489cd1d1e45b431e866f04a610b436c81e50032004432c805107e1141612e80c886df11b41b744f989c6226227bc0ed1f25138e0bb822889ab173c3b141cda2d214bc0e643458d9a0d12266c56309c613542ac85650a7a13dc27c8995132209844cb87030d9a38d44ba8789130a00547b585371be216fc178890911be1e8c19d85a504f2133227cc559131913de4c684f704c2188491744f7932a13dc8b5826089ef24244cb827d12fa237c1ed81fd0c1613dc759826089ef261425784610d661efc4c944e38aca266a246cea7091a1e8a26ac4d50aca084c36e86a50ba5137e31b857707b61c0430a81fd0e6e1944819887709ee202a26bc5c11cf6414c89b44d58dba15942d5447588ea0fb46e944cd812e1ef2265c34f1b2913267b483d30ec5103623385430b95101607790f68503149c07991771c5908862068405045504761e9855d24ad0276140811d0139072e33d81cb0cf608842a085491141130e136866e896b16f415b842f1c6511a635d8590889f0384355827d067e1c5c24d88770bca3d6a21fc3bb0de910f62ba860f116110de2e485b71d5909de1068276839708840e5443584b2094a219c0e10cf100060008742848f000412344318002197a0b9c00102e50a9e00082a685570004155441b8002409a194c001065109b6000826c8817000438c412180020482129c00104a5100e00090fc877f00042cb43bb800213321dbc00109f10e0e000883e86f700048b2436f80022302178c00105e10106000804081d300040744357800249521a3c00124bd0d1600091c0860700048c0430180024522176c0011dc10b7e0008da685af000480142d38002367a166c001202d0b1600084c8856f00048a642b38002456a157c0011e150ab600089f481270004049429b80020b5a14bc00121d909de000866084e7000482b425f80023d6212ec0012031096e0008f5e848700047bd423f80021ba211ec0011b0508ee000885e810f000404342398002130a117c001096908ae0008602844f000434f41d58c3a41120e9c5f10bf2)) (q (ReplayFast.packedGroup 6 0x3c24380570fce1f84411877f09c243ac2538deb157900761e48b47003a2c642bb8575007e1fd41e68b5703ee196c2dc403f819e209c01f8007018e129c00e8b1907922d1c03c800f03ee03645a586e109c900fe00e8b1907922d1c03c8007001e04ec01f804502f205f456a8a6116a6392c02e403f8276007458c83c9168e01e40078abd007e2d4c0b8818715aa4b04530403f812e0f245a383cb1696003c2bc912f09521f3c41081ba806300ac3a2401d87920072012c00f0375007600e8b2d004a0f2c01884a715aa2d1c03b8b4b15aa003c0dd8e4d05cd00c60128ad5168e01dc007857b0af200c4530805b00f6022c55e802b027e00fa02dc007004a2b545a383cb169601dc00e8b2d001e032409d8e4522a2033a018c00710f62a040128ad5168e0f2c03b801d165a093459e805b019200c404bc3c11685016e045824b157a2c140a081eb0c5901662bd8579018a031c03d813b007f1d1495f4025804a00be1e58b4a804b00745968b47000e15e42bb83cd07822d5c5a1802510961f3c1d8912f094e1d5c5a9401d968e001c51585790aee0f341e08b5707962d0c00e8ad5008a0efc1868abd167a0c0c4b0816d14c100765a58b47000e15ec2bc85770aea01dc00e8a81111621ec253800b07620a5415887f115de1e7c0f981be803b2d1c03b85790aee007451e802f14c2109432b860c805f001c2bd802f0062031c253824b1f0a2c12018cb4b168e01dc09d818716a612a402d401d812e2d1c0ca803f003a29844918195000e3744097401d800e109402c813b027e374455e400b82763704240895e800f002c582801d167e001c0f680ce800f0af42bd857700162c140ec85750f5a214400e8b3f000e2d2c1e68b570dc216ea00ec03100162c1415e857b0af215dc2ba80d31502020c00e81e715de3fec24080d10725034e0038b4b00162c1415e857b0aee015c068c7eb0f560772018c00b160a001c5a582bd0af615dc59681eb03b21ea43f380311502034402b8b3e81a32cb40058b0503d60af42bd857703b2001c5a587ad10a20342018c00716962cb415e857b0aee002c58281eb03b21eb4428802516ae00741e68b3e803b0af42bd857700162c140ec87a90fce1e9c0038b4b001e15e42ba87490726120c5a7811f02522b540378a3c8017001c5a58a2b0af215dc2ba82d905c60ba4596801d0902002c1598b3f07261fac3f287e710721f3c3c9802516ae089c2368403078e04ec5a183b109522d4c213818715aa2984034873a8017007416c8b2d05d20b8c0038b4b006221340058b3f01a30094067c3cd16ad00962bb85750dce07e42dd400b800e0b6417182e9003a3dbc01887f1150212045968b4b145615ec2bc85770aea0e2c1c987eb0fca1f843d2877f00162bbc0d3905f044e3a9423784d9078e00945a183b1075e1d14254842100fe2d4c55e817d0ad500c65408481165a28ac2bc85750eee1e7c3f3800b15de069c11384d901ae11b45408b4b09262d3c7d28abd220a00c409c40578af215d42438392803b08a416c82e90dea001e003801d160a0b64067401d80ae001e00e82bd0af615dc0038b0503b21e9c56a800f079e2d1c03b8748803b0af42bd8577000e2c140ec87ad0ff2034415e857b0aee001c58281d90f521ddc00e8a810af2441455e807f0e8e00a451e8123169e034c24485b6800f007454082bd05b22cb47b780d515aa036c1e59105157a001c57781a707a6446206dc0d515aa02fc0d140d9801e449406840d585ca2cf406a80d9027605047178abc81b300840078f2a81ab003c25e8b53029e008479540d3801e3f4a068c5790aee129c25f83b11685015e0f680c0808315e42ba8392803b0af4515857b0af215dc2ba80d100ae2b5408f8b4f003a3704020811b090212645828a3d167e07641fe87a90fce0e5200ec0d1003a2cb415e800f145615ec2bc85770aea0a540698b0503b21ea43d387e70f8e0bfc36e80d50902126406bc393167d035616680bf09e1034e00e88ff01a2015c56a84ab16a6020c08f8b4f1456041c55e82e505d2069c59e841b22fa056c054811b096e11fc51e84d1070a0e045308b430d162cfa068c01d019f2cb40fc80c187a62d5a02bc2bd145615ec2bc85770aea015c6e0848109322cfc0208b0503b21ea43f3839280830b8c174804080af007459682bd001e28ac14a80a905fa0b343e4813b0f2a065c010c07701850076515821905aa0b4416c82dd017e01047d7825c801f28ac2bd85770042003c56a80d301b603640668a8116962cb4550801d057a0b4416c82dd00822c147e68056803b003c56a80cd1542034c540808301b22cb406d8b4b145615e42bb857510f6093c82d84a7090212645a1911b167d003e007801d008a2a840658107150101160b28dd0803b003c00e8579157a011459680dd01aa033c5a58a81154212ac445887b16a604ec0b684a7097e29845a1809f88520a5a022cabd008a2a040658aa101ae2d2c03f800f004228ac2bd85790aee15d40688295018205b453083d300562d5c3a38745109a1dd42dd82fb013d034655e80451502032c55080d7169601fc010857b0af2034442587a70e8a00ac53085970b362c12068c00f223a2d5c01085770aea16ec36e830a808b003c183801d0042015c3d087610089015e2bd857500ad003e00e80210af615dc15e800f1696) (ReplayFast.packedGroup 6 0xa0c3848457009a40f411386c9232e15c2026c569009a3a3a034c5cf0ce1019e44c8229132e019c4cd85f50d061a944c4897d00de01a4220895080d31a944cc86a1039e263437f85f513121ae423391f9126e1a0c4be827f00d226447b38e79132616942bb8fe510d901a635086ff0d72119c2ba8865108a485c034406f932e08a40e7898d042e14fc034d24d1325019e3528fc8807b11b478e823d1115000607b86c90476155c31e88250c3a00f407e800080c3018400d405d8516489202dc6b51ca1016639f890c80af142c0f1853a808b0a4405540418a0200cc07c853a807f2f041608bbf02920622018c61d07960f4c20a400181e603e43d98000805f460c717812e80570a6c7b740298e061c1413040278c260f5c21940258d2e0ca2009c3510025008e32784b280431bfc191401d813a2262007c70507761c3a005c70505e23a3c16788c8800f002c59f83c900162cfc0178007154200a456a800f00fa02040eb8a80801f00a456a80210af615e4011802b157a003c530802510421d140138030801f2d1c0148ad50042008c0158abd003a2a040078109241628f4210803f021a2d3a01fc073090a0882015c0071542054c0a88b3d2546298200ec00b167e003c00e882100561392018c109147900860148ad500422a040038aa1006202040eb403180522b540108a81004600c408385a9157900c60038aa10af615e426d87470f0500860058b3f000e0084550402b8dc2033a014cb4700ee00aa010c021000e2a8442c80290f1500ae0158023005100ae007879b00620662014c00f0169008e0058b3f000e2a84010c4ad012d002e2bc85750016008c5a5805707222a040148023169615d42bc800b0726120c5a780571502001c550857702262af4040811f15aa008401f8765088a00aa01fc3c31685008e01180c28043001c0108aa08047008c540800b0af215d41c9839109120fe45a78a3d007e2cb40918ad50082001c550813d022e2af2020c0770af215d4005839107f228f41c98489169e001c5508117157a415486a82f5053900fe2bc857500160e441fc8a3d00462a041c98489169e00fc0918ad4807f030403b85790aea002c1c883f9147a008c540839309122d3c1c5800f0aee169401f86dd20ee07b40fb81f3160a2c6445b8aee807f001c5508117157a00fc3bb8271052a0c3a01fc13d0f063e9c13640238af215d400583910046030a014cb4700470fe41fb8a3d02522d3a010c13d028a052455e8a6122ae2d4a005c00b15aa00a45a58021007e2a043f080291696003c0118041163207d40fb81ef165a2d5c57786ef05620c3a020c00f00522d2c3f383cf168e011453083d316ae453c020404580522d2c3f287cf0b4e15e42bb8058807f1f840058ad500522d2c3f287810f9e15e42bb8045007e29841e78b47078a2d0c02cc425075d0116005802115a900fe018800f004600fc58c8045049a2cf2022c007154242cc163804184962c1201fc1f7018100c60038aa1001e05140a38a61167a093458c8075004607a412a8b048053002c56a87e10efe001c5508029150201f42439006805712b40ed40298fca1f840058ad500522af40058ad50fce1e4c007810f147a01bc0d040298f02001c550800f0af615e4059813d01020dc4256874516a62d0c015802914c228f421c8fbf03162cf40588b0504960f1c58c8b5700ea07dc011400b8fca00c40058b4b090e0074540400b879e2d1c3f287cf000e2a841e28b4321f22d4c00581a280631f843bf8007154200c47ef8a8080631f9400ec007154215ec2bc811b020e28f455e802901021d12005c007154215ec2bc816b02ea2af453080810061001e00785790aea001c00e8b3f00822a04041887b094e00fc5a1905b1696002c82c8392801701045408083000e00fc5a1905b1696002c00e8b3f0906047c5a7403f8016001c0208a81111605b4530887b094e04ec01f8b53008a2af42bc809f00ce107a020c0070016011455e801d167e15ec2bc807f008204ec0b68a6100561d143a387e50ed6015c5a583cf078a2d1c8748b428083001c0058045157a01fc00e8b3f001e15dc06384a700821fc40ed8b43097e2d2c2438ff300ad0106003800b008a2af403f801d167e15ec2bc87e7008212245a787470052048c51e403f8016007459f80070aee05c4071888b018e1dcc5a18a81094e2d2c0ed90df00ad002e01f800700ba2af40be8b5300b22a0443d800b094e016c5a14059807e017455e817d16a605e4530801d167e01645a58ad5001e015c3f387930821017600e8b3f00b22d2c56a805d1502121c02b8fed21d5017600e8b3f00b22d2c003800f0aee21ec253805d00172b54005807707862d1a005c00710f6131c26784a700b22d2c01f813b15aa003c515857b0aea002c14a82ab04e62bbc1548b2d03e21e640cf405d83762d0c41087cf03b5016601f8ad5000e003c02e816f157a01e45a9818714c201a4015805880f32b5401f813b0b4e003c2bc8577079e2d1c8908423216a1e4202ec03f02762b5400e8b3f0aee129c25e84bf16a62d0c0ed87e30eda20dc02d8abd00ba29840c28b3d00f21ca42a940799686108c061405d80d2197202dc01d167e15dc0ed87e3007e2b540bc817b14c22cf42148262807f2b54003803f169637443b98abd16a6050c44c403f800e222c540801d167e)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc2988db100da459c4ca897500822642036c5310c4e1c8c2d983e3022a114404a403d9c6a0324035899b0062226401e898d0a9225d44c881b91ea62614036914312a101b6064806b133600c444c80a123dd00f64c68995006222644cd8549019201ac9078db11c1a147429b833b0126253c01e895280d7430446f8e3500d602ca024c621009101ae3108e23006222644cd854912ea261423082eb0199012606083c10c4500c64cd8031017200bc13e87012182237c4c681fd0a6211f46b7857d01de36c4035845b12ea26244be89d11dae145430b86bf0a960f544c2845d170a1acc8194031817200bc058899b006214dc0368993009226242a884eb0831012686088df0a6e36c44ca8467009248d2036d0c111be02c429b8db1132a182c19e827d0e020a54365806d13121afc23386471236190c4c8406da182237c05885371b622654305833d0aa202641de8aed010625f2018c985019e01b44cd80b92182237c4ca860b0186430446f81fd08c21acc13e80b1052a00c41eb89910f7e250c4c940cfa182237c036899b017209f405890c1052a07f406789850d6611844c8897d132a0f6c30587bf095e264a067c0d1018738d44ba406d933602e413e80b11b6201b429c80cf0d6203240fe80c30c2249940688985087625e2068c0311309033e0588295017a2642061c0b10c363a5205cc951069e443a04cc0bf125900f60dc8f53013100be01e899b018600ba04cce35129500be29e80b12182026446f8991037200bc4a8827d04460cf406789930d9601b42668995131218c435f872d15da12ec05c8e35123a0ea44be8975100610aa067d0c111be0cf40fe8099044609f430885750dfa02c431a88ed15da1b3c71a891d12ea1d3c1eb83d5131a15f44be402f8b6a37bc01784128187030c066c4cb12a1030e310899b0162430414a827d016613cc0618569019207f405e8943132a26244c9860b08ce38d44ba83d70f7e1acc71189848193430446f40c3816200f414a80bd099903062e185a120a6373a05ece77079610da059c82d131901863128356807b266c030853d0162430405985b50ada00f44c288df1bde16d44c881b9005d00f6366853709d600f41ce40b38166018444c89510a7a02f4050c63121820264710888f1b26237c0508990817b43048f788de816b09f41b0831c80c30a54058889900c214f486084cb016a266c05e80c1132623b444387d1018620b42b6853706dd030e4a791ef11b5030648d85c30c8a373c0608570817b188405e8295218216544cd86fd016a132c29e80b10d9a03044c985770d7a23b444480c304fa2542061c6b321820a54381886708ba3bbc11340c1a0a63bbc26040bd875a15b205ac4cb101a266a059c295016222644ca8061a1821c0c30d920f0a2e36c4706850f0a6204ac096856d0ade1b3427682470b1e10fc0e88d7d03360ee41bc80bd03660182058c099132d02860dc86110d6207f419e827d0faa1f4c3d887bb1d5648141ec82a503ea36f204fc5770c6a239a04bc13b0dba019c04b409d80f6265204cc6dd045214dc6d88097812e265201cc03918da2fc40ae8ce680df1bfc03740978dba01ea041c6390105024e07085490d02389c04940918c82130a020d1ef00821f52045c6cf092d02163598ee2810707f41ed86fd204a178471088870bcd02061b080e10bb101ee327821f132e174c1148df10a6e388c83590c106760d3c77285e91212237c4a889910bfe09f42d887b906b6441c17c40798d3a0a2c048917880eb02a479781e3094901ce366847480df09fc1ae84670bbe161c233883480d346c40994039807205140a5405b8506302202bc11100e901063d88e730aea07f419e8d731eee3aac112865307ea3632018c575071a0f5c30781fd08c21c0407381b901f620f47a9872b0e9d003e19c81150661002e369870522da3a3c27582f100161594007820905c100ae0158229006200ac82085aa806300ac1b48283061a3d2a015c041005601a2017c99112ea3d4c4c6402b805602a41418f090062173c8f680ed0056043c0188057005e03e408990410082074c2ae8daf049a0dec45e8db30ada30846558cff177a08cc066820a80af13b4037403180e600ae141902d05063c2414182b9208201040158daf0bf202142e685aa80570a0c15a904100821c24197824d0b2600ac0188057047201bc03c850920860abc080805b114a0f343478f2e80f33c74114405b8e120a0c11c826f0451015e0158283056a164c82080990b5500c60158283056a164c384822f00620264186403185060ad4820837c80570a0c02d82b9008203d40158139045a00c4029402b85060ad43848057061a13c4247802a80af0a0c15a904100821c2437686ef044e15741bd805680b70cbc14182b9056a4104020807901f203b42c9821d049a0a5444c8159007e16ac32090710b9a16f42e7861d1d6a092402d8481014239a489340798dee064a020d04123da010203bc42f05ad01d6089803280e702a411440418b560f3c020806f8b9e3dd2020c4591c1a0f3c141870900de45b4039820d04ee0d0c6d783370792232c01980410a1a01d2039c06f22da116470683cf050601cc03b81a31e1200cc03c82b101f214ec0f183c9094101e61e7916d00660a0c7848113057101de2e783671db901d6054853a80e70f3c2e786f880df) (ReplayFast.packedGroup 6 0xcec29580fc83e7184c91f406d84f601b2012c025132907c69068994812302444ca40e781ce2652011c023132900ae015899483df13544ca405f80be2652007c00f132907b69228994809b01344ca41eb9fd62652005c00b1329019e033899483d310144ca41df8dae2652000c001132901de03b89948053193c01441dd868626520edc25313290766227899481db03b44ca41d7896a26520eac4471329074e9048994823304644ca41d183aa26520e3c5bd132906fe21889948377099c4ca41b98aba26520dbc2c3132906ce25c8994835348444ca41a7838e26520d0c5331329067e2c78994833b0e5c4ca41998f0a26520cbc3751329033632780cc832b0ffc4ca41939e6a26520c8c6a31329063e7b98994831b479c4ca41898ffa26520c3c2d71329060623d899482ff0fcc4ca417da3c226520bdc2c5132905e615b899482eb45b44ca4171855e26520b7ce89132905b6756899482cb39dc4ca41619d1e26520afc5ed132905766f3899482b717244ca41578b8a26520a9c663132905463208994829718f44ca41498c3e26520a3c61d1329051630c89948287173c4ca414184ea265209fc457132904f622a8994826719bc4ca412f8cd22652092c67113290236144808c824309e442e83350b0904760708120823318fc08e40fb82c203ea051c351023100968a38024807b0d3401e407980f2028a090c677063e175c8dd411f862602e2081c5430a9903b634a8386818b060c09040718a1201c2060c5350c563bf419983a70c4a0bc205ec0f9023d022617984dd11a901fe07083e5067e09f42eb85d50642389c8ca406d86be134a027cd770386013c80f401d8322007201bc1fb19dd00b63248d60804b03b4044836b221e47dc8c48691006e009409286410e6a031401740258c820dac07691890d221cd4036803723ee0094017810300990096320836b01da4624348873500da00b401b915d0e1247dc34e910f08824884012820f017a034c03f40bd8182028203fcd0d012601fc0dc80bc818b040c062818c82070c1c385406da3ee03b48c4836b24421a4410680890e123984036402da3ee03b48c4836b24420834044870902061c94016806d85da37343328e9f005d00b60978103006e443c8ae91f7088203b48c4836b2442009413c8311131a067409d8991126e2424354833b24ca00b44b988d9053e148c2c2885d12f6169417983f10a5100b64ba86390d8216bc35485750df6148c11b924110fe21f440987bb005a237c35481b910ba0a9417b806c825f03b41b592210a7a04bc081803704d504be10680890e120bb46e68de50cce1932081c4f7133500de887915d23ee1104076918906d64884012808905b6139c05c40258d220dac320820d0e66135c30c81e502060b5c012803704c904b620581828257117c90e4057820e015a048c455012104a607c832a822707f4089412391e2100439c411f8a5606a2047cf8d06ca44fc08880f5011e077c3a540918e0a45b4747861d074e024208dc09d1ad10466054847108e606dc26c4117868e123208ad1b500c9021622f86bf0a9e0212089c35f0d0a3722087c34109bd043614980b880570d24015409d8d220274076919e813b1b543648937013a0db4087810d113202bc6f681130daa1b243698691205a467c07c811923ea15ac3c382f901a6323a087c6d50d92043a089c6d50da61a446f5919e821f47d4184410d8da62622084cdd908390406077803081fb3bcc06a40fb82be14b2073c5cf060e1be2072c02f0bea0272071c48713090376248844a80470dec1bc40218042008a06dc02104610366010815681af008423c40038042000a06ac0210b59034e010821681a3008442a40cf804209a2066c02124c103260108db28187008475440c180423a8a05ec021133d02e601089988167008450440b180422522053c021143102860108a20813700844b74099804227e204ac02106b1024e010890a8107008429d407f804223f2007c641041a116420b800f0042187483885aa801f190430e84fb06da003a035c1812565017e22083e080930d4c004402f8b5600860648021130a41ac01740219c6a0084024898c8043008402f8989090208a401790c10e0615fc182922f06aa2184310817e804300bc2408975089a017c1aa8e0d1312265401084f91c7636544be89910a8e01aa010c937090208a41aa8e0d132a185c22684610092266c31886c100fe254411a81fd0caa020c01086af2461020e2ba8577132212744c9407f8d9a3af47a680ed06b60e246c4406d80fe039404d406b907620c43ff838d031e3d4a02fc02f00be41ac114405f8092263401780a712ea119c1aa8e0d132a00544c2805f13361afc4ae85a30a8220bc1ad881b0696176c11a405f805e0d547068995002a261405389750092263427c86c90a861e24918402f805e2422024c531005e48cc48440418ade27546a8403d9de6487c07c850710f100c62958357051a0a2c01a402f805e14dc018402f816200bc71a86c921820a5427c88df12ea261430b80310a62263401e8991017a01246ca899513260d3c2bb862f12a207f463e403d806214c44c680b1005e38d44ba90c111be1fb40dc805f07d60d3c07089508063430446f80b1005e1b246d8871f1dca0e7c4ca834f0e6226441ad829912a100be01780311132266c03580c9007a)) (q (ReplayFast.packedGroup 6 0x7c016853507b6033c081807b13123db42464011803e0044462402d805202e4303802d00762262016c0cf017201ec36480290c0e26140168846802b033c01080b9002a01ec36480290c0e25f44c28897108e2264016c53d23d500a60148257017100a605c80cf0b3e01ec364833b0e0a007c028862b009605dc32585450346021a010c1f7017222640708021002a13cc06d873f06222614114899b0c9200a446f800304a2213c29e835b234d00a605c873f13361924382801f07be096a010c8990172167c484827d00fe007c4c28535019e01ec0148e3b0c921b2416f89a1076626240b985f7006e0d6c2068991126e247422980c111bd007e05c8975019e022400a801f00ea167c04580211212226407085230d5a18140f9853d10ee20ac6c584b106b60d7401689368117033c0448015017201d42cf801f12ea022c44c890912fa1ab483e881c811703844be85470c0a242200fc01f1319022600f898d0112226427180ce811326144ba83d7019e046c05c860700ea0384680807f09362644045890880eb033c08d8950803f033c00f807b0d9248aa00fc07501a225d405c8985019e01ec1d9811b06b6254400f842d0cea022443f401f92ea01d406884212246033c08d895100f61b2405c898508920f5431986fb012235f44c881c1087a007c6a983151326333c2848efe8123033c08d80d5011746b4001408992ea01d406880cf0236254403d83b306b602e44c283d50c661ffc6c6860911be0e2c0e08f191d0a3db406a89891e8e24da03ac0cd133601c623780150e0e01ec1d9858305360c1a034c0d7068e0362032c075079a4742030c377030d01661a88060809f05041a6870902f23fa489f8207009e01640cc81de80c3080c0a481411e06004c36684ed032a07940c481df06f2062c0c28eba80bb051c203822a80b7266c1b1893680a7046c06740458186028201dc897130900e60ba85670ac20242013c027006e1a0c71d8091134214f43649201016206344a2889901c21aa401c8237127d00e61a081db119d009e3418e3b0122268429e86c9240226a404c889907660d6c013834103b6237201bc4670d06226407089a10a7a0ecc1ad827f1d9e1f0440c8f7f011211da01ac54301c2119c35c827f00de02bc1ae8ecf0f82206416540178692016a000c0010452005c36481dc8037024c01d40178002052c6f084f102c2005c0f4801b048a063a00dc001029637840a184f0802f0684000814b1bc213c40a1814b000237842788175031a07ac0d1889907960f3c0b0836d1eda071c3b9824d002e0f1436487050de60c1c15380710006048a00bcd75038202b2000c001002e1cbc0a5801b0a563a4c77a85ef079a07c200dc001002e1cbc23783d3079e06e4361401781d6073c0d180170002073c44c86d30daa031c36480fd06120be40b340178002073c44c86d30daa1c14063924f0d92005c0d1801b0616455401c401b9132443407d819a802f14ac23782051c3100060a5801b002e05742ab855f0ab6226401a852b006e03e40798511008a051c000817b0d6e03f404a8053061e0dcc02e816320c643641cd84a480a72264063830905f213fa01cc2f9007101160ae8017006a00dc382851102f2005c01a852b1d6e006c00b8035006e03e404a40378a5611bc0a58527221a17bc1f780370352128a01bc13109ea014a01ac15d0abe068a00cc89902723efc20740178212006c927852b039e226401a80f7022203f400c917d0aae3e7c02280350a5600648be85110aae3e7c831801b0212493c08880fd039e03e444c846f1d423b1c382803700c213fc187808b002d018617980fe8033052c6f08109006a04440e7918301ee2264927801b01fa0064022c06502c5006600d80fd021200d408881cf230601a407b80f911320294927814b0e0a04b40308019008a0f1c18783d303c213fc4c4899312fa265c1d586e51a71011609283cf132e0c3c0e2401980320c3c27f82f90c4a011417781ad132e06fc0e240618032018411d81b1035e06fc74f412d806a073c9278ec680d314440ae4035839e2264052852b249e042400d814b0e0a443476b80350bde155c8c180fd00d203ec091812704760c940d581d9012901a644c832b00d2066c04a812d0fdd03ee2f7812d01f504260e781a2803711bc1f6910d0152006c23784a30a12057200dc46f07da443407b846f0e0a089c14382850732006a083c3c103a5041636a815c811b0074046833881f710bc0d94093829e03ec5e9814d18e101ae44c88bd0ada00ee01d831880b3052403b81c6809f046c017403b8f1a1672008c03b002201ec29a8051009e1bc439880ce809f0f341e88416807701ec36480ce802301ec008805901250046008853505be17dc364870500760144315864b009e04dc0e4830102d205ac8d3404f80a2192c02785350c5602940838e2d048236ec3f98580802314d416f85f70d921c1401d804f00a218ac09c8135010e38b4120904f1b763f74008823b0566041410d806b23d5013e29a80510c56013c6bb83a5014a070c08441f78042033a064c13f00f626840674043810603240214163981e22b481f8c6e82a7054c21a414f81f6053c0b18bca839b0d6c1d9407d80fa12b48694187876601ea01ec149007a061a0b8c0f90e0e14bc0e68d6502e105ee140817a83eb051c1c1805e81fb) (ReplayFast.packedGroup 6 0x12340eb80c71312025481d400f8002003448484f3133602e4002813b01de00940c0895112ea003c49b823500222614295909f102207b400d40118d82184c3568525016e01b4455846508c608040ff878e801f00344848005004a254413e80ef030225d406a813b00ce02e4080816f130a371c4c9842d23ae2622006c001000a3d44006813b00ce003c0f78234801f0014006813b00ce1324000800d01de001409d806700e63d444a88707126e09fc00789850a5611bc84f9021002a006c11f8192801f00044cd800d01de001409d806700e6262435f818112ea3d444a880b90d5604ac0f68002801b00047a88951133602e4002889906c203ac11489850d5600340748345126e016413c88df008e3cb428e8e211af2223c72e897c801b03ac114800503de000407589851312117c4cd86bf1132164405c86ab04523d444a883610e0e1bec002893706f202bc13f8f3d13261b2c0ce850510322a94432400b800200ba004c997001600340d18008801b003444c898d12a2262405d8081126e07bc484400b932e002c4c2800d017222640078013003e0434008401391320354008c48b1319003e44c800f131a122c23085210a920cec0018951034e0d840708833132213f449b883d0021003e3668349003a3d32006c0011335002e0008997122a002c007800d1335003e49b800100c9003600088990016003406a8909001e01a4059809b008a1a04710888f036e23b4053400f80161b34007851d1dd20e2c0b68899001a26344a8899106c2038413e893100a9003e44c800b001a26342a4895106c20472006c347126d002e23686cd131a002c384801f055a0bc446f800f12ea003405c400f8a6a045a006c523121205b40908990801725440008899131a038415e805b001603547928e21111e000415e805b1336152447680191325002e00080e108da146c79089750a3a266c2a4858c8003001401080010016265a000c001001e24da000c0050002263404b8899001a00d44a880b90d42003404b889908ce1bfc00986dd057a0be435c8005013a242413d80170d121f1473e835b1efd005e00986dd057a0c2417c80971132003405784a7018e2a7a009c0b9000a00044c686a1004202a404b8899001a1ae436e800f126e01bc00b8950801f025c00684a7000a00041b991090209003605c86dd1312003c44c86a1001a001438289091c76009c46f8023028205e400983cf0365009e00286d3004211b415689510e0a0edc49b835d04be09e400080470046034a007c0050276019a006c9890172003c13e833f0da61a9c14a86dd00421204002800101ca48ec73e8899131a0f6c2a3835b023a03843888ed30faa1f4c3eb87bb0f861d347b683dd0a060be449b867f08d60a8415182c908d2079c0d280cb1fbe00343ba83e71fc5003e36980051cfa0db44a8400b8016003a009c005029200840008705028205e4009837f01463cba011c02108da13a428d4021800a08a400786c909da077200ec02b11963af200dc003126e26244a888df12fa044c4cd400f801e058200cc005032d003e1bb800502ea0dcc000856b06da2544013898c8013003c0028019003a05d4010801b00be007401180c70011008e0028019003a003c0ba80210036051c384818300ee0544099402192ea020c019833b069200a200ec019130a007c002856b0ada063401c802b023d006e0a38382801300140ba80191132003c004815900ae00fc00d80e301b9006e002817511320024007801b064e00cc00c808300ae103c00f840900463e040864019800a0084026800f02ea072c00e8019000a090c01b401982ea2264384868f03c600cc19d8327005a00640048495024e00ec0a986f08077010c20b8974805b3e8c37a401d800a008400e804d02ea090c063802c803b0014010800f009a05d400e83c103c6125404781cb113221ac02d81551a9e3284020807d1a950086007811b0ada00ec010801d803a13140f1805709490076121801d0941008601d800f0042046c2b680050092090c025801d9116015c00e404b893e013c04680f50095013e30081068097012c0468f4301e21a446f283a303a5012e108828f1e85012601d811b000a1a74782817d1e9e0cc44ba833b0051010e2528127037900ee1b28005001e00de01580e68043046c2b680c8801f00840078005027e00140078119023615b2007c4ef00422264002800f02c215cc0d1802d1c5e0454085400f8042003c1b280c6801f001401081a30056013400f8709006e03c419380ab001e020c75b400f8042001402681a30e1200dc078832f065a00140a3870902a203b411f812f0792017400740379132010c004814704b20954062402d803a3b1c03540199132006419380488053266c05c89891212234c4c64021800a009200fc005004a0014027400d83fe080400640158d221a741f68518800b014c00280ce80231d8c2d285891ec90016008898d000a01c44c24005803e14bc89e800512a202e437d86ab00f60ecc4c4835b08be008448480150fa60e844c8838f06e624da010c35b1e1a22647b488d5126e0bcc13f86c705a63dfc0018da4802b242481282d311bd004603a802112fa005401480cf062218cc1ed8011042a02540038d8d0faa01ec48481cd20490046008889900c2033a008c015005a0044067803706ba3db449b40378172))) (q (q (ReplayFast.packedGroup 4 0xf6c08783e70d0e0c5c41882bb0a05000e000800b046a00144cd895106c2019c367819f1322003c00688df03fa000c0dd84c91211003e000800b12a2003446f81fd017218540018235000a266c1b0806702de264c3678007131a25d4069809f10fe230c0cf8990801b00140f6400b80020d6c003898d133602e4002801f004a3e5408688990712242428f805b01be07d43028974800f00044cd800f1132001c1b0851f01f22542003c001001e00340028151001608a44c28011000e00f40b8811f028a05940ad81f0802300044cd80050d821af449b816f1325001e000800d1212254406a800b130a003c44c80b90d5a1c1c4cd8005002224dc1bc81d711be02540fe8f2d1a52001c710851d01a20afc44783e308ba117c72e8513131215544be4011800200344cd8951121202e400589850452003c44c8707000a1b3c0b7819f132626442bb8635010a2624008858b12fa0fa48e9817909cd0046000800d1212254413e80d50016084c05c86ad13360014443822310d2237c0bf80d0801700040078899001a24244cd80050a5603f4008855912a2002c0b783570062264c03c80df0c6a1af429e87d901690046000852b001e1c1c4cd80b9002202f40948ef3064a1cf417889968023000449b800d01fa14ac00788990e0e00140da8379132e) (ReplayFast.packedGroup 3 0x2e40068975000e00140088003131a266c23385411c6220bc3a6881b111a23b40ce8992801b000400380050dba002400580630006266c0a883df027a06440e885a50886264a005c001000a001c36e8009004a25440088003131a02e437d899b057625f431c83db0b8e221c6ef800b1312119c864904d0e2a1c4438685e30bc1002e0008007131a25f41ed80b90576000c008899b0b8e221c6ef8d6d130a22243e1800502be1b7400485bf05e213ac366846d0b4a055c13c899311ee166405f8936800700040058951001a237c0fe80b90c2a08d4002899b06c2019c0b789930d9e0044003898d033e2644354800312fa)) (q (ReplayFast.packedGroup 1 0xbc0008007131a266c05c80050dba00240128951001600344ba80d307ae000c4c483b50d9a158c49b819f13221aa418d88df03aa1c4c4c240038002) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26678 : (runProg 6 (evenMask 217) (s26678,get4 s26678 0) p26678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h87 h96 h100 h112 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4441 u32 32) u48 48) u96 96) u112 112)
  have u3 := (R (R (R (R Z4443 u32 32) u48 48) u96 96) u112 112)
  have good : Claims4 f s26678 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),Z5808,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,Z6944,Z1948,Z1948⟩,(R u117 Z2751 117)⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z6129,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z7232,Z2136,Z2136⟩,(R u57 Z2922 57)⟩,⟨⟨Z640,Z5329,Z640,Z640⟩,⟨(R Z1419 u32 32),Z6394,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2320,Z7486,Z2320,Z2320⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z746,(R (R Z5605 u32 32) u96 96),Z746,Z746⟩,⟨(R u65 Z1694 65),Z6654,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3422⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3725,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,(R (R Z5852 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1977,Z7031,Z1977,Z1977⟩,(R u117 Z2784 117)⟩,⟨⟨(R (R Z466 u2 2) u14 14),Z5003,(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,⟨Z1310,Z6193,Z1310,Z1310⟩,⟨(R Z2186 u122 122),Z7262,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z692 78),Z5376,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1472,Z6466,Z1472,Z1472⟩,⟨Z2354,Z7685,Z2354,Z2354⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5645 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u100 Z1750 100),Z6752,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2663,Z3491⟩⟩,⟨⟨⟨Z244,Z3780,Z244,Z244⟩,⟨Z1127,Z5994,Z1127,Z1127⟩,⟨Z2026,Z7111,Z2026,Z2026⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5044,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1347,Z6262,Z1347,Z1347⟩,⟨Z2225,Z7347,Z2225,Z2225⟩,(R u57 Z3012 57)⟩,⟨⟨Z708,Z5476,Z708,Z708⟩,⟨Z1509,Z6538,Z1509,Z1509⟩,⟨Z2413,Z7759,Z2413,Z2413⟩,(R u64 Z3269 64)⟩,⟨⟨Z895,Z5717,Z895,Z895⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6886,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,Z2693,Z3574⟩⟩,⟨⟨⟨(R u87 Z323 87),Z3830,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1179 87),Z6061,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 Z2089 57),Z7180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2895⟩,⟨⟨Z615,(R (R Z5121 u32 32) u96 96),Z615,Z615⟩,⟨Z1379,Z6330,Z1379,Z1379⟩,⟨(R (R Z2264 u36 36) u48 48),Z7431,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R u64 Z3069 64)⟩,⟨⟨Z724,(R (R Z5535 u48 48) u112 112),Z724,Z724⟩,⟨Z1569,Z6581,Z1569,Z1569⟩,Z2444,Z3375⟩,⟨⟨(R u87 Z956 87),(R (R Z5754 u48 48) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1903 117),Z6917,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2732 53),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R (R Z5821 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,Z6982,Z1955,Z1955⟩,(R u53 Z2756 53)⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z6146,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2154,Z7238,Z2154,Z2154⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z680 78),(R (R (R (R Z5345 u32 32) u48 48) u96 96) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6414,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2325,Z7537,Z2325,Z2325⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z750,(R (R (R (R Z5618 u32 32) u48 48) u96 96) u112 112),Z750,Z750⟩,⟨Z1706,Z6666,Z1706,Z1706⟩,Z2582,Z3428⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,Z5866,Z1104,Z1104⟩,⟨Z1995,Z7048,Z1995,Z1995⟩,(R u117 Z2788 117)⟩,⟨⟨(R u78 Z485 78),(R (R Z5014 u48 48) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1317,Z6206,Z1317,Z1317⟩,⟨Z2194,Z7284,Z2194,Z2194⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z696 78),Z5403,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1478,Z6482,Z1478,Z1478⟩,⟨Z2380,Z7700,Z2380,Z2380⟩,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z843 65),(R (R Z5673 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6822,Z1765,Z1765⟩,Z2668,Z3500⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3789,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u87 Z1160 87),Z6010,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2033,Z7124,Z2033,Z2033⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z545 u67 67),Z5077,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1363,Z6278,Z1363,Z1363⟩,⟨Z2232,Z7358,Z2232,Z2232⟩,(R u121 Z3026 121)⟩,⟨⟨Z712,(R (R Z5492 u48 48) u112 112),Z712,Z712⟩,⟨(R u78 Z1532 78),Z6546,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2417,Z7764,Z2417,Z2417⟩,Z3323⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5725 u48 48) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6901,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,Z2703,Z3583⟩⟩,⟨⟨⟨(R u4 Z339 4),Z3839,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1195,Z6074,Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z7186,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u78 Z626 78),(R (R Z5131 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1387,Z6350,Z1387,Z1387⟩,⟨(R u100 Z2270 100),Z7440,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3086⟩,⟨⟨Z734,Z5556,Z734,Z734⟩,⟨Z1592,Z6594,Z1592,Z1592⟩,(R Z2448 u112 112),Z3382⟩,⟨⟨(R u4 Z976 4),(R (R Z5768 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1911 117),Z6926,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2737 117),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R Z5838 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z6995,Z1965,Z1965⟩,(R u53 Z2760 53)⟩,⟨⟨(R u65 Z430 65),(R (R Z4908 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z6162,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,Z7246,Z2166,Z2166⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z684 78),Z5365,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1447,Z6430,Z1447,Z1447⟩,⟨Z2336,Z7576,Z2336,Z2336⟩,(R u64 Z3172 64)⟩,⟨⟨Z754,(R (R (R (R Z5632 u32 32) u48 48) u96 96) u112 112),Z754,Z754⟩,⟨(R (R Z1735 u2 2) u36 36),Z6682,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,(R Z2608 u122 122),Z3469⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3738,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1116,Z5962,Z1116,Z1116⟩,⟨Z2010,Z7070,Z2010,Z2010⟩,(R u53 Z2808 53)⟩,⟨⟨(R Z514 u3 3),Z5028,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1328,Z6222,Z1328,Z1328⟩,⟨Z2210,Z7298,Z2210,Z2210⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z700 78),Z5428,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1495,Z6502,Z1495,Z1495⟩,⟨(R u78 Z2384 78),Z7728,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3257⟩,⟨⟨(R u65 Z854 65),(R (R Z5689 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1789 u3 3) u36 36),Z6827,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,Z2677,Z3531⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3799,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1165 87),Z6030,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R (R Z2056 u36 36) u48 48),Z7143,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,Z2865⟩,⟨⟨(R u4 Z555 4),(R (R Z5102 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1370,Z6298,Z1370,Z1370⟩,⟨Z2236,Z7377,Z2236,Z2236⟩,(R u121 Z3036 121)⟩,⟨⟨Z716,(R (R (R (R Z5514 u32 32) u48 48) u96 96) u112 112),Z716,Z716⟩,⟨(R u78 Z1543 78),Z6554,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2421,Z7791,Z2421,Z2421⟩,Z3351⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z5734 u48 48) u112 112),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6907,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,(R Z2714 u84 84),Z3591⟩⟩,⟨⟨⟨(R u4 Z346 4),Z3861,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1207 u23 23) u32 32),Z6094,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u121 Z2117 121),Z7193,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u78 Z631 78),Z5146,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,Z6362,Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u112 112),Z7449,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z738,Z5572,Z738,Z738⟩,⟨(R u87 Z1596 87),Z6614,(R u87 Z1596 87),(R u87 Z1596 87)⟩,(R Z2452 u112 112),Z3388⟩,⟨⟨(R u4 Z984 4),Z5777,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1919,Z6935,Z1919,Z1919⟩,(R u117 Z2741 117),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5845 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1973,Z7013,Z1973,Z1973⟩,(R u117 Z2780 117)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R (R (R Z4984 u32 32) u48 48) u96 96) u112 112),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1299,Z6178,Z1299,Z1299⟩,⟨Z2177,Z7253,Z2177,Z2177⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z688 78),Z5370,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1464,Z6453,Z1464,Z1464⟩,⟨Z2346,Z7663,Z2346,Z2346⟩,Z3204⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R (R Z5636 u32 32) u48 48) u96 96) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u100 Z1740 100),Z6702,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2634,Z3473⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3756,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,Z5978,Z1122,Z1122⟩,⟨Z2021,Z7080,Z2021,Z2021⟩,(R u53 Z2820 53)⟩,⟨⟨Z531,(R (R Z5037 u48 48) u112 112),Z531,Z531⟩,⟨(R Z1339 u122 122),Z6242,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2220,Z7304,Z2220,Z2220⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z704 78),(R (R Z5438 u32 32) u96 96),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1499,Z6526,Z1499,Z1499⟩,⟨(R u78 Z2394 78),Z7749,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R Z3261 u128 128)⟩,⟨⟨Z882,Z5695,Z882,Z882⟩,⟨Z1802,Z6871,Z1802,Z1802⟩,(R Z2689 u36 36),Z3563⟩⟩,⟨⟨⟨(R Z303 u3 3),Z3806,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R u87 Z1175 87),Z6046,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u100 Z2068 100),Z7173,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u4 Z563 4),(R (R Z5116 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,Z6314,Z1375,Z1375⟩,⟨Z2240,Z7395,Z2240,Z2240⟩,(R u121 Z3040 121)⟩,⟨⟨Z720,(R (R Z5519 u32 32) u96 96),Z720,Z720⟩,⟨(R Z1548 u96 96),Z6562,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2440,Z7812,Z2440,Z2440⟩,Z3357⟩,⟨⟨(R Z941 u3 3),Z5741,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u53 Z1881 53),Z6912,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2726 53),Z3596⟩⟩,⟨⟨⟨(R u4 Z353 4),Z3874,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z7198,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z635 78),(R (R Z5172 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1398,Z6378,Z1398,Z1398⟩,⟨Z2310,Z7475,Z2310,Z2310⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z742,(R (R Z5593 u32 32) u96 96),Z742,Z742⟩,⟨(R Z1602 u96 96),Z6634,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3415⟩,⟨⟨(R u4 Z990 4),(R (R Z5800 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z6940,Z1937,Z1937⟩,(R u117 Z2745 117),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3680,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5811,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1949,Z6976,Z1949,Z1949⟩,(R u117 Z2752 117)⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z6130,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2147,Z7233,Z2147,Z2147⟩,(R u57 Z2926 57)⟩,⟨⟨Z641,Z5330,Z641,Z641⟩,⟨(R Z1420 u32 32),Z6402,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2321,Z7510,Z2321,Z2321⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z747,(R (R Z5606 u32 32) u96 96),Z747,Z747⟩,⟨(R u65 Z1698 65),Z6658,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3424⟩⟩,⟨⟨⟨(R (R u4 (R (R Z158 u2 2) u3 3) 4) u36 36),Z3726,(R (R u4 (R (R Z158 u2 2) u3 3) 4) u36 36),(R (R u4 (R (R Z158 u2 2) u3 3) 4) u36 36)⟩,⟨Z1098,Z5854,Z1098,Z1098⟩,⟨Z1982,Z7034,Z1982,Z1982⟩,(R u117 Z2785 117)⟩,⟨⟨(R u78 Z472 78),Z5004,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1311,Z6194,Z1311,Z1311⟩,⟨(R Z2187 u122 122),Z7269,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z693 78),Z5380,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1473,Z6470,Z1473,Z1473⟩,⟨Z2356,Z7688,Z2356,Z2356⟩,(R Z3209 u122 122)⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R Z5648 u32 32) u96 96),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1752 100),Z6781,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2665,Z3493⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3782,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1128,Z5998,Z1128,Z1128⟩,⟨Z2027,Z7112,Z2027,Z2027⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5045,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1349,Z6266,Z1349,Z1349⟩,⟨Z2226,Z7351,Z2226,Z2226⟩,(R u57 Z3013 57)⟩,⟨⟨Z709,Z5483,Z709,Z709⟩,⟨Z1518,Z6541,Z1518,Z1518⟩,⟨Z2414,Z7760,Z2414,Z2414⟩,(R u64 Z3275 64)⟩,⟨⟨Z897,(R (R Z5718 u48 48) u112 112),Z897,Z897⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6889,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,Z2694,Z3575⟩⟩,⟨⟨⟨(R u87 Z327 87),Z3833,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u87 Z1180 87),Z6062,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2091 57),Z7182,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2897⟩,⟨⟨Z619,(R (R Z5122 u32 32) u96 96),Z619,Z619⟩,⟨Z1381,Z6334,Z1381,Z1381⟩,⟨(R Z2266 u36 36),Z7432,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u64 Z3070 64)⟩,⟨⟨Z725,Z5536,Z725,Z725⟩,⟨Z1572,Z6582,Z1572,Z1572⟩,Z2445,Z3376⟩,⟨⟨(R u87 Z961 87),Z5755,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1905 117),Z6922,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2734 53),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5822 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1957,Z6983,Z1957,Z1957⟩,(R u53 Z2757 53)⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z6150,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z7239,Z2157,Z2157⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z681 78),(R (R Z5350 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6418,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2328,Z7555,Z2328,Z2328⟩,Z3158⟩,⟨⟨Z751,(R (R Z5623 u32 32) u96 96),Z751,Z751⟩,⟨Z1712,Z6668,Z1712,Z1712⟩,Z2585,Z3430⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3733,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1113,Z5914,Z1113,Z1113⟩,⟨Z1998,Z7050,Z1998,Z1998⟩,(R u117 Z2789 117)⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z5021,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1322,Z6210,Z1322,Z1322⟩,⟨Z2196,Z7287,Z2196,Z2196⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z697 78),(R (R Z5418 u32 32) u96 96),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1479,Z6486,Z1479,Z1479⟩,⟨(R u78 Z2381 78),Z7703,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3228⟩,⟨⟨(R u65 Z845 65),(R (R Z5680 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6823,Z1782,Z1782⟩,Z2670,Z3505⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3793,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1161 87),Z6014,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z2052 u36 36) u48 48),Z7126,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u4 Z548 4),Z5078,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z6282,Z1364,Z1364⟩,⟨Z2233,Z7367,Z2233,Z2233⟩,(R u121 Z3027 121)⟩,⟨⟨Z713,(R (R Z5509 u32 32) u96 96),Z713,Z713⟩,⟨Z1533,Z6549,Z1533,Z1533⟩,⟨Z2418,Z7779,Z2418,Z2418⟩,Z3331⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5730,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6902,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u100 Z2704 100),Z3585⟩⟩,⟨⟨⟨(R u4 Z340 4),Z3840,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1198,Z6078,Z1198,Z1198⟩,⟨(R u57 Z2102 57),Z7190,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u78 Z627 78),(R (R Z5141 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1389,Z6354,Z1389,Z1389⟩,⟨Z2271,Z7442,Z2271,Z2271⟩,Z3087⟩,⟨⟨Z735,(R (R Z5567 u48 48) u112 112),Z735,Z735⟩,⟨(R u87 Z1593 87),Z6602,(R u87 Z1593 87),(R u87 Z1593 87)⟩,(R Z2449 u112 112),Z3384⟩,⟨⟨(R u4 Z978 4),(R (R Z5769 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),Z6928,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2738 117),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R (R Z5839 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z6996,Z1968,Z1968⟩,(R u53 Z2761 53)⟩,⟨⟨(R u65 Z431 65),(R (R Z4939 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z6164,Z1282,Z1282⟩,⟨Z2167,Z7248,Z2167,Z2167⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z685 78),(R (R Z5366 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1450,Z6434,Z1450,Z1450⟩,⟨Z2342,Z7586,Z2342,Z2342⟩,(R u64 Z3173 64)⟩,⟨⟨Z757,(R (R (R (R Z5633 u32 32) u48 48) u96 96) u112 112),Z757,Z757⟩,⟨(R (R Z1736 u2 2) u36 36),Z6689,(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,(R Z2610 u122 122),Z3470⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3739,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1117,Z5966,Z1117,Z1117⟩,⟨Z2012,Z7077,Z2012,Z2012⟩,(R u53 Z2809 53)⟩,⟨⟨(R Z515 u3 3),(R (R Z5029 u48 48) u112 112),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1336 u122 122),Z6226,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2212,Z7299,Z2212,Z2212⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z701 78),(R (R Z5432 u32 32) u96 96),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1496,Z6510,Z1496,Z1496⟩,⟨Z2391,Z7737,Z2391,Z2391⟩,(R Z3258 u128 128)⟩,⟨⟨Z859,(R (R Z5691 u48 48) u112 112),Z859,Z859⟩,⟨(R (R Z1790 u3 3) u36 36),Z6837,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2679,Z3546⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3800,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨(R u87 Z1169 87),Z6034,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u100 Z2057 100),Z7161,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2866⟩,⟨⟨(R u4 Z557 4),Z5104,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,Z6302,Z1372,Z1372⟩,⟨Z2237,Z7384,Z2237,Z2237⟩,(R u121 Z3037 121)⟩,⟨⟨Z717,(R (R Z5515 u32 32) u96 96),Z717,Z717⟩,⟨Z1544,Z6557,Z1544,Z1544⟩,⟨(R Z2426 u48 48),Z7804,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3352⟩,⟨⟨Z917,(R (R Z5736 u48 48) u112 112),Z917,Z917⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6908,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,(R u53 Z2722 53),Z3593⟩⟩,⟨⟨⟨(R u4 Z347 4),Z3866,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),Z6102,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2119 121),Z7194,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u78 Z632 78),Z5148,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1394,Z6366,Z1394,Z1394⟩,⟨Z2295,Z7450,Z2295,Z2295⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z739,(R (R Z5587 u32 32) u96 96),Z739,Z739⟩,⟨(R u87 Z1597 87),Z6618,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2453,Z3390⟩,⟨⟨(R u4 Z986 4),(R (R Z5789 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z6936,Z1924,Z1924⟩,(R u117 Z2742 117),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3719,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1087,(R (R Z5847 u48 48) u112 112),Z1087,Z1087⟩,⟨Z1974,Z7023,Z1974,Z1974⟩,(R u117 Z2781 117)⟩,⟨⟨(R (R Z462 u2 2) u14 14),(R (R Z4985 u32 32) u96 96),(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,⟨Z1300,Z6182,Z1300,Z1300⟩,⟨Z2180,Z7254,Z2180,Z2180⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z689 78),Z5371,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1469,Z6454,Z1469,Z1469⟩,⟨Z2347,Z7674,Z2347,Z2347⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R (R Z5637 u32 32) u48 48) u96 96) u112 112),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1743,Z6736,Z1743,Z1743⟩,Z2635,Z3475⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3763,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1124,Z5982,Z1124,Z1124⟩,⟨Z2023,Z7093,Z2023,Z2023⟩,(R u117 Z2833 117)⟩,⟨⟨Z532,(R (R Z5040 u48 48) u112 112),Z532,Z532⟩,⟨(R Z1340 u122 122),Z6246,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2221,Z7314,Z2221,Z2221⟩,(R u57 Z3003 57)⟩,⟨⟨Z705,(R (R Z5440 u32 32) u96 96),Z705,Z705⟩,⟨Z1500,Z6528,Z1500,Z1500⟩,⟨(R Z2395 u112 112),Z7750,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3263⟩,⟨⟨(R Z885 u2 2),Z5698,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1803,Z6872,Z1803,Z1803⟩,(R Z2690 u36 36),Z3566⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u23 23),Z3808,(R (R Z304 u3 3) u23 23),(R (R Z304 u3 3) u23 23)⟩,⟨(R u87 Z1176 87),Z6050,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2080 u72 72) u112 112),Z7176,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,Z2878⟩,⟨⟨(R u4 Z564 4),(R (R Z5117 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1376,Z6318,Z1376,Z1376⟩,⟨Z2241,Z7427,Z2241,Z2241⟩,(R u121 Z3041 121)⟩,⟨⟨Z721,(R (R Z5525 u48 48) u112 112),Z721,Z721⟩,⟨Z1553,Z6570,Z1553,Z1553⟩,⟨Z2441,Z7837,Z2441,Z2441⟩,Z3359⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5745,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u53 Z1885 53),Z6913,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2728 53),Z3601⟩⟩,⟨⟨⟨Z387,Z3875,Z387,Z387⟩,⟨(R u57 Z1239 57),Z6118,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z7199,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2919 57)⟩,⟨⟨Z637,(R (R Z5174 u48 48) u112 112),Z637,Z637⟩,⟨Z1410,Z6382,Z1410,Z1410⟩,⟨Z2316,Z7477,Z2316,Z2316⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z743,(R (R Z5599 u32 32) u96 96),Z743,Z743⟩,⟨(R u1 Z1663 1),Z6638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 (R u53 Z2525 53) 57),Z3417⟩,⟨⟨Z1023,(R (R Z5801 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1939,Z6941,Z1939,Z1939⟩,(R u117 Z2747 117),Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3682,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R (R Z5817 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z6979,Z1951,Z1951⟩,Z2753⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z6138,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2149,Z7235,Z2149,Z2149⟩,(R u57 Z2927 57)⟩,⟨⟨Z651,(R (R Z5340 u32 32) u96 96),Z651,Z651⟩,⟨Z1424,Z6409,Z1424,Z1424⟩,⟨Z2322,Z7520,Z2322,Z2322⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z748,(R (R (R (R Z5610 u32 32) u48 48) u96 96) u112 112),Z748,Z748⟩,⟨(R u65 Z1700 65),Z6661,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2576,Z3425⟩⟩,⟨⟨⟨Z175,Z3727,Z175,Z175⟩,⟨Z1101,Z5855,Z1101,Z1101⟩,⟨Z1984,Z7038,Z1984,Z1984⟩,(R u117 Z2786 117)⟩,⟨⟨(R u78 Z473 78),(R (R Z5005 u48 48) u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1313,Z6197,Z1313,Z1313⟩,⟨(R Z2188 u122 122),Z7272,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z694 78),(R (R Z5390 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1474,Z6474,Z1474,Z1474⟩,⟨Z2365,Z7692,Z2365,Z2365⟩,Z3211⟩,⟨⟨(R u1 Z814 1),Z5663,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z6787,Z1755,Z1755⟩,Z2666,Z3495⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3786,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u87 Z1157 87),Z6002,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2028,Z7113,Z2028,Z2028⟩,(R u117 Z2844 117)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5075 u32 32) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1352,Z6270,Z1352,Z1352⟩,⟨Z2228,Z7353,Z2228,Z2228⟩,(R u57 Z3014 57)⟩,⟨⟨Z710,(R (R Z5488 u48 48) u112 112),Z710,Z710⟩,⟨(R (R Z1526 u14 14) u32 32),Z6542,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2415,Z7761,Z2415,Z2415⟩,Z3317⟩,⟨⟨Z899,Z5719,Z899,Z899⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6898,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,Z2697,Z3579⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),Z3835,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R u87 Z1181 87),Z6066,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2093 57),Z7184,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2898⟩,⟨⟨(R Z620 u14 14),(R (R Z5125 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1384,Z6338,Z1384,Z1384⟩,⟨(R (R Z2267 u36 36) u48 48),Z7434,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,(R u64 Z3071 64)⟩,⟨⟨Z732,Z5540,Z732,Z732⟩,⟨(R u87 Z1590 87),Z6589,(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2446,Z3378⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5761 u48 48) u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u117 Z1907 117),Z6923,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2735 53),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3692,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5823,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1962,Z6990,Z1962,Z1962⟩,(R u53 Z2758 53)⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z6154,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2161,Z7242,Z2161,Z2161⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z682 78),(R (R Z5351 u32 32) u96 96),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6422,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2330,Z7561,Z2330,Z2330⟩,(R u64 Z3170 64)⟩,⟨⟨Z752,(R (R (R (R Z5625 u32 32) u48 48) u96 96) u112 112),Z752,Z752⟩,⟨Z1729,Z6674,Z1729,Z1729⟩,Z2599,Z3441⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3735,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1114,Z5954,Z1114,Z1114⟩,⟨Z2005,Z7051,Z2005,Z2005⟩,Z2805⟩,⟨⟨Z493,(R (R Z5022 u48 48) u112 112),Z493,Z493⟩,⟨Z1325,Z6214,Z1325,Z1325⟩,⟨Z2198,Z7290,Z2198,Z2198⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z698 78),Z5420,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1485,Z6493,Z1485,Z1485⟩,⟨Z2382,Z7710,Z2382,Z2382⟩,Z3237⟩,⟨⟨(R u65 Z849 65),(R (R Z5687 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6824,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2671,Z3506⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3794,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1163 87),Z6018,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2053 u36 36),Z7135,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u4 Z551 4),Z5080,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,Z6286,Z1367,Z1367⟩,⟨Z2234,Z7368,Z2234,Z2234⟩,(R u121 Z3028 121)⟩,⟨⟨Z714,(R (R Z5510 u32 32) u96 96),Z714,Z714⟩,⟨(R u78 Z1534 78),Z6550,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2419,Z7785,Z2419,Z2419⟩,Z3337⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z5731,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6905,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,(R u100 Z2706 100),Z3586⟩⟩,⟨⟨⟨(R u4 Z341 4),Z3841,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6082,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2112 121),Z7191,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2908⟩,⟨⟨(R u78 Z628 78),Z5142,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1390,Z6358,Z1390,Z1390⟩,⟨(R u100 Z2276 100),Z7444,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3088⟩,⟨⟨Z736,(R (R Z5568 u48 48) u112 112),Z736,Z736⟩,⟨(R u87 Z1594 87),Z6606,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R Z2450 u112 112),Z3385⟩,⟨⟨(R u4 Z980 4),(R (R Z5770 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z6929,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2739 117),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5841 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1971,Z6998,Z1971,Z1971⟩,(R u53 Z2762 53)⟩,⟨⟨Z436,(R (R Z4966 u32 32) u96 96),Z436,Z436⟩,⟨Z1288,Z6170,Z1288,Z1288⟩,⟨Z2171,Z7251,Z2171,Z2171⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z686 78),Z5367,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1455,Z6438,Z1455,Z1455⟩,⟨Z2344,Z7641,Z2344,Z2344⟩,(R u64 Z3174 64)⟩,⟨⟨Z758,(R (R (R (R Z5634 u32 32) u48 48) u96 96) u112 112),Z758,Z758⟩,⟨(R Z1737 u2 2),Z6690,(R Z1737 u2 2),(R Z1737 u2 2)⟩,(R Z2611 u122 122),Z3471⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3741,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,Z5970,Z1118,Z1118⟩,⟨Z2014,Z7078,Z2014,Z2014⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z517 u3 3),Z5035,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1337 u122 122),Z6234,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2216,Z7301,Z2216,Z2216⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z702 78),(R (R Z5434 u32 32) u96 96),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1497,Z6514,Z1497,Z1497⟩,⟨(R u78 Z2392 78),Z7738,(R u78 Z2392 78),(R u78 Z2392 78)⟩,(R Z3259 u128 128)⟩,⟨⟨Z864,Z5693,Z864,Z864⟩,⟨(R u100 Z1796 100),Z6854,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2681,Z3547⟩⟩,⟨⟨⟨Z281,Z3801,Z281,Z281⟩,⟨(R u87 Z1172 87),Z6038,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2059,Z7168,Z2059,Z2059⟩,(R u64 Z2874 64)⟩,⟨⟨(R u4 Z560 4),Z5105,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,Z6309,Z1373,Z1373⟩,⟨Z2238,Z7386,Z2238,Z2238⟩,(R u121 Z3038 121)⟩,⟨⟨Z718,(R (R Z5517 u32 32) u96 96),Z718,Z718⟩,⟨(R u78 Z1545 78),Z6558,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2438,Z7805,Z2438,Z2438⟩,Z3353⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5737 u48 48) u112 112),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u53 Z1874 53),Z6909,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2724 53),Z3594⟩⟩,⟨⟨⟨(R u4 Z351 4),Z3868,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1212 87),Z6106,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u121 Z2121 121),Z7196,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u78 Z633 78),(R (R Z5150 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1396,Z6370,Z1396,Z1396⟩,⟨Z2299,Z7458,Z2299,Z2299⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z740,(R (R (R (R Z5591 u32 32) u48 48) u96 96) u112 112),Z740,Z740⟩,⟨Z1598,Z6622,Z1598,Z1598⟩,(R u57 (R u53 Z2512 53) 57),Z3412⟩,⟨⟨(R u4 Z987 4),Z5795,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,Z6937,Z1931,Z1931⟩,(R u117 Z2743 117),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3721,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z5848 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1975,Z7025,Z1975,Z1975⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z464 u2 2),(R (R Z4989 u32 32) u96 96),(R Z464 u2 2),(R Z464 u2 2)⟩,⟨Z1302,Z6186,Z1302,Z1302⟩,⟨(R Z2183 u122 122),Z7260,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z690 78),Z5374,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1470,Z6458,Z1470,Z1470⟩,⟨Z2348,Z7675,Z2348,Z2348⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5638 u32 32) u96 96),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1744,Z6742,Z1744,Z1744⟩,Z2660,Z3488⟩⟩,⟨⟨⟨Z225,Z3775,Z225,Z225⟩,⟨Z1125,Z5989,Z1125,Z1125⟩,⟨Z2024,Z7105,Z2024,Z2024⟩,(R u117 Z2834 117)⟩,⟨⟨Z535,(R (R Z5041 u48 48) u112 112),Z535,Z535⟩,⟨Z1341,Z6253,Z1341,Z1341⟩,⟨Z2222,Z7337,Z2222,Z2222⟩,(R u57 Z3010 57)⟩,⟨⟨Z706,(R (R Z5441 u32 32) u96 96),Z706,Z706⟩,⟨Z1505,Z6533,Z1505,Z1505⟩,⟨Z2401,Z7756,Z2401,Z2401⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z887 u2 2),Z5699,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1808,Z6878,Z1808,Z1808⟩,(R Z2691 u36 36),Z3568⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u23 23),Z3809,(R (R Z306 u3 3) u23 23),(R (R Z306 u3 3) u23 23)⟩,⟨(R u87 Z1177 87),Z6054,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,Z7178,Z2083,Z2083⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z5118 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1377,Z6322,Z1377,Z1377⟩,⟨Z2242,Z7428,Z2242,Z2242⟩,Z3052⟩,⟨⟨Z722,Z5530,Z722,Z722⟩,⟨Z1565,Z6574,Z1565,Z1565⟩,⟨Z2442,Z7838,Z2442,Z2442⟩,Z3372⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5750,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u53 Z1888 53),Z6914,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2729 53),Z3602⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3876,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z6122,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z7200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2920 57)⟩,⟨⟨Z638,(R (R Z5176 u48 48) u112 112),Z638,Z638⟩,⟨(R Z1415 u32 32),Z6386,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,Z7480,Z2318,Z2318⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z744,(R (R (R (R Z5601 u32 32) u48 48) u96 96) u112 112),Z744,Z744⟩,⟨(R u65 Z1689 65),Z6642,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3418⟩,⟨⟨(R u53 Z1032 53),Z5802,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,Z6942,Z1942,Z1942⟩,(R u117 Z2748 117),Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R (R Z5818 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,Z6980,Z1952,Z1952⟩,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z6142,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z7236,Z2151,Z2151⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z679 78),(R (R Z5341 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6410,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2323,Z7527,Z2323,Z2323⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z749,(R (R Z5613 u32 32) u96 96),Z749,Z749⟩,⟨(R u65 Z1703 65),Z6662,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2581,Z3427⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3729,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,Z5860,Z1103,Z1103⟩,⟨Z1986,Z7041,Z1986,Z1986⟩,(R u117 Z2787 117)⟩,⟨⟨Z476,Z5011,Z476,Z476⟩,⟨Z1315,Z6202,Z1315,Z1315⟩,⟨Z2189,Z7281,Z2189,Z2189⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z695 78),(R (R Z5399 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1476,Z6478,Z1476,Z1476⟩,⟨Z2379,Z7695,Z2379,Z2379⟩,(R u64 Z3218 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z5665 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u66 66),Z6821,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2667,Z3498⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3787,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨(R u87 Z1158 87),Z6006,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2030,Z7116,Z2030,Z2030⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5076,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1358,Z6274,Z1358,Z1358⟩,⟨Z2230,Z7356,Z2230,Z2230⟩,(R u57 Z3015 57)⟩,⟨⟨Z711,(R (R Z5490 u48 48) u112 112),Z711,Z711⟩,⟨Z1531,Z6545,Z1531,Z1531⟩,⟨Z2416,Z7763,Z2416,Z2416⟩,Z3319⟩,⟨⟨Z908,Z5724,Z908,Z908⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6899,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,(R u100 Z2698 100),Z3581⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z6070,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z7185,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2901⟩,⟨⟨(R Z621 u14 14),Z5128,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1386,Z6342,Z1386,Z1386⟩,⟨(R (R Z2268 u36 36) u48 48),Z7435,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,Z3072⟩,⟨⟨Z733,Z5545,Z733,Z733⟩,⟨Z1591,Z6590,Z1591,Z1591⟩,Z2447,Z3380⟩,⟨⟨(R u4 Z973 4),Z5762,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),Z6924,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2736 53),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5837,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1963,Z6992,Z1963,Z1963⟩,(R u53 Z2759 53)⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z6158,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2163,Z7244,Z2163,Z2163⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z683 78),(R (R Z5356 u48 48) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6426,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2334,Z7567,Z2334,Z2334⟩,(R u64 Z3171 64)⟩,⟨⟨Z753,(R (R Z5630 u32 32) u96 96),Z753,Z753⟩,⟨(R (R Z1734 u2 2) u36 36),Z6678,(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,(R Z2607 u122 122),Z3446⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3737,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1115,Z5958,Z1115,Z1115⟩,⟨Z2007,Z7066,Z2007,Z2007⟩,(R u53 Z2807 53)⟩,⟨⟨Z512,Z5023,Z512,Z512⟩,⟨Z1326,Z6218,Z1326,Z1326⟩,⟨Z2207,Z7297,Z2207,Z2207⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z699 78),Z5422,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1487,Z6494,Z1487,Z1487⟩,⟨(R u78 Z2383 78),Z7721,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3256⟩,⟨⟨(R u65 Z851 65),(R (R Z5688 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6825,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2673,Z3530⟩⟩,⟨⟨⟨Z264,Z3797,Z264,Z264⟩,⟨(R u87 Z1164 87),Z6022,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R (R Z2055 u36 36) u48 48),Z7142,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,Z2859⟩,⟨⟨(R u4 Z554 4),(R (R Z5095 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1368,Z6294,Z1368,Z1368⟩,⟨Z2235,Z7371,Z2235,Z2235⟩,(R u121 Z3029 121)⟩,⟨⟨Z715,(R (R Z5511 u32 32) u96 96),Z715,Z715⟩,⟨(R u78 Z1536 78),Z6553,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2420,Z7788,Z2420,Z2420⟩,Z3341⟩,⟨⟨(R Z915 u66 66),(R (R Z5732 u48 48) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6906,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,(R u100 Z2709 100),Z3589⟩⟩,⟨⟨⟨(R u4 Z345 4),Z3854,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1206 u23 23) u32 32),Z6086,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u121 Z2115 121),Z7192,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2909 u128 128)⟩,⟨⟨(R u78 Z629 78),Z5143,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1391,Z6361,Z1391,Z1391⟩,⟨(R u100 Z2282 100),Z7448,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3098⟩,⟨⟨Z737,(R (R Z5570 u48 48) u112 112),Z737,Z737⟩,⟨Z1595,Z6610,Z1595,Z1595⟩,(R Z2451 u112 112),Z3386⟩,⟨⟨(R u4 Z982 4),(R (R Z5772 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z6934,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2740 117),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5843 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1972,Z7006,Z1972,Z1972⟩,(R u53 Z2763 53)⟩,⟨⟨Z440,(R (R Z4981 u32 32) u96 96),Z440,Z440⟩,⟨Z1293,Z6174,Z1293,Z1293⟩,⟨Z2175,Z7252,Z2175,Z2175⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z687 78),Z5368,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1459,Z6442,Z1459,Z1459⟩,⟨Z2345,Z7661,Z2345,Z2345⟩,Z3183⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R (R Z5635 u32 32) u48 48) u96 96) u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1738 u2 2) u36 36),Z6694,(R (R Z1738 u2 2) u36 36),(R (R Z1738 u2 2) u36 36)⟩,Z2623,Z3472⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3753,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,Z5974,Z1119,Z1119⟩,⟨Z2018,Z7079,Z2018,Z2018⟩,(R u53 Z2818 53)⟩,⟨⟨(R Z518 u3 3),(R (R Z5036 u48 48) u112 112),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1338 u122 122),Z6238,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2219,Z7303,Z2219,Z2219⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z703 78),(R (R (R (R Z5436 u32 32) u48 48) u96 96) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1498,Z6518,Z1498,Z1498⟩,⟨(R u78 Z2393 78),Z7744,(R u78 Z2393 78),(R u78 Z2393 78)⟩,(R Z3260 u128 128)⟩,⟨⟨Z877,Z5694,Z877,Z877⟩,⟨(R u100 Z1799 100),Z6860,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2684,Z3550⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u23 23),Z3803,(R (R Z302 u3 3) u23 23),(R (R Z302 u3 3) u23 23)⟩,⟨(R u87 Z1174 87),Z6042,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u100 Z2062 100),Z7170,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z5115 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1374,Z6310,Z1374,Z1374⟩,⟨Z2239,Z7392,Z2239,Z2239⟩,(R u121 Z3039 121)⟩,⟨⟨Z719,(R (R Z5518 u32 32) u96 96),Z719,Z719⟩,⟨(R u78 Z1546 78),Z6561,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2439,Z7806,Z2439,Z2439⟩,Z3355⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5740,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u53 Z1879 53),Z6911,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2725 53),Z3595⟩⟩,⟨⟨⟨(R u4 Z352 4),Z3873,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z6110,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u121 Z2123 121),Z7197,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z634 78),(R (R Z5165 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1397,Z6374,Z1397,Z1397⟩,⟨Z2302,Z7465,Z2302,Z2302⟩,(R Z3102 u122 122)⟩,⟨⟨Z741,(R (R Z5592 u32 32) u96 96),Z741,Z741⟩,⟨(R u87 Z1599 87),Z6630,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R u57 (R u53 Z2518 53) 57),Z3413⟩,⟨⟨(R u4 Z989 4),(R (R Z5796 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1935,Z6938,Z1935,Z1935⟩,(R u117 Z2744 117),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3722,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z5849 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1976,Z7028,Z1976,Z1976⟩,(R u117 Z2783 117)⟩,⟨⟨(R (R Z465 u2 2) u14 14),(R (R Z4995 u48 48) u112 112),(R (R Z465 u2 2) u14 14),(R (R Z465 u2 2) u14 14)⟩,⟨Z1305,Z6189,Z1305,Z1305⟩,⟨(R Z2185 u122 122),Z7261,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u78 Z691 78),(R (R Z5375 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1471,Z6462,Z1471,Z1471⟩,⟨Z2353,Z7683,Z2353,Z2353⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5641 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u100 Z1749 100),Z6746,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2661,Z3489⟩⟩,⟨⟨⟨Z228,Z3778,Z228,Z228⟩,⟨Z1126,Z5990,Z1126,Z1126⟩,⟨Z2025,Z7110,Z2025,Z2025⟩,(R u117 Z2835 117)⟩,⟨⟨Z538,Z5042,Z538,Z538⟩,⟨Z1346,Z6254,Z1346,Z1346⟩,⟨Z2224,Z7341,Z2224,Z2224⟩,(R u57 Z3011 57)⟩,⟨⟨Z707,(R (R Z5447 u48 48) u112 112),Z707,Z707⟩,⟨Z1507,Z6537,Z1507,Z1507⟩,⟨Z2412,Z7757,Z2412,Z2412⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z888 u2 2),Z5712,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1817 u67 67),Z6884,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2692 u36 36),Z3570⟩⟩,⟨⟨⟨(R u87 Z321 87),Z3823,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u87 Z1178 87),Z6058,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u57 Z2086 57),Z7179,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2892⟩,⟨⟨Z599,(R (R (R (R Z5120 u32 32) u48 48) u96 96) u112 112),Z599,Z599⟩,⟨Z1378,Z6326,Z1378,Z1378⟩,⟨Z2245,Z7429,Z2245,Z2245⟩,Z3068⟩,⟨⟨Z723,Z5534,Z723,Z723⟩,⟨Z1566,Z6578,Z1566,Z1566⟩,⟨Z2443,Z7840,Z2443,Z2443⟩,Z3373⟩,⟨⟨(R u87 Z954 87),Z5753,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1900 117),Z6915,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2731 53),Z3603⟩⟩,⟨⟨⟨(R u1 Z392 1),Z3877,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z6126,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,Z7227,Z2131,Z2131⟩,(R u57 Z2921 57)⟩,⟨⟨Z639,(R (R Z5327 u32 32) u96 96),Z639,Z639⟩,⟨Z1418,Z6390,Z1418,Z1418⟩,⟨Z2319,Z7483,Z2319,Z2319⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z745,(R (R Z5604 u32 32) u96 96),Z745,Z745⟩,⟨(R u65 Z1692 65),Z6646,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3420⟩,⟨⟨(R u53 Z1041 53),Z5804,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1945,Z6943,Z1945,Z1945⟩,(R u117 Z2749 117),Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26678 ok26678)
