import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s29176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 963883575726948380) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 1144046255204073572) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 6789122476433113088020) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 139646432673797) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 9298167914032467279916) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449493) (lf 1022405086409916438) (lf 16443449493) (lf 16443449493)) (node (lf 8523800663) (lf 8560181050895361425440) (lf 8523800663) (lf 8523800663))) (node (node (lf 801725406134829203) (lf 1144016568994218042) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 135251876954262) (lf 9150548929844295155764) (lf 135251876954262) (lf 135251876954262)) (node (lf 15101305037) (lf 1022425979412856888) (lf 15101305037) (lf 15101305037)) (node (lf 141304224686305) (lf 17180639294) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 51129505521677) (lf 1135039056419192944) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217785703672605851654) (lf 9371873843126332932172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 8560009903114404757516) (lf 57731273498665) (lf 57731273498665)) (lf 3178809))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 1035951066443415580) (lf 12416524453) (lf 12416524453)) (node (lf 100949364581849158054887438) (lf 1022399588180606988) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363561) (lf 140747420975124) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81000834017446539126980612) (lf 1116987274514333740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 810743597149618222) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 1022435873004388378) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872496543863466164280) (lf 1153018272636338212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429659287) (lf 1035941172919189582) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 53332555800609) (lf 140752723673156) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326217) (lf 972891875030270032) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1008900880973791260) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9372062994310682837068) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465800) (lf 1153040261258608652) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162439))) (node (node (node (lf 122887) (lf 95666437472284) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 1144046255204073500) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 1022398488803180558) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 8560226081394077073430) (lf 974965) (lf 974965))) (node (node (lf 13892706443) (lf 837768495663366196) (lf 13892706443) (lf 13892706443)) (node (lf 12550840499) (lf 8855355985369596788782) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 124805307940896) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 1153018272770555942) (lf 1040507) (lf 1040507))) (node (node (lf 10805780631) (lf 123152013983749) (lf 10805780631) (lf 10805780631)) (node (lf 8389091373) (lf 8855364999165921312826) (lf 8389091373) (lf 8389091373)) (node (lf 141302345441441) (lf 124809066037336) (lf 141302345441441) (lf 141302345441441)) (lf 3293461)) (node (node (lf 11208532131) (lf 1116988373152940060) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 9150666037728258162766) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 7674566188674247294990) (lf 1958091) (lf 1958091)) (lf 3260753))) (node (node (node (lf 1253511) (lf 117653515763719) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 837764095402262572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595473) (lf 140752723230734) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131109) (lf 8117315077937450762272) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 927843786880041018) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 9297996781644673400884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1802442) (lf 1022424878693253158) (lf 1802442) (lf 1802442)) (node (lf 141304358953199) (lf 1153035865627951152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269899) (lf 138547391594596) (lf 1269899) (lf 1269899)) (node (lf 140749837828256) (lf 1035930175722520634) (lf 140749837828256) (lf 140749837828256)) (node (lf 1892455) (lf 5903624713299868942348) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 810740302977712260) (lf 963872580610506780) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132458688581) (lf 9372081014206750490710) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517101) (lf 140747018321934) (lf 16980517101) (lf 16980517101)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 1080977167783411740) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 9150666050922397696102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 1153009475469443092) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 810742499852582956) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1135001672419672108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134155184308372) (lf 1022425977131155478) (lf 134155184308372) (lf 134155184308372)) (node (lf 16712130775) (lf 8560226086891635212320) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836929063844724740) (lf 112156897542149) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1405189058262892584) (lf 9298167918430513791028) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 69825498701911) (lf 124806918553656) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018097) (lf 1153035866970128452) (lf 17249018097) (lf 17249018097))) (node (node (lf 6241361941) (lf 1144050653720461432) (lf 6241361941) (lf 6241361941)) (node (lf 127007486189767) (lf 9150548943038434689100) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 747674508118507532) (lf 66528037642341) (lf 66528037642341)) (lf 3309881))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 1144037459110920220) (lf 15637881001) (lf 15637881001)) (node (lf 114912858267791) (lf 1022408384273760268) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 8560226080294565445652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 112711552835723) (lf 837765192095219717) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 7600896323561772761134) (lf 11879702673) (lf 11879702673)) (node (lf 118761685827734) (lf 140752723329050) (lf 118761685827734) (lf 118761685827734)) (node (lf 136905641238745) (lf 1153022670682914852) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 1135020364855738446) (lf 1253401) (lf 1253401)) (node (lf 4228341803) (lf 7600977394952135344186) (lf 4228341803) (lf 4228341803)) (node (lf 12986944728738600517664) (lf 124807858077766) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260685) (lf 1153042464845299792) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164750401552) (lf 1116987273641295900) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 8486466157483194499150) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579047833768) (lf 140746884366348) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511))) (node (node (node (lf 1171591) (lf 98959536390151) (lf 1171591) (lf 1171591)) (node (lf 3020251173) (lf 6862972516317008347180) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 1022407284896333838) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 738675007592628250) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 963869285229969460) (lf 1140973581) (lf 1140973581)) (node (lf 1466531) (lf 9298122879135705120814) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 1022413883442593828) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304224719069) (lf 140748628934694) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393365) (lf 1080987064797626464) (lf 12416393365) (lf 12416393365)) (node (lf 8389042205) (lf 8265105217603160948794) (lf 8389042205) (lf 8389042205)) (node (lf 1153045214430625952) (lf 1044959922884509788) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3227927)) (node (node (lf 12013887651) (lf 918833285130780700) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 7674584203072756809742) (lf 1663147) (lf 1663147)) (lf 3178841))) (node (node (node (lf 1253509) (lf 123151744991239) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 9297996777246626889772) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 1022407285298987028) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852564533) (lf 1153018272367902752) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 1008908580172857402) (lf 14026940557) (lf 14026940557)) (node (lf 1098977826827436180) (lf 8265060178308352278580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1654938) (lf 1022438072832983078) (lf 1654938) (lf 1654938)) (node (lf 17181958382) (lf 1153049059767681072) (lf 17181958382) (lf 17181958382))) (node (node (lf 2214830107) (lf 139647037456484) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 9150620990736868098106) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 7674512144379207122956) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260709)) (node (node (lf 10846892702916925472774) (lf 1080966172666970140) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132727140365) (lf 1144037459110953056) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 8560226076996030562318) (lf 16980484269) (lf 16980484269)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 1008923970718318620) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 9372063008604333998182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 8560027921910960783380) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 927836090164428844) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 124804636852246) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089207) (lf 1153040262600785952) (lf 2089207) (lf 2089207))) (node (node (lf 12147957909) (lf 1117004866700378188) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289616048152) (lf 1116991671688265780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 124809065988158) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 936857580453101638) (lf 3416479) (lf 3416479))) (node (node (lf 10805764239) (lf 1144052852273938439) (lf 10805764239) (lf 10805764239)) (node (lf 127008023044291) (lf 1144026463994675276) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 7674674273965792755724) (lf 66528037642281) (lf 66528037642281)) (lf 3350935))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 138546787418140) (lf 11745468587) (lf 11745468587)) (node (lf 936862535504150670) (lf 1022424876948422668) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132506789224625) (lf 1153049057888632852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 927837189676056622) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 8486340039101441851438) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 1022418281220735008) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 7674737337554715590692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893719) (lf 117656670470230) (lf 5972893719) (lf 5972893719)) (node (lf 12550815914) (lf 8855355991966666555450) (lf 12550815914) (lf 12550815914)) (node (lf 123709890961617) (lf 1022435876628267088) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244303) (lf 990910671586295896) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164750401552) (lf 837765192095219740) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047094345) (lf 9371909873022863589454) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 666610816484802574) (lf 892971) (lf 892971)) (lf 3457357))) (node (node (node (lf 204817) (lf 102263641554972) (lf 204817) (lf 204817)) (node (lf 3020201997) (lf 8264952087519248678956) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461298487312) (lf 1022424877082640398) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 792718203121172506) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 1035926879402246196) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 9150666020136072118318) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 936838889090973732) (lf 16711950553) (lf 16711950553)) (node (lf 140754468896988) (lf 1153049059096592422) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14564139161) (lf 1144037459580928096) (lf 14564139161) (lf 14564139161)) (node (lf 12416589985) (lf 9298122885732774887482) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 17181728862) (lf 843875) (lf 843875)) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 98962757812252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679563) (lf 9371954913417183887446) (lf 1679563) (lf 1679563)) (node (lf 7584194637) (lf 747675609777618958) (lf 7584194637) (lf 7584194637)) (lf 3342681))) (node (node (node (lf 1384593) (lf 136347495137285) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 927836087949836332) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855378520966094717072) (lf 1022424877485293588) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072821) (lf 990879885126254624) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 1035930177802911802) (lf 1204243) (lf 1204243)) (node (lf 16577405079) (lf 7896134304032744914996) (lf 16577405079) (lf 16577405079)) (node (lf 68725987057693) (lf 1022424879364341808) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358969585) (lf 1044936275599802424) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 51129237069845) (lf 1117019160351539302) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940559313576148996) (lf 9298239979323086733370) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 5903633720499123699724) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227943)) (node (node (lf 11342766243) (lf 927853678659469340) (lf 11342766243) (lf 11342766243)) (node (lf 100344827885064449117683724) (lf 9298240000213807661152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 140747018584078) (lf 8523751535) (lf 8523751535)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 1117010363385823260) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 9372081028500401651824) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 1153018271562596372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 94567060504620) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 9298276000423524368428) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 1022418280818081818) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 140748226543648) (lf 2039929) (lf 2039929))) (node (node (lf 10256777027746147745798) (lf 963883578881130574) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515673) (lf 9298194940028278063156) (lf 1515673) (lf 1515673)) (node (lf 53332690018385) (lf 1022435875822960708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 990900775981645894) (lf 3211529) (lf 3211529))) (node (node (lf 10738679958) (lf 837764092583575580) (lf 10738679958) (lf 10738679958)) (node (lf 8486466154191170060422) (lf 9371981929517390020684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 8117504218126684389388) (lf 132506789404873) (lf 132506789404873)) (lf 3227973))) (node (node (node (lf 1220741) (lf 9060515845) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 1135033558256893980) (lf 11745452195) (lf 11745452195)) (node (lf 1071970524325265550) (lf 1022438071088152588) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8892402629997261095088) (lf 8117288050842128351254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9961593105863934074886) (lf 95666437914670) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8855234388183685070992) (lf 9371783754641110941742) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769369) (lf 936836690067718176) (lf 66526963769369) (lf 66526963769369)) (node (lf 9187586568371679461560) (lf 1153049058962374692) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3825475609) (lf 1117010364258517078) (lf 3825475609) (lf 3825475609)) (node (lf 3959857197) (lf 7896134307331279798330) (lf 3959857197) (lf 3959857197)) (node (lf 123709890896033) (lf 1044959922079203408) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 140752253075548) (lf 3178773) (lf 3178773))) (node (node (lf 15100813465) (lf 1008901980485435420) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 1144027563506303054) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 6125012664882062114830) (lf 1941731) (lf 1941731)) (lf 3457359))) (node (node (node (lf 598041) (lf 113254932381703) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 9297969755648862617644) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595533) (lf 1022435872199081998) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 140747823628314) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1135006071204577332) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 8264979113515059462196) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930377) (lf 1022438072698765348) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529118) (lf 96763331985456) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1270030489893355530) (lf 131948912345095) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 12349472928) (lf 8855446063959214129210) (lf 12349472928) (lf 12349472928)) (node (lf 57731139018789) (lf 639588117061419020) (lf 57731139018789) (lf 57731139018789)) (lf 3178785)) (node (node (lf 99517413499043) (lf 1135006070465789980) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893197963) (lf 9298194958719975735382) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 7674674275065304383502) (lf 7315693613) (lf 7315693613)) (lf 3318163))) (node (node (node (lf 1646761) (lf 138546786828293) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9298122878036193493036) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836805) (lf 1022438071625023508) (lf 14832836805) (lf 14832836805)) (node (lf 8523817079) (lf 7674728328156437577760) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 1080966174210916410) (lf 10134659219) (lf 10134659219)) (node (lf 135252279705766) (lf 9150512901047276126260) (lf 135252279705766) (lf 135252279705766)) (node (lf 15101305037) (lf 1022438073504071728) (lf 15101305037) (lf 15101305037)) (node (lf 17249067249) (lf 114355518177342) (lf 17249067249) (lf 17249067249))) (node (node (lf 18143888187405) (lf 1144040758115811430) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6789122472035066576908) (lf 1908841) (lf 1908841)) (lf 3178801)) (node (node (lf 11745419427) (lf 1080976068271767580) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 1117019159478976612) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 8117261028144852451348) (lf 7449927759) (lf 7449927759)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 1008919572671741980) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 1135043453861691492) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 7674566191972782178324) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812062219) (lf 139646903238684) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 1035922479141126188) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832672917) (lf 1022407285433204758) (lf 14832672917) (lf 14832672917)) (node (lf 7986798679) (lf 7969930276531855818784) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 927853682350473292) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9298122882434240004148) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1022431476971077688) (lf 16980386013) (lf 16980386013)) (node (lf 17249050865) (lf 140753058463806) (lf 17249050865) (lf 17249050865))) (node (node (lf 6241394717) (lf 1144046255673950320) (lf 6241394717) (lf 6241394717)) (node (lf 98531217821732469624815622) (lf 8265105227498765598796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1153009474932572172) (lf 66528037642343) (lf 66528037642343)) (lf 3211577))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 1080987063388209180) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 1022401787203895308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363537) (lf 7674728321559367811092) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 81000834017453136196747268) (lf 1135001673023848492) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 132503030849709) (lf 9150395804158429397038) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 1022438072027676698) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 828752495550857252) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1237139) (lf 1080977169192976462) (lf 1237139) (lf 1237139)) (node (lf 16711622809) (lf 9298276004821570879540) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 1022431477910601798) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178765) (lf 1153040265822011472) (lf 3178765) (lf 3178765))) (node (node (lf 53328528777241) (lf 94564711235612) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416071) (lf 9372081008709192351820) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621465768) (lf 990868890144440332) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211591))) (node (node (node (lf 188423) (lf 95666571690012) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 1135043453861691420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434513) (lf 1022399588314824718) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 1153035863883120662) (lf 958563) (lf 958563))) (node (node (lf 13892968591) (lf 918833288956182580) (lf 13892968591) (lf 13892968591)) (node (lf 12148170915) (lf 7896134300734210031662) (lf 12148170915) (lf 12148170915)) (node (lf 14564384969) (lf 1044959918857977888) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 8560118003799113007142) (lf 1007675) (lf 1007675))) (node (node (lf 12416393367) (lf 123154228609120) (lf 12416393367) (lf 12416393367)) (node (lf 8389091357) (lf 9150512904345811009594) (lf 8389091357) (lf 8389091357)) (node (lf 1153045214430691536) (lf 1044959922616074328) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3326229)) (node (node (lf 11476967587) (lf 1135002771930857500) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 9298239990318203011150) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 8117288046444081840142) (lf 1958059) (lf 1958059)) (lf 3342673))) (node (node (node (lf 1384583) (lf 117656804573212) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907596) (lf 8486340038001930223660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579145) (lf 1022399588717477908) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131061) (lf 6789194540624220913696) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940559) (lf 963872583764852794) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296319140) (lf 9371783757939645825076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1802394) (lf 1022425978204897318) (lf 1802394) (lf 1802394)) (node (lf 140754603131118) (lf 1153040263674527792) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1532059) (lf 139646433263621) (lf 1532059) (lf 1532059)) (node (lf 140749837828256) (lf 1135009369001066554) (lf 140749837828256) (lf 140749837828256)) (node (lf 57731273252903) (lf 6051198665889813790732) (lf 57731273252903) (lf 57731273252903)) (lf 3178789)) (node (node (lf 810742502000967812) (lf 1008908577555300380) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 1035951066443448416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 1153029266276384782) (lf 16175177933) (lf 16175177933)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 1117005965339246620) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 9298240003512342544486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 6493992585651732906004) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 810742499986800684) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082866318) (lf 1144008871808630828) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 134154915709076) (lf 1022431474689376278) (lf 134154915709076) (lf 134154915709076)) (node (lf 2040055) (lf 1153035864554209312) (lf 2040055) (lf 2040055))) (node (node (lf 10182836931263069331460) (lf 112159112331340) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1405189058262892568) (lf 9371954894725486215220) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 69825498701903) (lf 1044959920468590648) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249018081) (lf 990899676470018116) (lf 17249018081) (lf 17249018081))) (node (node (lf 6241361933) (lf 1144050653250650119) (lf 6241361933) (lf 6241361933)) (node (lf 127008023060679) (lf 9298122895628379537484) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 792710504392294412) (lf 62129454227529) (lf 62129454227529)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 126450683117596) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1022413881831981068) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347121) (lf 1153035863748902932) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 774698310208405636) (lf 837765192095219719) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686383) (lf 7896044228741662457902) (lf 16174686383) (lf 16174686383)) (node (lf 135254427492502) (lf 1022407286104293408) (lf 135254427492502) (lf 135254427492502)) (node (lf 141303956185305) (lf 936838887815757860) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1677910037) (lf 1144027563976278094) (lf 1677910037) (lf 1677910037)) (node (lf 4228341787) (lf 7896125300132025040954) (lf 4228341787) (lf 4228341787)) (node (lf 12986944728738600452128) (lf 1044959921408114758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326221) (lf 1044949469739335760) (lf 3326221) (lf 3326221))) (node (node (lf 1297089471455658008) (lf 1135001672419213340) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 5973286981) (lf 8855401038958056620110) (lf 5973286981) (lf 5973286981)) (node (lf 1117024664621220008) (lf 1153049057351761932) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342663))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 1237127) (lf 1237127)) (node (lf 3288703013) (lf 6862999537914772619308) (lf 3288703013) (lf 3288703013)) (node (lf 101553901350691461298487368) (lf 1022408384407977998) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 811059) (lf 747682204699901978) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 1008905281503756340) (lf 2214731791) (lf 2214731791)) (node (lf 1466515) (lf 9371909855430677545006) (lf 1466515) (lf 1466515)) (node (lf 136903762043081) (lf 1022418281489170468) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224653533) (lf 936839988267057190) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563877013) (lf 1080987064931844192) (lf 14563877013) (lf 14563877013)) (node (lf 8388976669) (lf 8486466146488078221370) (lf 8388976669) (lf 8388976669)) (node (lf 1153045214162190496) (lf 140752723869788) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3277079)) (node (node (lf 8338730055520019054755) (lf 927840484519739420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1008923970986836054) (lf 5302231115) (lf 5302231115)) (node (lf 1071986468854513834) (lf 738668410522861582) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3227993))) (node (node (node (lf 1384581) (lf 123154362794012) (lf 1384581) (lf 1384581)) (node (lf 26941189349415) (lf 9371783753541599313964) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 1022408384810631188) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980582645) (lf 7674674284960909033504) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879587985) (lf 102263507681338) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296204436) (lf 918833286741590068) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810525) (lf 1044959919260631078) (lf 1810525) (lf 1810525)) (node (lf 17114775790) (lf 140749836894264) (lf 17114775790) (lf 17114775790))) (node (node (lf 51129505521691) (lf 1080990363332509798) (lf 51129505521691) (lf 51129505521691)) (node (lf 1017924579749298371) (lf 9298194943326812946490) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 131407277777095) (lf 8117234002149041668108) (lf 131407277777095) (lf 131407277777095)) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 1116994970222805020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 8855473106447699329120) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 1153035863346249742) (lf 15906480301) (lf 15906480301)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 117654455762972) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 9372081023002843512934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 1153011674492731412) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 963864887183458348) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 9150666019036560490540) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1044959918186889238) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 990879885260718112) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 1135019265209892940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515701) (lf 1144013269855141940) (lf 1515701) (lf 1515701)) (node (lf 53332690051161) (lf 127558583386174) (lf 53332690051161) (lf 53332690051161)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 10403111055) (lf 1144052852877934716) (lf 10403111055) (lf 10403111055)) (node (lf 127008023109831) (lf 8855473095452583051340) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 936825693676224524) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 139646433263644) (lf 11611234467) (lf 11611234467)) (node (lf 8781587041621250719886) (lf 1022425976460066828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419117745) (lf 6493974572352735019030) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961448974183116652550) (lf 963865986695086126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833297) (lf 8855274920576303972398) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 124805307678752) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360920) (lf 936838888755429412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214797333) (lf 117656804687958) (lf 2214797333) (lf 2214797333)) (node (lf 12550815898) (lf 9150503897146556252218) (lf 12550815898) (lf 12550815898)) (node (lf 141302345474265) (lf 990906273875329104) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260687) (lf 1044953867785846872) (lf 3260687) (lf 3260687))) (node (node (lf 1319065) (lf 918829986595848220) (lf 1319065) (lf 1319065)) (node (lf 7047159881) (lf 8855446074954330406990) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1153002877996924942) (lf 614443) (lf 614443)) (lf 3359055))) (node (node (node (lf 335889) (lf 112159112134684) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 810742497637990444) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 1022425976594284558) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 1153018271965249562) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1080962875541815348) (lf 3288473613) (lf 3288473613)) (node (lf 3825639475) (lf 9298239972726016966702) (lf 3825639475) (lf 3825639475)) (node (lf 15101272217) (lf 1022431475628900388) (lf 15101272217) (lf 15101272217)) (node (lf 139104597410012) (lf 828759094768107568) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 7969822190145161576596) (lf 126452763508836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17248493745) (lf 9371909862027747311674) (lf 17248493745) (lf 17248493745)) (node (lf 1892579) (lf 140753059471464) (lf 1892579) (lf 1892579)) (lf 3195163)) (node (node (lf 88255274378863047984037892) (lf 1035926877187244060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1117010363385938006) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 1153012773601722382) (lf 7584194605) (lf 7584194605)) (lf 3342685))) (node (node (node (lf 1646737) (lf 136348368306204) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 9298086849239174463532) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855446076609906966672) (lf 1022425976996937748) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980549813) (lf 87967238963232) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 1035930175722176519) (lf 1543675923) (lf 1543675923)) (node (lf 12013854871) (lf 8265069185507607035956) (lf 12013854871) (lf 12013854871)) (node (lf 68725718491165) (lf 1022425978875985968) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304358969569) (lf 140749837156408) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1946378253) (lf 1117019159478976519) (lf 1946378253) (lf 1946378253)) (node (lf 13758931139) (lf 9372026955618059157562) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 5903651734897633214476) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309863)) (node (node (lf 11745435815) (lf 963882476215304220) (lf 11745435815) (lf 11745435815)) (node (lf 100344827939109294114947084) (lf 9372026976508780085344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 1153049057485979662) (lf 7584211023) (lf 7584211023)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1135024762163740700) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 9372081032898448162936) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 828743699457835028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 42334217805837) (lf 1035922481221517356) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 9372062976718496792620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470535) (lf 1022424877887946778) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528306077785) (lf 6789194542823244169252) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1252047977019793414) (lf 1008919575154917454) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 2039993) (lf 9371981916323250487348) (lf 2039993) (lf 2039993)) (node (lf 53332690018337) (lf 1022438074846249028) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 140750776680518) (lf 3227913) (lf 3227913))) (node (node (lf 10738679950) (lf 918828887084204060) (lf 10738679950) (lf 10738679950)) (node (lf 8486466157489772093574) (lf 9150666036628746534988) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 936825694615896076) (lf 132506789404841) (lf 132506789404841)) (lf 3260741))) (node (node (node (lf 1351813) (lf 126452897726469) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 1144040757645852700) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 124803965763596) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 8560009908611962896406) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11745239183) (lf 1035923580867362862) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 7600977388355065577518) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438467608) (lf 1022431475360464928) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445854497302006923448) (lf 6789194543922755797030) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5972959257) (lf 1117010364392734806) (lf 5972959257) (lf 5972959257)) (node (lf 3959857181) (lf 8265069188806141919290) (lf 3959857181) (lf 3959857181)) (node (lf 141302345474209) (lf 140751447810128) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195157) (lf 140753058463838) (lf 3195157) (lf 3195157))) (node (node (lf 15100813457) (lf 95664222879772) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 8855473096552094679118) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 693632412101591054) (lf 1941707) (lf 1941707)) (lf 3490127))) (node (node (node (lf 598057) (lf 113258757996572) (lf 598057) (lf 598057)) (node (lf 130304007577741) (lf 9371756731943835041836) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 1022438071222370318) (lf 123709085573321) (lf 123709085573321)) (node (lf 135256306630834) (lf 1153035864151556122) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 837768493448773684) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930329) (lf 1044959919126413348) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 140749300023344) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627475) (lf 136347495727109) (lf 12550627475) (lf 12550627475)) (node (lf 17181376688) (lf 9150593969139103825978) (lf 17181376688) (lf 17181376688)) (node (lf 107598678076773038304280644) (lf 7674485122781442850828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211553)) (node (node (lf 99517413531813) (lf 1144013269854748700) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 9150666042126304673878) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 828740403070435342) (lf 8389501005) (lf 8389501005)) (lf 3375457))) (node (node (node (lf 7379454317793767374980) (lf 138547391594524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 9371909854331165917228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482329) (lf 124804502634516) (lf 16443482329) (lf 16443482329)) (node (lf 8121147495) (lf 8117450185926272122912) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1135009369605242938) (lf 10403094675) (lf 10403094675)) (node (lf 135252279705750) (lf 9298086853637220974644) (lf 135252279705750) (lf 135252279705750)) (node (lf 1810637) (lf 1044959919931719728) (lf 1810637) (lf 1810637)) (node (lf 17249067233) (lf 140751447654462) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214830101) (lf 1144040757645852679) (lf 2214830101) (lf 2214830101)) (node (lf 47834058006599) (lf 7896134317226884448332) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941)) (lf 3244337)) (node (node (lf 15503515811) (lf 1117004865827602460) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 1135033558256894052) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 693635712783958036) (lf 7449927727) (lf 7449927727)) (lf 3457387))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 113256409186332) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 1144050653250650212) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 8117288049742616723476) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 139646432673799) (lf 9597722763) (lf 9597722763)) (node (lf 792729753094504590) (lf 1080958476085919788) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 134155184308420) (lf 1022418280549646358) (lf 134155184308420) (lf 134155184308420)) (node (lf 17114800375) (lf 8117504229121800667168) (lf 17114800375) (lf 17114800375))) (node (node (lf 83417800140907063963435012) (lf 963882479369502796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 8486511179185817124916) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353229) (lf 1022435875017654328) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 936856480941473860) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946329101) (lf 1135043454465704056) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821735768226848774) (lf 963882477154910284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 7674584201973245181964) (lf 66527500755017) (lf 66527500755017)) (lf 3227961))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 1117015860944044060) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300615) (lf 1022405085738827788) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419363505) (lf 7674737328758622568468) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81000834017453136398098436) (lf 1144008872278605868) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879702697) (lf 9297969756748374245422) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 124804905287706) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956299993) (lf 7674674287159932289060) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14429642899) (lf 1117005966212005966) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9372062981116543303732) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 1022435875957178438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 990906273539784784) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777233) (lf 1035922479140667420) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973286983) (lf 8265105228598277226574) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110232232) (lf 8560280119092047478796) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227975))) (node (node (node (lf 319495) (lf 98959536390149) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1144050653250650140) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1022401787338113038) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 1153049058022850582) (lf 958547) (lf 958547))) (node (node (lf 7600842263877932630150) (lf 927840488210939956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170899) (lf 9298086850338686091310) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 140752723378208) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 1153022670817132582) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 123154362826848) (lf 14563877015) (lf 14563877015)) (node (lf 3557138461) (lf 9298086856935755857978) (lf 3557138461) (lf 3557138461)) (node (lf 1013430876934635680) (lf 140752723837016) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162391)) (node (node (lf 12013838499) (lf 1144009971319816220) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 9298276019115222040654) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 8560009904213916385294) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 1646727) (lf 123151744991237) (lf 1646727) (lf 1646727)) (node (lf 1062944631225090188) (lf 8855274919476792344620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1022401787740766228) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566565) (lf 7674638256163890004000) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 963872583899070522) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319124) (lf 7600977391653600460852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14765605018) (lf 1022431475763118118) (lf 14765605018) (lf 14765605018)) (node (lf 140754603131118) (lf 1153042462697816112) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 18143888236565) (lf 139646903238756) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1144016568390025274) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173)) (node (node (lf 810742502202318980) (lf 102261292744732) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 51132727140421) (lf 1080987063388242016) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177901) (lf 8117459183229922230286) (lf 16175177901) (lf 16175177901)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 1135020364117164060) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 9372026979807314968678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 738671706910261268) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 837764097616855084) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082833550) (lf 8855473077860397006892) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134155184144532) (lf 1022435872735952918) (lf 134155184144532) (lf 134155184144532)) (node (lf 17114783975) (lf 8117540257918819696672) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876947) (lf 1035940073407561804) (lf 10268876947) (lf 10268876947)) (node (lf 11511308765289616048152) (lf 1035926877187637300) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 124807723647038) (lf 69825364418639) (lf 69825364418639)) (node (lf 17248952545) (lf 140750642462788) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805797015) (lf 1144052852273938437) (lf 10805797015) (lf 10805797015)) (node (lf 118211393151171) (lf 9371909871923351961676) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227497) (lf 7674638245168773726220) (lf 62129454227497) (lf 62129454227497)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 131948912345116) (lf 3154485291) (lf 3154485291)) (node (lf 131405532684431) (lf 1022418279878557708) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 1153042460818767892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 918813498284261508) (lf 837765197262700590) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686313) (lf 8264979110216524578862) (lf 11879686313) (lf 11879686313)) (node (lf 1108004270018969750) (lf 1022408385615937568) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956185273) (lf 140748494716964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214797335) (lf 1008923973201428566) (lf 2214797335) (lf 2214797335)) (node (lf 3959775259) (lf 8265060181606887161914) (lf 3959775259) (lf 3959775259)) (node (lf 12986944728738332016672) (lf 140752723689542) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162383) (lf 140751447769168) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455658000) (lf 1144008871808172060) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 7047028805) (lf 9150548944137946316878) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 5903624714399380570126) (lf 909421) (lf 909421)) (lf 3375437))) (node (node (node (lf 1368199) (lf 102258473926661) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 7600869300864496861228) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 1022413881966198798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 747682206847385626) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 98964972798004) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 9298167915131978907694) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 1022424878559035428) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153060609204256988) (lf 1153040263003439142) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12416458905) (lf 1135030260326170720) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705583) (lf 8855401027962940342330) (lf 69823216705583) (lf 69823216705583)) (node (lf 9445746396616225063072) (lf 127558583386206) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3293463)) (node (node (lf 1351717) (lf 963869282075574300) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 8855446079352376918102) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 1153011674090078222) (lf 7584194661) (lf 7584194661)) (lf 3277145))) (node (node (node (lf 1646725) (lf 6711115781) (lf 1646725) (lf 1646725)) (node (lf 34637904994347) (lf 7896125292435443646508) (lf 34637904994347) (lf 34637904994347)) (node (lf 8855446076609906966728) (lf 1022413882368851988) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2040053) (lf 8117396142730743578656) (lf 2040053) (lf 2040053))) (node (node (lf 14027071633) (lf 102263641899066) (lf 14027071633) (lf 14027071633)) (node (lf 12416606359) (lf 8855355988668131672116) (lf 12416606359) (lf 12416606359)) (node (lf 68725987057741) (lf 140752723427366) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304359002353) (lf 7969930289725995352120) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15944730714125) (lf 1080990361923141639) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8559955859918876213260) (lf 128108608413863) (lf 128108608413863)) (lf 3162407)) (node (node (lf 10847144904496058220550) (lf 1135009369000722460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 9298194964217533874272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1153040261392826382) (lf 1957999) (lf 1957999)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 1035945568885194780) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 6789194534027151147028) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 1008900883457245228) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 9298239971626505338924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 140752723296278) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023655) (lf 8560280130087163756576) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 1135019265344110668) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8855473082258443518004) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 1022425980218163268) (lf 53332690051153) (lf 53332690051153)) (node (lf 3383707) (lf 1153035867104346182) (lf 3383707) (lf 3383707))) (node (node (lf 87971266216078) (lf 783720896249823260) (lf 87971266216078) (lf 87971266216078)) (node (lf 7896134315035445444742) (lf 9150621000632472748108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205487591464) (lf 7969876222341210996748) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178821))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 1080990361923141660) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416656526) (lf 1022431474018287628) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014928) (lf 6789122477532624715798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9961593089371192508422) (lf 963865986829303854) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 9150422825756193669166) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769431) (lf 1022424878290599968) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 1153035864822644772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 3825410069) (lf 3825410069)) (node (lf 12550750362) (lf 9298077849736501100602) (lf 12550750362) (lf 12550750362)) (node (lf 123709890961569) (lf 1022438075651555408) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293455) (lf 140751984640088) (lf 3293455) (lf 3293455))) (node (node (lf 1319057) (lf 927837185984806940) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 9298167932724164952142) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 5903633721598635327502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408207))) (node (node (node (lf 598033) (lf 113254932381701) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 8855247897879028072492) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461164236816) (lf 936826794463068174) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 828747000140202010) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1116991672560844852) (lf 5435957261) (lf 5435957261)) (node (lf 3825639461) (lf 7600896326860307644468) (lf 3825639461) (lf 3825639461)) (node (lf 16711885001) (lf 936838890701586468) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 8560118009296671146032) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 126452897726564) (lf 1269787) (lf 1269787)) (node (lf 17248493729) (lf 1008908577824047162) (lf 17248493729) (lf 17248493729)) (node (lf 1859779) (lf 5903597691702104670220) (lf 1859779) (lf 1859779)) (lf 3244315)) (node (node (lf 88255274414891845003001860) (lf 1080962874132037660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198019) (lf 1144031961552814166) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 792711606051405838) (lf 8389501029) (lf 8389501029)) (lf 3244383))) (node (node (node (lf 1384601) (lf 136347495137287) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 9371873825534146887724) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609906933904) (lf 1022431474555158548) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007221) (lf 140748226281504) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 1035930177937129530) (lf 1812111379) (lf 1812111379)) (node (lf 16577257623) (lf 8486430114392524308532) (lf 16577257623) (lf 16577257623)) (node (lf 1567305453124812828) (lf 1022431476434206768) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 17249067257) (lf 108857959956542) (lf 17249067257) (lf 17249067257))) (node (node (lf 51129237069837) (lf 1135033558861054054) (lf 51129237069837) (lf 51129237069837)) (node (lf 13758963909) (lf 9298276008120105762874) (lf 13758963909) (lf 13758963909)) (node (lf 9076843046387410583718) (lf 8117261023746805940236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359023)) (node (node (lf 127005338443943) (lf 1008918473160097820) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114897932) (lf 9298276029010826690656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584210991) (lf 5903633724897170210836) (lf 7584210991) (lf 7584210991)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 1144031961552699420) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 1022395190134030348) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 7674674278363839266836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 80999653353768227677749252) (lf 1080958477495304236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 9372080991117006307372) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641372183) (lf 1022425977399590938) (lf 52232641372183) (lf 52232641372183)) (node (lf 66527500640313) (lf 7674638258362913259556) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1252047976952643590) (lf 113256409186309) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16711622825) (lf 9150666023434607001652) (lf 16711622825) (lf 16711622825)) (node (lf 53332689952801) (lf 124807723860036) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260681) (lf 1153049061244076102) (lf 3260681) (lf 3260681))) (node (node (lf 10738647182) (lf 927836086473162780) (lf 10738647182) (lf 10738647182)) (node (lf 8486466157489704943750) (lf 9372026965513663807564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 8560226075896518934540) (lf 136905372803273) (lf 136905372803273)) (lf 3293509))) (node (node (node (lf 1613957) (lf 94560953008133) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 1117024657037197340) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 1044959917515800588) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464106941382832) (lf 1153018271696814102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13892722831) (lf 1080959577006932014) (lf 13892722831) (lf 13892722831)) (node (lf 3959857203) (lf 7896125293534955274286) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 1022435873407041568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854496202495295672) (lf 792724800190939174) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5973155865) (lf 1135024762768031830) (lf 5973155865) (lf 5973155865)) (node (lf 8389091381) (lf 927843784531230778) (lf 8389091381) (lf 8389091381)) (node (lf 141302345441489) (lf 140752723771472) (lf 141302345441489) (lf 141302345441489)) (lf 3227925)) (node (node (lf 1335331) (lf 1035923578652311580) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 9298194954321929224270) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 693632414249074702) (lf 1941675) (lf 1941675)) (lf 3178833))) (node (node (node (lf 79791760605869320014184452) (lf 117653515763717) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 7600896322462261133356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595529) (lf 124804099981326) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007157) (lf 140747823890458) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 918836587491065914) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 8855274923874838855732) (lf 99517816152213) (lf 99517816152213)) (node (lf 9150593986187843141784) (lf 140752723410980) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544365527102) (lf 1153029268558086192) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269907) (lf 136348368306276) (lf 1269907) (lf 1269907)) (node (lf 17181376672) (lf 9298167921729048674362) (lf 17181376672) (lf 17181376672)) (node (lf 107598678076773038304280612) (lf 1152999579327774732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244321)) (node (node (lf 6641602578041397330052) (lf 918836583665713180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663115) (lf 9298239994716249522262) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 1153022669206519822) (lf 8389500973) (lf 8389500973)) (lf 3408225))) (node (node (node (lf 1138699) (lf 138546786828295) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 1008900881242652716) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836757) (lf 1044959918052671508) (lf 14832836757) (lf 14832836757)) (node (lf 8121147479) (lf 8560172043696106668064) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1135009369739460666) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 8486466143189543338036) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2072797) (lf 140752723509296) (lf 2072797) (lf 2072797)) (node (lf 141304224751857) (lf 140751984590910) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 51129505521685) (lf 1117024657909678192) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687948871) (lf 8265069198701746569292) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 7674566187574735667212) (lf 66527500755045) (lf 66527500755045)) (lf 3260721)) (node (node (lf 15503581351) (lf 1135019264605519900) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323589) (lf 1144040757645852772) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 1153006176934510612) (lf 8523735119) (lf 8523735119)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 1035941170838618140) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 1144052852273938532) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 8560009907512451268628) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 783720902222528556) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082866342) (lf 1116987273641754668) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 120960776175764) (lf 1022424877619511318) (lf 120960776175764) (lf 120960776175764)) (node (lf 16712130791) (lf 936836689732173856) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 1008918475643289676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405154423310975000) (lf 8855446060660679245876) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332690001999) (lf 1022438074040942648) (lf 53332690001999) (lf 53332690001999)) (node (lf 141303956250849) (lf 8560226106682844512324) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 51129237020685) (lf 1144050653250650117) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393167559) (lf 8855401037858544992332) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 7969732107153134878732) (lf 66527500754985) (lf 66527500754985)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1135030259721961500) (lf 15637815465) (lf 15637815465)) (node (lf 131405666967751) (lf 1022407284762116108) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347177) (lf 936830092662407188) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95117487743115) (lf 810743599498428462) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030849705) (lf 7527109347266800336942) (lf 132503030849705) (lf 132503030849705)) (node (lf 135254427492550) (lf 1044959918455324698) (lf 135254427492550) (lf 135254427492550)) (node (lf 141303956283609) (lf 8560118002699601379364) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1761431) (lf 1135020364721520718) (lf 1761431) (lf 1761431)) (node (lf 4228341811) (lf 9372080995515052818484) (lf 4228341811) (lf 4228341811)) (node (lf 12986944728738600517712) (lf 1022438074980466758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 8560280156475442823248) (lf 3244301) (lf 3244301))) (node (node (lf 1297054836503805968) (lf 1080958476085461020) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047028807) (lf 963883576666538062) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129196200) (lf 1153042460281896972) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260743))) (node (node (node (lf 581639) (lf 98964972404764) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1144052852273938460) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 1022405085873045518) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 8117288053041151606810) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 927840488345157684) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 9371873826633658515502) (lf 1532083) (lf 1532083)) (node (lf 14564384921) (lf 1022408385884373028) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347548) (lf 91265773846566) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780629) (lf 1035951068523839584) (lf 10805780629) (lf 10805780629)) (node (lf 8389042221) (lf 9371873833230728282170) (lf 8389042221) (lf 8389042221)) (node (lf 1153045214430691488) (lf 124809334472796) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3211543)) (node (node (lf 11476983971) (lf 837768490630152220) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 9372062995410194464846) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1153009475066789902) (lf 1859755) (lf 1859755)) (lf 3473751))) (node (node (node (lf 1187973) (lf 123154228576284) (lf 1187973) (lf 1187973)) (node (lf 1062946280693858444) (lf 9150422824656682041388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 1022405086275698708) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566517) (lf 8560081971703559094304) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 1008908580038639674) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 7896125296833490157620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765605018) (lf 1022435873809694758) (lf 14765605018) (lf 14765605018)) (node (lf 17181958390) (lf 140749300285488) (lf 17181958390) (lf 17181958390))) (node (node (lf 18143888236557) (lf 139646433263623) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 8855473085556978401338) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941)) (node (node (lf 1368103) (lf 1035930175722176540) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1135030259721994336) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1153030365788028942) (lf 16980484301) (lf 16980484301)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 1144027563506122780) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 9298276032309361573990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 7674584206371291693076) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 9298194935630231552044) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1022438071759241238) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 972865486751203360) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925139) (lf 1080976069681348684) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262794264) (lf 1080962874132430900) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1576312652513853518) (lf 114355853721662) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 9482770506747171700960) (lf 1153049061109858372) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10805797007) (lf 1144052852743716988) (lf 10805797007) (lf 10805797007)) (node (lf 127007486173379) (lf 1035940071327170636) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738601) (lf 1153018271025725452) (lf 66527500738601) (lf 66527500738601)) (lf 3277119))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 136347495727132) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074416656582) (lf 124803965501452) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419314353) (lf 140747421237268) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 918828891648401540) (lf 918829990421299246) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 837765194913890350) (lf 11879686289) (lf 11879686289)) (node (lf 135254360244374) (lf 1022413883174158368) (lf 135254360244374) (lf 135254360244374)) (node (lf 141303956054201) (lf 7674728330355460833316) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3825410071) (lf 1008923973335646294) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 8486421110491804434490) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944727638820388896) (lf 972891875365814352) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211535) (lf 1153049061915164752) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455625232) (lf 810743593928343580) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973352521) (lf 9298122896727891165262) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 7674512145478718750734) (lf 893003) (lf 893003)) (lf 3391821))) (node (node (node (lf 1630343) (lf 102258473926663) (lf 1630343) (lf 1630343)) (node (lf 3288702989) (lf 7896017206044386557996) (lf 3288702989) (lf 3288702989)) (node (lf 101553901283135817486237712) (lf 1022418280012775438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023669) (lf 792718200973688858) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 1035926879268028468) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 9298194936729743179822) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 1022425978070679588) (lf 15101272265) (lf 15101272265)) (node (lf 140754468897004) (lf 140748629196838) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 14563942553) (lf 1135030260460388448) (lf 14563942553) (lf 14563942553)) (node (lf 174830805049390) (lf 9150548933142830039098) (lf 174830805049390) (lf 174830805049390)) (node (lf 827491) (lf 17180680286) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 55528894341157) (lf 1008905279020367900) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 9298167937122211463254) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 7674593210272011567118) (lf 8389533805) (lf 8389533805)) (lf 3293529))) (node (node (node (lf 1253521) (lf 8926298140) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 918828888695078956) (lf 26941189349391) (lf 26941189349391)) (node (lf 8265082710607389065360) (lf 1022418280415428628) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712114357) (lf 8560118000500578123808) (lf 16712114357) (lf 16712114357))) (node (node (lf 14027202705) (lf 1035930175722176517) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 9298077846437966217268) (lf 12416508055) (lf 12416508055)) (node (lf 53332555702301) (lf 1022418282294476848) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249067261) (lf 936849883871707192) (lf 17249067261) (lf 17249067261))) (node (node (lf 1946378261) (lf 1117019159478976517) (lf 1946378261) (lf 1946378261)) (node (lf 11953832472922519257092) (lf 9150666026733141884986) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 1153002877862707212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211559)) (node (node (lf 10847144907794660253702) (lf 1144016568389681180) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100344237589254090412032012) (lf 9371981940512506298464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211047) (lf 1153042460416114702) (lf 7584211047) (lf 7584211047)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 1080981565829988380) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 9372063014101892137072) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 7674638249566820237332) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 94566926286892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795126824) (lf 9372026947921477763116) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 65426915254343) (lf 1022405086678351898) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023639) (lf 1153042461624074272) (lf 2023639) (lf 2023639))) (node (node (lf 1252013892092182534) (lf 1144026464464650316) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515689) (lf 9150620987438333214772) (lf 1515689) (lf 1515689)) (node (lf 53332690051105) (lf 1022431477776384068) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178761) (lf 972886377472131142) (lf 3178761) (lf 3178761))) (node (node (lf 87971266216078) (lf 810742494416699420) (lf 87971266216078) (lf 87971266216078)) (node (lf 8486430125394151096454) (lf 9298194953222417596492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 882782499087351820) (lf 136905372803303) (lf 136905372803303)) (lf 3195205))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 1117019159478976540) (lf 11611234443) (lf 11611234443)) (node (lf 1071971074416623758) (lf 1022435872064864268) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014896) (lf 7674566193072293806102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 81605370723237347941498886) (lf 1008901982968873006) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 9297996778346138517550) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 1022425977802244128) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302812229816) (lf 140748494979108) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5972893717) (lf 1080981567239487574) (lf 5972893717) (lf 5972893717)) (node (lf 102816283967642) (lf 9371864826031473524794) (lf 102816283967642) (lf 102816283967642)) (node (lf 141302345474257) (lf 124808529166416) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326223) (lf 1044956066809102428) (lf 3326223) (lf 3326223))) (node (node (lf 1843361) (lf 963865983540641820) (lf 1843361) (lf 1843361)) (node (lf 14027399367) (lf 1117005965339426894) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153003977508569102) (lf 1958125) (lf 1958125)) (lf 3440975))) (node (node (node (lf 335897) (lf 113258623778844) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 9150395803058917769260) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 1022431474152505358) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 1153022670011826202) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1135006071070359604) (lf 3288604689) (lf 3288604689)) (node (lf 3825639445) (lf 7896044232040197341236) (lf 3825639445) (lf 3825639445)) (node (lf 16711884953) (lf 1022435873675477028) (lf 16711884953) (lf 16711884953)) (node (lf 69826975096895) (lf 1153022671488221232) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10404224881745549475850) (lf 131950321729636) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17248428193) (lf 8486511182484352008250) (lf 17248428193) (lf 17248428193)) (node (lf 1859747) (lf 6124958620587021942796) (lf 1859747) (lf 1859747)) (lf 3277083)) (node (node (lf 88255274414894044227608580) (lf 1116991671687872540) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695947) (lf 8855473100950141190230) (lf 1695947) (lf 1695947)) (node (lf 7315693645) (lf 1153018271159943182) (lf 7315693645) (lf 7315693645)) (lf 3277151))) (node (node (node (lf 1646745) (lf 136348502523932) (lf 1646745) (lf 1646745)) (node (lf 34637770743823) (lf 963864884968865836) (lf 34637770743823) (lf 34637770743823)) (node (lf 8855446076609772716176) (lf 1022435872601735188) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023543) (lf 7305793446681575456800) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1080966174076698682) (lf 1812127763) (lf 1812127763)) (node (lf 101167016493206) (lf 8855364995867386429492) (lf 101167016493206) (lf 101167016493206)) (node (lf 1843421) (lf 1022435874480783408) (lf 1843421) (lf 1843421)) (node (lf 141304358904033) (lf 990906273405468734) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6241361947) (lf 1144040757645852677) (lf 6241361947) (lf 6241361947)) (node (lf 918844288368394372) (lf 9372062984415078187066) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457327)) (node (node (lf 15503532199) (lf 1035940071326973980) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082829) (lf 9372081019704308629600) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 5903651739295679725588) (lf 8523735143) (lf 8523735143)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 123152013983772) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465414) (lf 1022398488668962828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 1153022669609173012) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000833945388945089052676) (lf 1080958476085460999) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914660876304) (lf 6862999539014284247086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151174) (lf 1022431474957811738) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164312) (lf 8560081973902582349860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253527) (lf 113258623959118) (lf 1253527) (lf 1253527)) (node (lf 16711622837) (lf 9298239976024551850036) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800657) (lf 1044959921273897028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 8117540284307098763344) (lf 3293449) (lf 3293449))) (node (node (lf 10335993998) (lf 963864884028997660) (lf 10335993998) (lf 10335993998)) (node (lf 1646665) (lf 9298276018015710412876) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 1153035863212032012) (lf 136905372803241) (lf 136905372803241)) (lf 3342661))) (node (node (node (lf 1105927) (lf 94560953008135) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 1135039055815114780) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 140752723214348) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818463007429755056) (lf 7674674279463350894614) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11745222795) (lf 1135002772535476270) (lf 11745222795) (lf 11745222795)) (node (lf 1482931) (lf 8486421103894734667822) (lf 1482931) (lf 1482931)) (node (lf 12691900407449987383320) (lf 1022438072430329888) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1024123) (lf 8560081975002093977638) (lf 1024123) (lf 1024123))) (node (node (lf 10268893333) (lf 1144031962022789206) (lf 10268893333) (lf 10268893333)) (node (lf 3959791645) (lf 8486430117691059191866) (lf 3959791645) (lf 3959791645)) (node (lf 123709622460577) (lf 1022438076188426328) (lf 123709622460577) (lf 123709622460577)) (lf 3277077)) (node (node (lf 2617548835) (lf 1080959575597105180) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 9371981930616901648462) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 6789122473134578204686) (lf 1958115) (lf 1958115)) (lf 3244369))) (node (node (node (lf 1187975) (lf 117656670355484) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 8264979109117012951084) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 1044959917650018318) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389599349) (lf 1153049058291286042) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715087) (lf 918836587625283642) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 9150422829054728552500) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832722075) (lf 1022413883576811558) (lf 14832722075) (lf 14832722075)) (node (lf 115457101795695841518534718) (lf 1153030368069730352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627467) (lf 136347495727111) (lf 12550627467) (lf 12550627467)) (node (lf 17181311136) (lf 9371954898024021098554) (lf 17181311136) (lf 17181311136)) (node (lf 107598678076771388835266596) (lf 5682263784414951669772) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277089)) (node (node (lf 774711505958748292) (lf 927843783054671900) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1679437) (lf 9298276023513268551766) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 78071634313230) (lf 7315497005) (lf 7315497005)) (lf 3473761))) (node (node (node (lf 1006739467) (lf 138547525812252) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 9150593961442522431532) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564237461) (lf 140752723279892) (lf 14564237461) (lf 14564237461)) (node (lf 8523800679) (lf 7674737335355692335136) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1144016568860000314) (lf 10403111059) (lf 10403111059)) (node (lf 135252279607446) (lf 8855401024664405458996) (lf 135252279607446) (lf 135252279607446)) (node (lf 16980353229) (lf 1022424879901212728) (lf 16980353229) (lf 16980353229)) (node (lf 17249050873) (lf 120952588042302) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830093) (lf 1117024658043895920) (lf 2214830093) (lf 2214830093)) (node (lf 98530627489893313900199942) (lf 9298086866831360507980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 8117288045344570212364) (lf 57731273498697) (lf 57731273498697)) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 1144026463994478620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 1135039055815114852) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 6493974571253223391252) (lf 8523735087) (lf 8523735087)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p29176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416446083471119428e1588266a13700e401e909aa143154c84a509f856208d4130509d8d0a404a84dc4d1090d426601b803d08ca104a84bc16d192d3dd601c803b0cde3dd222fc60708be10da84ac5970d0e420a849c5970c0618da3dcc8070f71424619c88faa11f00dc01d82a30462098283dc66f007200ec15f907a8eeb20b43ba508d840633aa834d06900b9422e02e90690149422618d82f8a10f0c6c1b04d67807200dc01e8d6d0ab2359a842c66d0fdd420e3018570a10300e401e848b091a12c42758526a0ff182415586368fdf0c6c34586b48f6f1fbc40b87b6a0fb131425347e9900e1fa283dc31b05cd41e6268848aa0ef17dc2b250758f821ff43af471b901e1c6c02e50738f8606a43c88760a0e3114c824d04900b9414602e905103a141be3f38817104941b6251819c9017417c40586b6a0bb1f243a2c81b0e89202e0a6905c8c9b208c405864c8e77207439d506b94b60cf45355069a0c21c623e5c7cb101e419e3ae81b0a0cb03cc08c4fc58f0a1dea392cfc50e49203640b880d0c99418e40787ca8eb31d64396c81b0e591f1e18d86b6893f1a0c24f87c70ac9418640e8724a0bf053c82ec0eb00f5416e025804d05f941661a0833d1111415e18d86b4a0ab03b403d505389ae1ada4a2c943128a01ea828c7650e31413e25f871d80ba1c743e6504d80ba1154824d0490e35412e3e59049901e1efa3b3c80f0ecd25a64b2896900f5411e071807aa08b054403d5043898a12aa820c2b7056a01ea81fc2a3207b1824145503b84160742372c68d0c161b923f1cf090ab23ad23ddc7e30f751e4e077807a8f1b1e4c3c6503985420a1a3f8c8070fe140de27584e0a06b16dc79f50338f5e40c641187dc8f6720b43d9502f8cfe17dc36c502d8b8a139a815c37d0ac940a62f087030d9d409e27785df01363e32812c4590865408e1e0807a8ea3206c3a850218ebe407e38e805ca03b1d743c2c80f0f091e263ec8788a037130425546e38d221b8a80cc56d0b4d405e2f886d8a02b182431d47fb8ff616d2809c6050dc5404633886d0a00717941eb90029ff30b341678ff909d1403e2e484e0a01b13dc27047118e222082805c43f0c3d400606184348f8b40043e246dd8d821b72804c3931e853f6e2fe86dc9ec30f4479e47e19ec21eca389c7130fc13f361638fdb1e7d0c4602e8fcd0621401e34b84aea00b1a5c0938300a007181c2e55001902e20c21eac3d907aa00aa7ffc6c10d8e20ac36dc6c10cfe17dc36d45698aa215a27fdc5e11ff53ff62a9855703fd1fd67a486d88e2b1c543fa85b49ff71c0c7bd4ff987ba0f6c01543cf87a60f3c0154ff782c60cca7fac4f709c53fce7ee88309fe315542ab802a9fdf0f442744fd187a23f427f6c6810a1a1b623d8c8070f613fae30e8fe99042208c4004fe79e8e1ffa7f2c5f11fc71b0436d4fe187ae3f427efc697024e0bea7e8c16309d120ae7e8882a9fbb205c3f7427b845e09ea3fbc7f70b691f1e3f888070f8d3f6e2e183308b670ac412f45b18b6216cc30f826f08453f6634b8127095d1b6636086d89faf10ec30d4fd58a0619c43664fd38a6a06727e8c82d103d1dde40387769f9f1a2c18d86b8861f0c3c02e8fcd8f0e1c763fe871c9f970d9c1cb42eb8076085c0e081e085c30b8432982ea9f9304cc07a810503563f1e39d8fc5903a1d6a7e1c0fd0cb53f0616083309f7f0afc17d4fbd80720afc16581129e871a547a14fbb876e109c2384fb99f72398c10a8e669f7308441098e6e9f6f00e40a4807a9f6b07040ef4fb38cea0b927d8c04f06d20f341ca4e7d8432085c12f4e779cee3a041d08e7c9cef0e9c1d68e769f5f071c1214fad809a086c03d4fab81f6044a7d4c211060d3e9e07d814902253e9605580ad1f4708c42f58fa187a2172a7cfc04f077601ea7cec0fb05be044a7cdc0ab015a17ac12f4f99878a1ab431685a8815700dc0554765903a1d923d0c81b0f410c8e34286130dc90c86190832300f53e5e1e2807a9eff058c7bf4f9589ee13442a34f9389ee3d8a7c8c61508713e3e0ae816100553e2e7a584e917af0f6c1cb4a8d951a30325ddc47b0cb52a3651a8a8d02c62d9c5dd84e109fa2f5a7c4c1b3023e06727c0cf6b0a4d3d8641687da97af0d0c6054bbb8a220f441eb84df17262eec27784738a1610f4792846d88da01cc2394a8d8d823d8454687150f6620ac7c084e907920f441eb8b93177617f421e86d908461a040588bd71f0f049c0cf4f6189de3d841e88b92951b3d345b3834318163e247c38a8d0f5a3e2c1a18c0b09fa139a7c6c43d07960fca7c5c3c907a20f5c5c98bbb0bbe026c21e83f29f130d0c3388c0a9f0f17a47aa4f85871a00aa7c1c43d0a553e062858f4b17753dfe11a83349efb17a47bdc6710d9d3de62628f77824e12aa7bac2c105d13dce3a4880f0e613dc634b865a9edf0c7c1724f6d858e196a7b5cf470fb53da637f86d09ecf17a43674f6583b601ea7b1c3d709c13d8627584e69ebf0f442734f5d858e0cc27adc82f0f17208c3c54f59858e3d5e11d83309eab13f43694f53887a149a7a8c72d10361ef27a7c1631e9b0b1c1994f4b87ae13a27a4c5b5105e1fde41187f69e8f20b44154f458ce21b4a7a1c5530c1e07f42bb4f4186d20e7279fc6910dd53cf627e84e08b47141c1e5837d083d16862d080790b45) (ReplayFast.packedGroup 6 0x100c2e542f785fe195c17b5189826e03cc8c3c4990231461602580490339460e23e84e0a30303cc083517f81e645f6083913b101d45ee15f865aa2f3196c0e281e0a2ef088c2d542f1820a002404e42ed85e20bb432d51758d2e12aa8b9c0f502da041a8b8c36706ed45be39987d6a2db021c056516b80fe02d404f872fa0c21cba8b4c105227604628b3c2cb005511462288730a2cb03dc0ac81190e921d523a8c1590ea21c8a8b1c6590caa0bf28b0c08901d202b27c2c4ab094e04947c2515f843e07827f5cfeb0d8d457611081dea2b71a2c17c51598e920462811c03d2045455e3ec86a0a2ab19d42455153810602d2228c749022d112e225805508a1454634a8576a29f0ebc69c514d837e07b2403c67f0db63fcc403514b820200aa7d2c3b51f4945263ec8830a28f06fc0e8425784ae077a8a2cc7d05b6336a8a1c03d006e10328a0cf6b0a5544fe34590aea27b0394057513b8e761d1a89cc0dd015d1b7e2ff86dea26f1ca439f44bda03e1f3425e513583fa0c02899cb41087a2cc2898c60d0d260e4c2b74669839e19a42ae512f862644b615f8fb2a2331a2c88c512b863619ac35b480d8cf62032894c6730d9d449e16481fea24b0afc18a82e2a24708c4131512184620a2a88fc1a106b1447611885caa2370d5417d51198cda1f1a2eec5d50bba2a1288bcaed087a2bda88ac3d50b95444e1a18a40a2231a4c32d510f8dea1a1634286e6a21b0214015510b8c261baa884c5dd0d8d441e337831f0d6d09061208334847708ec7e05021a042069a882c65f21813dbe3378f6ea20717241315101a2022c7c19d8b70a2030d241a18adca1ff01cc1bb50fd8e761c62227c3b1042a412422750fb8baa19943634235846a3f0287cc1d904bd422e1e8908aa1ef43bc29450f59e7a16ec7bd50f38af215ba878c82b0db143be3ee87db0e223d1c36385ad0db143b63f4855aa1d715e41bc856ea1d312c434f50e78c1e15ba872c0e30515438e1b38394a13f13b4860843d213e20a2870c60b0d1a0ee41e3856ea1bf182c34685770ade08742d550dd86de1e7c02e50db903a436634f90d78fd6204286ac4fb0909434e18182e2a1a319b426a86b6a19f1c4440950cd84521692865c6610afa1a82864c77f0e3d05260a48112a18f3f0c08950c58e3e1dfc14e42a985520a9403d50c387a213ec27046e98c261ba2197c2bd065d430627690b98bb61b1a2d1c43d0b45428e2f385050d99427e3898526a11713e427041e5843e079283bc2270b4941c615782ad00f5419638f877f053d40ee2ed84ed1ffd40ae25a869e9f9308bc19744318b8210c27d2c36707313e7602390709f3700bc84545b18c0216c224fc551093d3e2e0b28fc8905b00dc7d24823806e3e6a40ec6832055206e0278f8a8b4717e42d148178aa242e240ac6971eed203e0219064900f154483b48058bca428a3fec5e5213d1fee019903a8ff305247ce455b8a9e156a082c031020915962a8856483a700cc0e941d5806607520e8c03303a10dbe01a836e86e300d41b840a1805e0282051c02f01450276017809c813f00bc04f40a5805e029208cc04302310476021811c8237010c08d41178086045a084c031021102ce02080b2816f010405b40b5808202d205cc041017107ae02281ea83db01140f641e9808a07a2085c0310215075e01981d683df01140f741078062041a1c0c04707010e0e023838286ff011c1bf4385808e0e122b3c5510acd1ebe41187ae8fcb208c3f247eb905a1faa3cdc7fd0f351da63fe87688e531ff4394477d8ffa1df2399c7fd0e651f063fe87c08f4f1ff43d34799901e1e623b8c80f0ee11d2640787488e7b203c39e47a5901e1e923f9c8070ff51f9e40388048fb3205c40a47d3902e1f9a3c8c7910fa51e7e3c8879e8fa31e443e847c38f221f0a3d5c7910f551e5e3ec87f28eff1f643bf47738fb21dca3b5c7d90ed51db640e87968ea720743a9472190361db22dac7f90b690176390805c8e3f1c7c02e47198e32017238bc71700b93f6e3608fda865f1b0c19746c78d7e1b1a36fc6c10dbd15762a7855c8abf153c2af4bd7809e2f5a858c5552161420e2a99082a157178c85550998bc6426281fc231207d3f2e0278fca9fdb17f47f64fb5842e3ed27d3c0391f4d3eae01c8faa9f3308a47cc41ff809a07fa1ccc04f07310e76027839c872f013c1cb4395809e0e521cdc04f07353d060278f4083bf00ec0ef40ad806e02b20e5c55703950dae2aa836a822700e408940c5809203122bbc5530aed02be01b80ae8aeb154c2ba45738aa615ca2b8c5530ae115be2a9856e83bb00ec0ee41e5807607920f0c03b03c1078e01d81e286ef00f41bb50ad807642b2847c5e5211d3ff60268ffc86471bd4191507181b60e8c83840918122172a85fc3990aaa196a85ec65b020242ee2e385c5012e3fc285cc5f70acd42de32886550d6542562a981fd212942d602784a8a0a70f2c21e84229d9319b48294de19bc209cc76450b3a166142c2848baea1672ed42868bcea0f31a2433684c50d6d2b3e2ff85f7159d1af633690788d771aec32786bca1630ee41df836a828705140a186b6a15f19b432d431d8d16167c18e86b4a15b018c00f81e0a157181c22c863aa153181c2ce845d0c69422601c803d09d61232818c68b211120868188820a14f00dc01d90a3214b)) (q (ReplayFast.packedGroup 6 0x5f40d48fc7020d3e5e0778f96a5e30a040ff802501894bbe04180b29abf05ec0b48d5e8ce719cc0f052ed8932324a8dac0d123690c2e09c830aa5d7350c28d8d4ca5d302347f85263a4c6287a973cca10a4a327a925d2b324954b862e392e0a5cb195432c865105c61ae49248112a5974b2c66582db18dd4b8e0658c56a5c309948af8262a5bf186465d52dd862a496296dc65106da122a95ec12b022f03cc08b4b118aa62c345888583161d423695e8d1f075234e2663ccc7211a336a96cc2db228d4b5e31785a0a5ab04ec0998c76a5a7407c39f81069eab17a43288f54a5a300ec01b8264a52b171c32c85570ca2098c12f924d25294b2680f869d25914b3e040809ca2bf155c8af52cd8a0a0dda94ac2e503c14a4e2a9869d25292c5e9498b16a5970b5c16a8c68a5931e1c18652c799620b5c63352c58a6e4682961c0e3010a4b0620080ac998f083c1048cc6a57f00d40198ccca57b0ec41d68d16a0a306fc82852bb82f605a463252b5a56a1c6295cc0d101b230d295bd29114490bc639d82f0a56b1cec0854ceb82f633aa959c01b00be02b2958c2df24b14abe69c85251a854ab61899258a55702140624ceb82fe307a14cc6190531337e66f8cfb040a33aa66fc2130412337a954cd41197a330428c8cba9a833504698851b1a6d3506292851d1a814a9e63b852518e94a963a58118a54732d40b28c9aa54332ec0b28c9ea53f49bc6a9529d8c3233e294dc17d191d476e2e691daa4df154c9375299831a0bea941c11920ba12ea937d26f25064a5e2c1858914554a5658b8b11252715ec58e5241827e4902392c725035149662ab9258a523154c510857d143d4a3e683869d1a7d2f965f28be30b122faa5f2c57d0b062f92946c12d02311e6e3cd874aa517035c8325289808e010c6445287815a008c08952858caa12aa941c553250328d42be8a2ca4ff02f421a527d8aae088c0f042b3856618ea3cbc7970e3d0a661398298908f211c425807aa4f70fec93cc3bd06ed49de10e82f8a4eb050417d505b8caa196482d524d80724932939c6550cb20bea938ccdb18fa0b64685526f8aa649b65178a3d0af628da935c55313aa274c2bd89d0a4d3154c03280630b49499e6a48cc302d605f49278ca718fa01847d55265a4ca30e40bc8c78a4cb05f40c08c1ea4c728842bd8a22a49f35240b5924ea34303a48d050c9a1920a5292fc15100f6089492f526185d60a1a92fc22104c14976074846ea4b705840ae8ff0a4b308840f05257826608248db5255996232ac16c8c66a4a734a46a084991921494610c81fea49f329c6a4817d030231f461e924d81f6492e0438ff0a493154c03b80750b491bb63769012a48f17c433c8fe2a0330eec80c471d8e3a12ea922c71f0f123ea2921c5b70b7a0a2a920c0f90225406610e9018a47f1e6c3e6523d87ae10d2252c4a50cb507760e081dca47719c4851523981ce02aa166c2c70d2a0bea11fc2cd047e0cc291bc1470225474e33091d2a46b178c233923381ca103a918c35d0c660d62917c04b0092067a420c84310823fe60b18ff91fed48b633692108c0b181479f522b8c7a0d4435d5229864201ec2cf86baa44f471440852258baa15f486952238916101424452218e661d5a90fc68b05f518fe820863d8c7e16dc31e481d8aa2207290ec6050dc5486e36390cfa19e1a7a8d5c68d2355436e2f985510b06436a90cc6111e7d485e3f5881ea42b209c3f3861aa427184437550678e36419a908c68b1ed9483e7c989b4a41b162434f520b85aa1572904c5e70a0a1b4a903c7090b2e1fba8f1c66d23c5481641887d90d3d480e7a3902ea40306dc3868360a3a347442ae51ffa3e6270a8fec2bf23f71a5c17d51f989fa3d128fbd1d10d3d47d634f90d70ac947ce33886d18e0a1b428f8c6a123df1f6440151ed8bc23f52368c5030da147ae1be8fed0a1a20cc3dc841ea3c30db41f651df8d2245ea7b4d1df23c2270c32e84fd1ed147a62f885d1088a186a8f3c5e722514796148861ca3bf477c4e051e38dfe428a8f0c6651375477e33089baa3bb1a4417c51db8be219e42c491c11fc50abe12f8265055e02b28ecc3db06ed434e41988310fd21f642ae86a1039a434a8ebc65705c547368e688328fcb1f944005157a2ae20c28eac5890aba474435051d38b12156a8e8c7e5102543b68768818a39f099c13181d9046e00aa8e6c7e70c39472e1b691c989d612128e3c68b062a3efa8e2cf470db1470e7f386d885770aec89f51c19fce186a546ca8d17d546fe16c81d0a37b183c1434717a3721c5a209c5b70b821032205c4130b76102a839c0d920e611328ddc105060e1e243a0519987420d94083919906dd07ae2b181eaa3731d1408b43fd87fa0dda8dbc0d1005e010c07987190e7646ca8dac179014946ce0bc8106a36303d40b281068f97016c02b80530f9612ea8d7c6b1078e169a8d6c7ab0e9d10de081848a886310c421b51ab8c161baa14cc71f0efe0a623cfc5251e691cae1b7879f0e5546a62d491a780ea13728d2c0ef08ed468e03784dca343100423b519f8d221b9a8cec3bb0735466e3278488a23b17ac88e51998f3e1d0a8cbc14f09b9465630c8f3aa32701e403884749fd7173c7f55191874e1c6a8c7c2bf22b5463634a860f03fa15c28c5c5bb0b92097a201c5e907ef19cc36942ff87ee) (ReplayFast.packedGroup 6 0x3a5e30493909c5b1a3c3734da79d2e38b40bc8da6a28701b401e803700ce09fc8a1540d88b2502e1e6840ca81306146b954078c1615baa02c43b0861500e347910aa8031f9c3ef432986521fca9ffc12703394ff634a82f8901b15444064b998afa2e629fdc5c50cb519be258866ea7f318342b753f7858a196a9fac43b0a8919be345866f062a1ae29f9c3b10e354fc6343856ea7df0f2c3f953ed882e15929f5c57923194fa6026804f0aed4f1e2f793c6a7cf3e9421753e5838207fa9f1c5ef0b0619ec2b353e18d1e129a9efc0b50eb206a29eec5830cf61a829d0c2c927410fb621f83eca7b70f5c80053d987ba0f6c162802b03b20b8a892c66f22494f5e33d8564a7ab17cc9e853d38c2a0f5c2e553d1887e186a3f2c7e50c3516d63e985b4a72f0b0c1199396a79f16ec2e48264a79b00ec01b825ca797184c79f53c988ae0f342074fa18bc63e82805c5f320154f1e2c1861ca78b30549e1cbff0afa302a9e0c589181d101e1fc84070b954efe3f3861ea3ab17348ea4d6d82f605fc6b653bd8b9a16248e987e50c394eee07380aea77317d430e53b7809e0e4401553b58b8213a29d9c57b18251fae3f587fea76307f48de51358d2a44d29d7c58317f94eb6131932522414eae0b184e2a1af19ec2f785830ace435c35053a9a3de1a7a800c61520014e9e15885e50c75475e32791d6a1f308cc87c53a583fa1a548c682f90af20c0c35053a3839a4e7a9d0c23903f2072a9cfc5d50cca15729cec3dd00554e6e0fd81caa7330f6c270539783b2072a9cac5cd0b121fa43f391d307ca186a9c9d157248d47362f885cd248e16248e65391846217942e5538f9e8646349c6c3bb072947c68f8861ca71706dc1af531186060d6a97ec133262148a638492289e931b047a4436f87560dba97dc20d25f943761d090dca5e7082497d52958b724a528ddc04725e5436e09a91ba8d071a0c86d50bf809e42fa9bfc3b326fd07be10481ee8f370e943cd53898a2e3f1a99dc12d267546de09691b6a3d717f48f551af845246ba8d4c3c723513e2e0188f8aa6f30ecc9bc5373826a4dca010c3bd004141560259054a6d70c4c9b55301826a4c029a1c0cf26854c2e067930aa61f033c9875011875a40428c3c131230d4b6610192d8a49700dc92552f181c24bc28d9c133236545ae064916a83d708240f551bf841a46fa895c6ff2255432e33d90caa70f088c9c143fd878a0ff2213c3bb084d4c7e0a7931ea633043c8aa52e18a7e4c628a3c203228d474e2e691d2a3db16e4970518f862a463a40ec5f91039095e10f82568bbb173c2ee48178cfe205a407c12b101d1fe601c87f8936321044d847018e0247b2983c085260d4aae06e92aaa1c70ed48714fcb876a3f2a7dac03b1f694db630a80c3051d3d262a88f490db50b16162936ca2470a8c8915045844a41129c2c0e9015d4e0e1e085a6a703010c098871a812308242ac81bf03a5023e07080c5011e02429bfc21526fb04f438d537b8bca18e29bcc13d0d3a12fa9bbc0e726c14dd62e185c908714dce16c810aa6e303a4200916ca6df16dc2e1825e804300f407483ff00f600841bb4f978d1212ba04ac2271f2d024e04a80930b9515ae0768476884f15ac2138396a6db0b0c015523f81c611ba82ac14120a90dbe91f836e87db0f2c1f6536b857e0b8a9b4c5550aa619542539367876e0e5a8d1c487090a19d47d5428d80e6468a142c28d0b860a129add35b08114d7e1a089e2858f0b1c9af536586263efa9b1c65305f54d8604380aaa6bf0c6c17d535da1662fda9adc5eb0156102a9acc6030add4d5e359935586aa1ae29a9c7db1e8e3fb208bc0f3022d4d4633e84b50cbe436a991c3a906ca105c9915181825646029a7c64f09154d3612281e28b271e5c2c9534b87d2061c9a4c07f269107be13c81ee81fb03f47ef53498192027a9a3c5150a1d0bfe17f80aca68b0ee403d534381064c2a9a0c04720cd4cfe1db842907294cf61ef844ca58303a496041ef8ac607ba99dc16503514ce616c92f884cf0f1c99a425d84ba16f41335337808e4b4a8c4d1ad07051e6e1b291890f360dc299ac14f260948fe91f84baa6671014056533181ca02b2997c081013d3f1e0998fc6a65b1a3c909513b845201ea08bc12b2276045a995c07f2653032405a509d82a23eb2378c6f121394c9e3ad81b09f8f03cc7e35325810a03740565323893a0dfa990d0c322d91ef61118f9e8f3311343df87bd0f321cb41b7800d01694c7e1e1853f09b94c760239190802b005400e807aa637004c00d807a85e34184178472b802200241f5872b013d4c661e180ed08dd4c5e089866d1f854376023836521b94c5611485a6a62718342b851b1826646c2044c0890116172a988c03103621d6c3ae873b0e36001c083530f883602d2986c2790165077610b81dca617106405a52d380624b4a984c9e513a20cf4518501186ca158c1c042b38bca0aca281c50320214c1e06e80aaa60b00dc072807aa6070f0c29e8476885b0e841b2837f06de1db43d1442b885610b42e5530181ea0b6408252ff840e0c1a38fc71f25fb1e2418352fb808a0e9c2b1871f03db1dcc0f652f9841a0c1a97bc203037e075297ac4c50cda122a8bec12b01e605c48be513ba276041a979c7a7203e000c1bf427f88ea11bc2f18410811f023c13f80c49f8f))) (q (q (ReplayFast.packedGroup 6 0x12cc0f88b4b2476478c377870316d22db45b386790a12405a2c9cb2f096607c45a588112476478c377870316d22db45b38679096a48345b044b396d623d45b588f116ae44ac5b681f116961a0428488f311de3e1c25884b5096612dc5b48ab123f22d9c80b8833105e20d43f387110e2643ec2c9852aa3f31c2488c45938be2173c30f861b0426035c2c94ab195622daa7c3cb6b11e22d5c8958b6d03e22d2c340850923f2149c558c43b1562207c7c34ab196d623c45ab912b16da07c45a586810a123d1c7f686d9167e17fc9ed8ab0a3f343bc3328b60a2572dac8878b690cbe23c45ab81f1169612d447a92190c0a2cfc5b38507104311042e7852710421b1a47ac8f111ea2d5a478d12b11e21bec5b6512b91e2467c5b64bbb86361a2c35b4a63823e0c6417d48f191e2422c59748f196c207c45a58f93167e279c7f684f328d51bb638890fa854f19e436c41f183e2531c5ab41f191e22dac3768b6d03e2142c1538bbb16d219e436c88330f6223c45b58f61165e279c8138a6321e317a48fc4bbb91e22dac262912a91eb13c44f348f191e2430c59748f191e22db4302947491e307c4153850b11e22da433c90f1220923c634481f10a1610f41e582a7098a129c99d837929751bb634786ed28e907c659f812711e223d40f88fd9200a0e3416582c9299107c6093869711e223d45dd821b03e23f7c16584af071a532601580c11f1e067a5ddc8f511e251347fe81ff05921a5c40a8bbb1ec55136093869701860674a2694c903e612aca65c14f00f60ee41e18430a9933f64802936d071a08f48b3544d8186185407680eb289951d634786e70df651d2a63c4c1102951d65b3945328e953161d680d30276084c810547596ae430c5978b6b0d1e484c59f85d108821b9c153933b1002186c37a8b690b122d8299dc4ed0e223e1e87d8b60854f0a9c5b385f10bea2db4a018ab0854f17b41538ab10bfe3cfc5b642a7a8062db42fe8b3f27b6500c5b685fd167e23d447880c3054e049c0ce933b070e1a5c230807b029e12aa153cf8728062db42fe8b3f054e53140f994749f23030c1eb8f8f071a3e42a62d40316da17f459f80c311e223d411c9375071a3e3a7c3d40316da17f459f80c31f0d4cee25484310786053c230807aa0a3080c82846cd80fe02ca335c66b0d9943b61df803d00920384822475981964cec3ac92eea197432c2be90eca98713dc27185452983051c7d5514387a2450aa5fc625011141be9cf906f21f5000694180010e3952f607992d2a7171c349c554298cb250a28a1d099228515a633f8568a81b178ca06539b85924e6a334c5d90cd144ae345912aa95f1784a574717808a1c5a912c6652449434e33090d2a9771ed420f54b982664b4aa5bd39101c20672a5ac33b067e296a237c3c308dd501e3469406a9670ce454e4b0f8b0615f45875033a066149aa58c06f08dd52be3819128a95b0f7427454ab81863e42a54c7e72949529e2e691ef8b1248348f794a58be6110430d54a38bde186aa50c589146545960419164a2d303cc8b4500b8ba2402aa37c69328dd527e79e85bb1e89527683786c6a93715e421d937aa933110430f5497888a174430f54958be2186a7d1c5530c1e3e8a7c1c50b1f0544563039114a50704c494154898cea121424483752911524e2e893d0a923122424684cf06ed4fbe2ed93eea91f153c2eb948d8d8617fc11787f2a3a7474c906836d09621212906c6612419522e0bf83f295cb11145725489822201eaa43c2312759521633085d70ab945862f29160a90717a48944a55a906295419d89a6a9070ce419f89d4a2c30ac412e936f04be45849d354758c2a51d2a40c0c305421854890547f85564802a3ec2310c120a8c143547b89561a4c7e55479898212a4255864f0d263f2c24554778b062072a3ac0c3051151ce27e84e2a8e311148ed482d811220b27a9c50b1ea551be1c984aea8db142c220852689f31784381907e84b313e4a36425384a609642e545738c0615caa36c4650a914e2e155938aa7eb1a7c30d84b127e904860378120a223154c888546b905643eaa34c5e50c6d450e2f1803d006e50348a154678b9e1b1aa32c2251f6d518e03782b8a8c317c42fe8bb2a8bf012c0248194a1d700f401b8410824304840d99390835b0f2c30d90eb083d06ae0d58051035951760669064a8b708bc38a51f78b1247dc8e94fc19f8216f489454598b061592a2bc679202d42ae15890aaa8ab154c2d08d52a8a71a5c37786e6a7f31a549fc5331810e4cc2a28c34d248d40561559014a89f030c30a944da0021724145544b9f6a0bdaa24c2bf06260be2a23cf3f0b82138238ac60107961c52a22c2ab0509510e061819ca8831a549ac543f8b86098aa1ec1f905f150ee8b3943987b613a2a1bc2a104c14e769cc939d09c150d61ac82b10e1d50ce2f282628ad317dc2b44be38b122f8a922c211248950c611882a127614bc610c92f0a85f03aca16c219057150ae2ee86c6a8531944a13cfb505c52bce5798ae8a2cf0b248b354258b920f6c1ee92d100552bce583843f15e5508e347865aa8431714270541f807600e41744f498bee3d22a0ec2310bca0a8c9d6541b8c0e506622c8638a82f0f440b184ff09cd50562ff8fe2a8273d1c92350838d2a420aa08c21703fd503e87d8a1ea72306740cc808d0189) (ReplayFast.packedGroup 6 0x5f447648f98786411a476c1871b0521ee43d834511ad23961a3834b108d237e441834b131d1bce8b38f708d1b168c3db881c8aeb176c32f8583242a42e2281c59d0b3e01ea22fc57511d2117c281857511d21c1422fd0c311fa1a34480845f0aea23a47c988e088bf117c47c88df00be019420a843f08e21bcc4768f2c8de710fc2ba88e90a661bcc5e08f248de7013c2868fd911c91a3647e845f11f2237c2ba88e900be019434686f311c211c421f86fb11db013c02486f79bd6107478a46f3809e01245ad46f18cbe44aa346c68d03e2117c47c88df0aea23a402f804f009a012403180650de22d6c47046f1882a10fc2388f111d963cb42b186f311d9117e2ba88e908be1bdc480445f91be2d5c024804f0aea23a422f88e10de20124027845f11c21c34604cf2d1e3610646f84b578092013c2ba88e908be238429e85310dee24045ab8f39178313cc4284b578aea23a4378c50d098223922bac5750de22402476c5a91e5515d65ab88fd0a2201840328c0911ca137428488ed21ea1a9446f851100be013c026804900ca1bf435588f908ee15d4222843103e23c441be88e091db14440328061181213744728b5711fa013c026804924761bf435286ab11f215d42f888f111da07c4419857b0b9a2f043f388e1280a186a604c69714fd2d5e027804b200e1bc4480851100c2019425888e509ba1a0428490c311be13b460488e107ae2d5a604d3531ea51bc6288805f009e0124032868d0de207c447c8b5b11c211d42208c0911ca141c1be8f1096b70f5c5ad46f180c2019437884dd18131a3c53f4b5791d2017c027804d0092019446f84ed16ae10cc21d84770a4e42843ed920303e12d5e2f686070db22d5c47c43cd8c0e013c02483cd20492fd61e591ea854f17f41534bdb8baa40bc2bd94a910652f064748061009e013403288e509ba3fb435586fd0d4a20cc2ba88f90fce07c42e6933a8d1b182c34693e897370ee41e1842e96df181c1eb842e963b4e647c784e28b2f165c9f847bd80761ef2568c7090fdd29fe025804f095d10967fa84f7201a130480785bb0b8a109453f84869527430c59844258982422c9208fab298612a4037842494ff1304271908b23b201dc1da8fab299e122251ec6970592196a4bfc4c5102925f60bc807f27bd10961db8fbb08e210942e54837809e4d12371c5c90b7a43aa201c40316de25fc4be8ff888e717a43694403906e100c51e8a7f173613bc27e8a7f17361b8c60b84030a223d8c2398bc094ff3d8441bcc15068628f23c6c70f1e691b8e8098a3d06762c722bbcfcb0951100e51284f7080515c60f382f68807430ca638f6317b62e6c2018a3d0dc6305c5e0850d21ea30542798f388807138c9cc86e3182e25fc4be81631f1e05845b78a3d22ce100c1a68ad10e0a07e411c936d0aee30548028bc118120e745ed850d06fa3c6427990c31735100e9cc897d12fe05847c7816316de459c51e81550dc6305c2b8840315a208e42bb81f926da4014604839d17822f6c1be850d1de915de0fd90050aed100e7e482bd06860cfc58e8c1508062a4a2bbd38f29ca46322b8c97d12fe496c3718c170f1a20dc36d8c090d2a07ec2b8900f200a0c045ed8a7f1fda50545e093d315a115c60fd86950b6e16f42bb857122ee4e6a371c6fb09c217043714b5b8c2210e253fcc170d02049c5ed4a25944a3d3c5ad8bf5067e29fa888c14b1f56138a40dc81b222213a41ee943a902f1b6c7f9881697eb52ac8788bf4a7ef0edc1cc45af8cea17141ee93f687eb4fec27443d987b2030421c43ef87ea16bc1f754f98aa6169aa55cf4f29562d6aa7bc31305420d6aa7ac6ef233d509e37794830d2219d41899427289153ce2758f62a9e30c4c1ad538d8aee15c41b4938ca07308c481c54ef8446077aa76d24105f53fde1608ff6a9d70f6c1b550398c2640e2a74c0870055539e0cc808d0339539634a860d27d207f406193db226a0a1408f8094a3bf19d401d803905cd2db615f8b6ca02719d479f85bf23bd1bde34886f72025538e0229050a9c315f440e54df8a9e516c3ff93d0a9bb19f41be85f923e940ae33e902aa7a317cc9e854db87760e5a891c5e52245516e361945aa9b3070c121546f8a0e283a7d7cfaf1f410e4e306839328de064c21c50018e1a18d240dc8151fb20ee440d4b6796ce18727ebcfd7200147d62be91f4a7a316249e846ed89d61bb2a6bc34d23993d7e0b18f5ea9ab535429e853f1d31535679685411d0d534e32e865327495346189835ca99f193c25354cd827206c480ed01d060d532633c945722924832a5dc68114311b761a686dca9570d0c512547585220a2aa35c5f10db94fb69f6861aa76b1bec373533b8af6529290bd3b51e7d478e37d86e4a2ef0eec8bb5157808e01142b4513b871a12ba895c67b0b9e160c90d4f878b9e4f8c90b86c698070ec438f4b6d86263f7a5b5c34d04f52da633c915728ad2d9e06d92448f2f160c2bd8c028b2b1e5c2ca4b61a8ae2d5e2228f8096971bec8cf4b3f885e2cbe1dc8398956317c48e0901693cf0ac4a1948f5a26e4602259c3c5227507c625981f123e62d5a479c3d7295507c60f88b3f0966164e1eb8f3c83e312cc27e8593087a07c45a58507082a0f7c28884b31e7a16ec7bd89e709de3c94381846c91e31424477c681202d164e2c98f47165e)) (q (ReplayFast.packedGroup 6 0x194478c821d0d56408c895434f8a82195432c834f0ace162c11382f91f7650a22c5c5410aa6168400086550cb20be478c821d1ffa1bfc355870b0b4a2fdc1e28c0d2551159e2a085530b42000432a8659164e1bfc78c82f8869f150400086550cb2154c2ab86510ace2c9c171858b03b60d3c15081ff05f10d3e00085c71eba2de42a0905b252a0d3a2c5c5410cb219542c545678b8e3d742a086550cb23d542b3858ba8520be22b3cf5515c652d44ed454180020a7c2dc85530ca20c6c18992590b4237c466d8541164e3d5452d86cf04960d4c67d45418aa60c6c2d0829f1be20c4c92c8cdb0002171c2dc86511eba45142a085670d9e0d4c7d38d1319f6329c125832b14d5159e60381cf153915062e385b91eaa09944c98b79249a0d3e689832b194d02fe16c90da8003000458985410ace15e493991d9017e0d3c38586ab0b1603e493b8651090a13ac87d88270fd24e7c0e692e48b17341432c865105ca31dc93e8b0b05b2335a1a7cb130ace150432c834e817f159c2a08b130cb202fc355834f9e3240c205fc29f1626159c939854120b6000432c85532062048c688821d1ffa1694134806d078a0d3c7f88d310f1e01f405f84490e6602cc62c45678a822c4c14f856716b645dc4bc8039053e2c4c2a0856716b619443f7870b1f9e1a6482d80010caa19642a9857b0b1616344bb897b17de13c487d882905f61c4c07c847d1fe2341c8658139034a0c3a4bccb130caa196417d829f162615042b38b5b22ee0a7c58985410ace2d6c32887ef0e161a6482d80010aa615ec2c5858d12ee25ec5f7897909e243ec414871302463fc486581a3034a0c3c637816502f232640438c2ca19716fc2e285530a5e10ec2208bbf2113030421a4b5b8aa628ec2bd8a328acf19447e7905b0caa19642b38b5b05ca276c9388ecb85d60be25adc8830aae155423e8f8f2059159e3288fcf20b6195432c856719860bec5ad8c7d007211f49274b5b8aae15540b28179194e30f404380ff006e00aa2b3c6510fde3f3c82d86550b8e19641ab8f5d05f20d2c1a18ecb14d51506589905b00021b1414f85530b4237c48e58d430ace354c32885410a66330c6a49089249d159e362829f1be2472c28880010aa616846a18b131a16291451d8a3328aa17bc2b385410a7a2d6c1038cc31a720364a664b1380021b1414f855306360c4c2d08df12396350c5898b5b13b52c4e6f88b131986354c29981831a912c4e1aa8d5280031b1414f855309624494000836d16260c0c18d83130b42472c865803d0aaa444c03981bb06ee140493351138b8a444c63e84831f4e139a889c6510206444c2808488a197173c2a98a45147628cc32f90caa22705bc653916d030a30f2589c0010962195432c865120b64944889800106da12c489286c5053e154c2ab85550ca216848e592df09122c4c280923b03c14b7e32a865929d92c4e2e7865124e2122458984eb0cca4a76a4e855aa2270004258911324ef416c32a86590ca249467e79249208e49dc81151138cb2194488982e4a47701e41bb51138002120c36284b1224a472c28885530b42342c168905b007a0a7c88981b71985444e2e78553249e28ec51985ef2226186c30e80d904225332000c4b1224a0a7c2e786590ca2000418991d90cca121427586c7104e1fa42ae81cd05c548561899272a40717bc2f98bbea3b328cc8bbc5c706863d745b2400189624494362865122ee00048e5831b225649ca8e5c70f28a945de25886550cb2194492c82eb05fa44ae920848aa24b0a7c32885791f9e37c2000c5c70b72154c892870b0b42336c00083531eba33ec12f824b20d5000668f83ab19b6144425886511a1604f41068485091614dc29d92411a7235346618c9301b2010c24a8000a24b12c432a8651224a1adca2a512586365152889c8010e22200c3e986510cca43ec8e5855aa1d7037403d50d9a53a352267eccdd19fa093461f50a1843a3ff2823c553204b01cc03885a49e6b154c2aa94da9deb19947f54df18aa637c42c4857b182137c62a993af1809305e30c8cfc982b087c0ef4c0d8b7e171c79a92729803330c96f8cae9783098c0ef4b21877e122254bc00923650a7e2e385b90aae30547ae8b731dea37c414f83170626411c0f08bc0853f0a7c5908339067a2a5c7aa8c18853f0d8c6008553181a0a7c2be84030dfe305a14fc2d11986342c67d81390422035c7d487870efa0a7c19f8a409be340942e38f5d16e619642ab8651054a0a840ef8a97208e0b8c6f850258b8e3d745b985530caa19642ab9025152e411c92882f8a08f0c4c6f850258b8e3d745b986551eaa0ab460c8ffd28920cf45904ef58b8e3d745b98c150caa19642a985a106363bd417c8359043a3eee1508ffc9ee31adc1e390769e7303fc97445678cf619842be90d90acd3cd60c8828a9e3319542a986510b42087435b8f11878e169277ac557152e53bc8928df186722c8260ac1a1182a37c2765c14f0b8e16e41318e7d09aa4c126f8c5c71eba2dcc32a8659182e3d5454b833905f250a45904c17a226306260acc010aa630342e385b906360c4c2d0840324b22c842be8cdb1986073c1a88bc184be2a5a5adc347067a26b47bf89ee96af0f0c23a4b258b8e3d7258dc3c529f124065928b130afa2c6a47eca45146615f451d48ed91da38240c08d6e91db) (ReplayFast.packedGroup 6 0x185c14d43bb8e8e3c641dd4fc5990e154c2aa839f1f762fbc58d8d1f074e34541cc848f101d2c6e11486b116352fbe1cf86550cb2154c3288d19074a4a145f74fbb8aa6345c1d7908d1a321ac498a476f8aa6185c30c8d1f0d5a16821ddcce10ede0eec68f82091f7607a40df92ad19993eee6868d2104e20d4c67843bb9a3a343432a85bf1a4233842e285c70aa61ab47cc931525ae345c1dd83c719e20a1c68a842f094e34641388493082e2b0a7b8c6550cb20c027b2c48f0aa6155424a849d1a322cbc68a4f1985de4af46434ecb808a082438c4df1808a010c67082ef190d34fe1ab8d209a2715f468f4987873e261c1d38d11861e3452684c6590ca20b948af4ced8d32154c96b8d20989b021491c4c11844e18bc2d24c078b6609140bf809c980b01fc2a98555261e4ca468b8415083a4d9c68a4befa17e34525f4c0cb01ae31325edc6550ca23c6435a4bd58afa15ec2014ba18a162f6a5ccc6550aa619447b886b4972300e42ab8555011a03ec0154b7996ca2c9c571834313b52d965b2834906762de25b2ca4712030cf44f7430992020c225adc02113592c4e6608c7b187646dc6484b0b8b723f5254dc9911a4526364c68cb695232a441d983b11a612a468a78d429327155493d49919a72158c672498d995a158c661497b92f6354a4c5c4171a99261e1d683b31a3125ee67685631a5925e66a98d210ab23372405c6ad045219542a98651219a202c2c2497780422a744d6834314d500860108b79069627ba010c341067e291a000c651000240a40104967a63602aa14fc29f02f2059c6324963844e53e22d9c55718290ace2e285b90aaa4b3420783768043008400085c7062649642d98f5d120200841898b2724b200042e385b31eba0aca480c90120d516ce2e385b90b6524061a3834115c51e3e2a982292705162e91183768b0b16fc2dc86390d5a18ea2c0c4eb20dd159e84788a489733094657824d1955128e10e81fe853f425c63340218002160414f80210b8e19642dc865105c63d7412f8309964e0acea598b78853f008432a85c70cb216e432882fb05c6097c92092cb14b60d2c4ed41438f420dfa010c6550cb23b2c00085571202196432882e5028600ec82d829f0002185c2df85c70b72159c68586370c7233ec386858b042204fc07c8ff10b0a00844c6899117ee306c159824504c6128c1848085073e350c62f84b928b90ace32a86590565008682d86590ca20b942dc80010b7e162c09f8639039a195483782b30b8e16e40ed8263061200844bb4585a3b2301a2b3c6590ca2416c32a855729de088c94a83f485673ed417c41438002195432881430e121ada0a1c56700021944568803b20b619542df85570ca216742cf94ef0d560acc03d814324e5159e01d905b000219442bf856701da053c2818ad08aff195432886b90c5a1ada2b3c0010ca22b44384863106c50c261e186590ca20b940a584a2853f0004328857915a20a7a14bccb1195e0c247e28296894700ec2e385b904c6076c074807a87f70ffc1bb434f9a4e148c691430f8aa615542518398853f0d3c2bc80010b7e16e43c786390c6e0a7c1e1853d0acd0a7e2bc85b9000216fc3c78639053e0c3c602865f0aa62ff432a83fb08d20edc22e846317d22ee45c890c1104e1ee42d184a717a90fee1fd85790b7200042df878f0c6e18e41878c0512ca0d3c3868be90afe1a7425a8bd5250a4154658851b1a1115fe00085790b7216fc31c8cf70afe25e44b4457f8aa62ff42c3858512ce258c00086170caa1964094897b197a035c86282690afd25ee32a865924e925e6682855317fa161c2c2896712c6000430b80c701da03a42338cbd186e2e4409c928b013640821fdc78f061e0d3c14f80010af216e42df86370e1a01e46028567000215e42dc85bf0c6e1c345f480790c7215544bc837707f64a3c2788a3292f3194424580750caa196432882fb05f203e410b936b02251e3e1a7878e9203087c15881de861f0d3c187878f8002160632a8659056a0aac2bfcffd05f10c3e1a7829f0af200042df85b90c7218dc386830f0786159e32a86591fbe298c26e430f800215e42dc85bf0c6e1c3431c85550ace0ef41bb83fb07fe0c3c2be928f0aa61e3c5f7430f8aa630444c3898b295616042bf830f0f1f13c447e430f9a0e30e469f8cf9027a034c18745678ace194486a4567800215e42dc85bf0c7210ec2ea905b0aa6155c2aa865112f2122c2428567120200e4275878f00f2117487d931903be209c8e787b101320fcc1e58bc70afa2efa4bccb991741240682d85530ca2122c01c85670b1603e409f878f11fa24041a5897892033fc42dc8555239e029c7b2478fa482162e8b1921505d5159e328848b0caa19649b594ec869f0a7c2c5878f069e16e42e385530aae0c5c18981e11202097c2b34979953615f454849778ca247223c7c57900021944568829f0aa6171c18989011eba0cf45b2458d8962122a2c5c29f0002154c1a78313056224042b383471515159e2b3857d068e2a422b3c347153515062808376869f15e4000865115a10a7e00086510af2301c2a98c130afa2b4460d40018aa6194414f8001069e15e46f887ef0dfe4ecc603434f8a82159c1a782d10caa196417d82f905d649049384567869e150432a865905f20b442a09273208e49242a985a120b6)))) (q (q (q (ReplayFast.packedGroup 6 0x10049c240078b8a001c2704103861e1212003cd1d000e31c408181a90a1e03ec23e93710ebe34646188c510a3600bc02080c9196a34843bf923706ae33fc0c682d119e204f45f792448a1f195432c865107e906a668e8103035234643a2800718e2195432c865107ea4dc4618875f0a1e31423afc04917211d16247849306163452287cd1d0aa615542879369174a0e7420e8d148a1f347420a8c0522de143a185c5530aaa4fda0d4c00708fa31c2081c1031a2e34740038c710a3206a2081c00718e20c2c65a81470caa040c64d8fab031a4d92081c00718e2345c68e803902aa11f468c875f02061f2439687450f02321c02580f90efa3fc4042807d261e31423c0c0f71eca04623bec039009603e40c890ba8ebf04c409e8c8719fe001c638830d86264902185c00718e20c2c09d81a88617345c06c800718e206bc3ae9063020606a623e8d188207345c68e800718e20ebc25d8f65020603e464341039a3a001c63880390b7e17142a98555091e3d942498c871a2a012c1ce90891fe1003e06c800718e211f468c813b075e06bc3ae878520c6040c168800f19fe37c49588ccd257e1c6c25f84bb0406083c34c849319c2347c80c8d148207001c6389241190e3d9425d400f82760c1c10a82111a3e33c4676830a800f06a467f8135001e001c0818cf1061a30c4603875f196a4a8c06b817d1a364dc468b8d1d0a3a40740d7475f9a1a301c0818cf1035233fc09a86550cb20bec7d4898703221e0464d8c510e5a033413a92ee861b06a4007800702da326c0bc898719690a666068ffc83ab3eec65a41039a7e003c003817b1969003e0d48cff020608441068cf11a123332003c1a924e61d7c68b81a919fe04d408180310cb2154c328804b1a221df43c3873f189a001c62880410e321d9414c8ccd05ce0b649808105193603c400781d103aa3f54618824d19e2274c1868ced1a253f562ab8555006e53a214cc75f1a2e31340188d11035233fc09a800718a2010438c90610efa1cfc02581030b7e171c2dc85570aaa00ec6848cf105320b4408280f1001203d40158c9b010e30c404e824529de3ed468f863919c20a2430c8273137d0a660d481031a1233c40208cff026a00c42ab82eb24fa078c6708d1f048a0a62003c77d0e7e012c0d48cff026a001c666803b1e72326c07a82d70209001e3be873f1faa33c43af8d17189a344402581a919fe04d401882d92602041464d8007001e3ce438c80370eca30c412681d09fab06a467f81031a12333498081931935313606d80d919e234fc65a477d8ebe345c3b4877d01b6033c6268cf118a233847e2c2191e330a047fe477d80621d7c68b8d11035233fc09a901f008a338400381a919fe1df41758ccd05b22122688c39f075e0e8c6888d188efb0b4486d475f8ebe326c07a81a919fe04d460381050e821e243be8306980f06a416b8cfe8ebf1d7c65a81a9130f195432c92988ebf06a467f813502061d7c06b80d1019633c46188c511a1200dc0248f39259634746438f6522d11df62a98201042a084468f8cf10c620f142d2475f835233fc09a81a7035233fc3ae875f0efa092c6668c0705a2261a603c1a919fe040c6848cf1042204d401885530aae155493e81e305d6078468f824519c201e498e82951a2a09cc1cb842918a1261e0d48cff0206092c6668d0919e208443ae8785026a0c1a1ddc8130d3d092e3ae8785026a4ce20d4c55303520eec678877f196a04cc1258c070eba261c68f8f991a41301e06b81a6930f0eec67882130efe32d406b81331be200c43a4871b130e3f123b7c21326390eee1dd906b0497092c0d4817902fa30c49b88d1a8777092c1dd873b0aae1dbc6188037010e095c66682db06a232d4099810501e203cc7f8804b190d1dbe1dd90610ede301c628807f013a09142d982511999301e3b7909707763f546668351196a04cc12882f08edf0344835424b8ede32d41dd90611936092c618816d180e0d446784c0781a6301c967424b99363c641a88cf1049603d41dd873b02de041484bc2d105b64964666424b829a06a4074803707761d9409b812b1a32321c1e18fad20aa33841108ccd04964b6278cccb50edf326c1dd829b8e7646c20d4c3bb0eca00c468b8f190536338462681a919e21dfc65a81331a1a08140228271218a1dbc6904fbb8a763482603c557048a09348ae8ccc835341ac7dd8c51212e30c403f83bb0eca0a6c6708c4d008a3c6468b9061006204cc6038179199a4d24101871b0eba1cc405a843d0351425e2ab8257199a0a6c67083bb0eca1cec16d92d9048a48e40438c9b01ea05bc082813320d70d4465a4fbb87761d9414d8ce1189a1cec0248fd5199a0d4465a81331f7600dc0428ff101e20b6c0bd81049f770a6c67083bb0eca31347ea8ccd1f7630c27eac049044a0eec8308557007649640ef825705a20914618818505e24b3c0958c9b1e72321a7ddc25125b1313668b855701b6033c06a8cf118a230c412b8c4d199a091496c429b9e32345c10d8ffd0536036c0678cf10502314278cc39f1f750a6e14d82ef190e04ac6f88031203e1d2c95e477f86aa348214dc21b1ffa09a42ab8f190e9a1d2c3bf8733053633c41408c510d9a02e461884150832095c68a8ccd1e6a083c68f429b84363ff413485530aae082c1098ccd1a3e4b740ef85a1048a) (ReplayFast.packedGroup 6 0xddc1e686550ca21cbc00a86b69017305c6a946d3800e07bc39a8651132612241fd8c610ebe352c61f817519510f362e285b901da48ca080c5570aaa04020f7c0070e6a07ba159c4291f9504060248085005619640c8818f020107be00382b303de155432883cd13260f041bb8cb307f603b432a85c70b72154c00a86b70b424e1c22c826119fa267200ac55507820ddc114878f063e00521e6c55507820ddc01e86550aa6194439786b7219a202c1e6885a83df07bc36949638aa62c5c588488b8b7216fc31a90b71aa631c42a0c78114490cc61da854085670cc41598c610c6f0ef44c98651091215541bb875f1fdd0ace198803d082a0ef44c983fb08fe03b429f84750566053c31b8503009601246218117188118de1988553082a3f2c32a931f12c63182159c5bf0b7218dc0a7888b056641024b1c191095d0cc601e85c50cb216e42ab8555066211fc23c8b21081e318402480850322063c8a5473588f211fc8618b20866319542a9865106621b4c39786b7219a0d442c2472f8b7e16e42a985a112c618ea369c5bf0b721cd2198c553082a3f2c1e086d31a72262c69540b7866202da369c6550ca232349ab926e8663001c0f7833088bf13ec1bb43318aa610547e5872e8567018c2e386590b72155c32886d30662117c17281e123da4b2c159488b8b7e16e458d835506a218da159c88b068223620f7c0071326508205bcba7000e02dc0f78cb70566154c7e580b1175716fc2e284348567155465b83b506ee0f7c1fd916b184907be003855503de0ef41fd837707be0acc8b58c32856715541de83770aa63f2c22c8fa507be0fec0588c4d031a45ac94284c50b4249bc61e41ef8162001c0f780b10b7e17142198a050b8a16fc05884330aaa001c5d683c106ee333415984fb17550ace00383c10aa6169442d855506ee15e42e29023260a48d415984eb1a19333605885bf0b8e089c10e8cf319c60a2413989b4975b02c42df85c50b72154c0f784331a56281c502857b0afa282450587090c691cd631a90b7253d07be2df85c50aa62eb205bcba70162001c2df85c50aa60de467081ef199a02dc2198d39140e28142bd8c8d141102de2aa83bd06ee0f7c8b583fb008202c461e83a719da30ac0668213016e06341fd8c210e6a307c678c12b29791cd61fd8c2106f216fc2e2847f186e4a1424c8439140102de06683bd07f600f461180b71842454c398873d0e9233c205bcc230106084c06683a701da0104058804b20aa050485d80f101f2307c9698135185a3eb41108c29184e09cc0df80b703d61dcc39a4ced87f60d5c61f4ccd86f20f0467680c9019a33341fd8cb3185533b62aa83c106ee0f7c1bc8ced0e4e1cc49a48ccd07f632cc61580b904d209cc8508c28999b15541e08377016216fc2e28ccc99db15541e0837707be0de402080b10b7e17148b58ced199b10cc61a84051756216c9828227043a333467a827319c933b61fd8ced0c5a30fa678d18101ee307c8c38cf099db1cf41e085530b4a43341008223185a309c019937319da307c678c47f186d33362aa83c106ee16fc2e285c7086630d4202885b175626d466693049967154c6594ced874a4df20f7c5530aaa32ec1de899307f60ddc61283df005e01fc064809f0e4e1c8c39680b704d207bc8508cad04e632bc659c63120ed07be39e804119860e9c0f78cbd08fe319c8c08c81196632c409a82150e3532ce1778cad04f232ca0f7c3a70ee2010432884b126fe122465892b11956083c9c08c8105de32cc0f78cac99c30de45d380b10b7e171421d843319c233b40038cbf08f20de42aa8a0519fe33c42bc83c1259a34366438a0c99ff32f41bc8655190212b424c8a0099e3154c5038a050caa1944661898d0afa282c17786b899db001c67694210b8a30c42744ced800e2e9c2e283790b7e02c421d84330a1e33b423c8655094e06346288a0099db17142dc840f17222c862aa865116420dda670c4eb2841333610e8288996b354c60b8d3c9617124c28c8b0a993712649414c8d8b7e16e431c83570c692eae01e855500ee01d4030806f029e2eac1bb4c4d8b8e171404b803d0caa19642a985570ca2013c7d290bb024a3e1423f90bc975b10d47e54ba7974e143a5d5d489002b19441ba8489028e00540894ba98ca212221fdc555077a0fea5d3cc4d0b8a138405880070b7e17142a98993086a3f2c5d3872f8e5e34dc20c8d28974f001c23c85531f961954253818d18a2264c5d38ba9161631c4646857b175a2eaa646c00708f219542a98fcb094e2e9c4c984eb0aaa32341e092cd175e321e3328c86991b353469c85191a852eb62a98ba9174e13ac3848bad0cc215f46438703175d321e2ea929c98e334f46a885191a892c2e5d2853b161631c2628cc5124a531c62e38659175e0d0c1988b3898a33144249849519113146692849d191931365f2800718ce50846188185184930c62aa8087080a43fc9994c0d809603fc7ea4c078aaa0ef44c98377197e0ffc0c38c24980b1aac2d04bef8aaa19441e0858a97cb001c5c8c5c509061382397c41b083a348a003c5c5000e13820eac72f0139003e9108158800f001c0ea8007001e2e4468b400f800e14440078d1c972314dc69047878caa012c02784ac8f0b012488647818aa62f923bfc0f91fe11df616892408e8b195432c911a8353)) (q (ReplayFast.packedGroup 6 0xf042aa8377014200f42e285b9014604340e884790202103a0e8c007002a0284051810d078215541bb865109f61222086c0df00920f04092855506ee17142e385b9028e120c811840f260e088c12f40a38142005400383c10252195432c85530c5a169410e819105f9028600a80b7000e194462380a30782043409281290142264c1e6848882531ab43c741258aa63042050c007002a02dc623810d18ce32c409a8cbb0062155405183c106ee0f7c2bc85530ca232bc06d8211024a53e42d286990d561bf430b8cbd17de12241d78c2503de13ac0948cab24fa0b440e88cad008a1c64830873b0142002408441d1996232bc10890a104d20a5a094c5c70cb216e432881cd05b20b9c1308a59190e294a092ccb11976319c09a855507820ddc024803d0b8a16e42ab821d044632b46559255024a32f423c840f010a00ac078810925f61d02092c045195e036c633803109620ebc5f781ef20a104362aa80a307820ddc024803d0b8a16e42ab847f090632f40928cbb081e0ebc06e8085005603c407c810d021e3204811927d0262080410e8227195632b4657803301b61c5a092c5550146120c65f875f192e11fc65e83c106ee0f7c2a983fb0c5a0acc7cc8cb3184a169465b8cb1195e07bc0ba8201008e0e9409e86d28147012409283bd01c6028c094946507f630944c98cbf0ebe325c0ba847f197a154c15980a31f8a263466186550ca232c435c869d146d04a61278125014618cc66189930cb219446338489180e43b492a82e724d5028e1de80e307f6264c1278cab0ca212e40948c670912301c0514129932617143af84e6824b330c1278cab041e00cc024803d19760ec4092847f197a04a46578c01162e036c0e887672702320407c8ff1010a12e41778cad0efa451a0e8c0db0f7e120c65f847f197a147c22a83df07d24c946124129824a32ec024803d0aae155409480d5184a021401580f906a649ca094c24f19563f1465680e1024a11fc65e875f198632ec1d8820f0066012401e85570aaa04a46128085005603c407c8c8102621c5a094ccad008a11fc65e8cc319760ec4655820f006604a480f87cd03a232c424193790a3e32fa0e8ccc3195632b40198129037e08947db83b525e632da094c47f197a04f465882251f6e0ed44c68375192e154c2418cbf07d205d44fb4125998632ec1d88c67024a309406a812903a204d409b8cb121da32f20e8c24f19563f1465680451986083c019803d0e321cec0e89173192d07467e28cad0092155c2aa808d1e7200ac64080f10e2d04a665d8125184a03546338cc30762093c655820f0066012401e85bf0b8e16e46578c010c7212e4130889f02523ce4640812b20c904a6612829f134d04966338cbb009200f42df85b90aae155406e8085005603c40928135025604dc6588c81197a3ce41df847921da325c1bb8cbf195e300431c8595025214546604125809215542ab803d010a00ac07880dd18ce32ec661824f1956083c328858b01b632bc7e28cad037e049413483011e72325c2ca872f020a1ce439f87210ed207ac0e88cb7048a0ed4187922322711cbe1a992548b2b05c49998cbe86033f147b841259f8a01242aa8557007a021401586550cb24aac18085bf0b8a154c09293e68b174c94661824f1956083c0198cbb0762162c38d87bf0e321cec02485550aae00f4042802b01e2319c2df85b90aa60f7c2028cbf17524b4c0849255260e1abc8768f5510b6300431c93c309e211522c5c5550ca2011c0218cb719020ed4187858a849f330c024803d0b7e17142dc85530aae15541278cbb07621cbc6588215131632fc5858c671a122c840188135195e300431c840f01b60374042802b01e22c5c65e85950d320624969896d17aa25622cac3bf197632bc06d8c0119860ec401e855310b6131426b8fa500f632dc10b8047131a165258bccb11986195432884b10d3a1ae442d4b0b931632fc3978cb11986093c65d86550b8a16e42ab865108fe32f435c869d10b6095c612840f03160fa44fd498b99861cbc658824f0caa194423c8cbd0d721a7442d888b8906342242dc5bf0b72300431c84028e5f330c1278cbb0aae088492c92b103be0b446338637197a04dc5d4872f0e6b1014992472f806209141d885c70b72309413180d5030a0bc47658f19195918de024803d0b8a16e42aa83bf08f205441bb90eb081d093e024803d0aaa0ef44c980e306ee093c110925900f60544a44424f87f6309431b82450b66093c6574637996208542a982b3196e0e9c0238555077a0ddc1ef83fb184a18dc23f8c671a12301c09a8caf0da7034c7cd4015816e005466240a388fe319c2aa837707be309401e86d30e7e1ca43b480a50146034c0058caf237e43b465846d398ce01242e385b90aa646049b98c8119620c3c0a2925f1f5a26344d243cd87f60ef465981ef184a32bc069855506ee0f7c23f8b1b18ce32c46038135014a1c9c39e810b05a249f492a41ef8aae0914a7784b882530f7c65d8cc30762154c06d84550f7e1cf40839181025204d4640807b19620c3c10d898d1469005600386550b7e16e42a986510e6a1b4c00a81ef07821cbc35b90cd06a218ea0f7c7351115005600381ef0da6005439a85bf000e19542e285550a020ddc1da84a7085e34b469e8d451aa2105c58540158e6a150c44583c10aaa) (ReplayFast.packedGroup 6 0x14c00a8007198e093c66d826904160bbc67d8c931f8a4af462f874b0eb21ccc65386cd186230f202ecd43041e335a001c0072842120c0018c77002a4b5414b805d0702001ca1089931a6203645488165194202846188c368143000c00a80072842264c96a8c771a62036402e80311a86349498e875d0e721ab202ec739002a001ca108993000634c406c829706062a442a985551f960ed420a8377090614041ef840525aa31dc2268c37070a05e43df88690e35000e00394211326005425c80150006149414b80072842264c5488331070204ec2aa80a100621c6402e90610e761eac229837700e618b40b292e7092e45b461a44979a4646cc8db801119160e0c1778a9a88a7001ca108993002a14941ef8405186a05e414dca97013d028600a8003000e50844c98483254d000e14b80072842264c548833107020a6c00a813b0606000c1ef84830142114c1c2871d092e31cc2498c7a892f0e0409d8303070a413c38e849702f230cc2498c3a892f1a642df85b924de40049484453a842001c4c98a91052e0cc42aa800307be120c050871706ee01cc1c0829b002a04ec18185bf0b8a30c499280ad086601f4229803102ca1c6c64e8c450e624c2a229c13b18e63194620841926861cc439b90630e361f0c25d84bf0066247422984970d36475238bc381002a04ec00389930c5a31d4018871c8143001c4c9801503de4c9495c4003800e50844c9801509725084003899315220a6c198800301421c5c2418c728e2f264c2418c75082e31ea050d421000e264c548829705360cc41c08015027600c402e871b0f861d7438b872f080a1c74827862d0d32115430b858301411cbe0038993186a115430c8c3f06a630aa38bc0150d5b05e40d8458782ce4cba1c2c031006600bc3568c1e87030b9417792888007005409d8007132600f41c287170c5a11343df87c30e7a418c25f85870006120c63980312362017464e804125123ce462940038f4a4c7400183810afa250428089088c5b001c4c9862d1a4505960b2883a8e2f001c4c980150973031c0f792b9010a4cca1c2c13b09761f243d084b901b2035c0f78d2319ea0e147e28990897312ec3e684b92376348a198c0072842264c00a85530aaa3f2c1da8fa5082a0ddc247848307be10142808739257204ec25d84b90fa230d463a802f02f221a402e429b802a04ec00394211326154c2aa8d39255e036414d8fcb076a3e9420a8377091e0f7c25c429b802a04ec003942113264abc14d8c3d0e5e34e406c8a911a56011c0179066853734ac0238015000e50844c98d3901b24abc09d8a91090631f40188716852f001ca108993152200542aa82970e8a0cc414d8d431a7230f495780d90906101463e837700620ed469580470e2f1c7438c80a30e7630348d88ca68537001ca1087450662005414b899315221554241829b1a0a340c6168c6f0a4a0364202803106ee0ed468080470e3a1c6424c873b190a46c46068c988537001ca10899309061c5c3a283310caa194435c8015052e2a4414d80410efe1df42928c350e6a315a14dd421000e120c4c98015107234c463b8c3701b230c43b3871905364b9a41cd421000e120c4c9801503421a7441c8525254e30d42028c31264a4a8497381ef107703d49694839a842001c2418993002a1d9c51280d903de14049928c348e2f195432886b90b7e16e42a98031021a31dc684869d0c721c5a3bfc00728421d1419886550ca21ae44c985bf0b72154c020877d0d3a28944af897320022f523becc370e6a31623b3d421002a001c38c805d0e761f449bc8c77186e46c46188ca08e8b1d141098215041e33bc4458cca8e8b342c108820d19f6222c66d43318e72005406880072842264c54883310e5e120c97e8c7c8e5f00540038179090631f2198d421002a001c198872f02f2120c637472f800e50844c983310e720054068802f0caa194435c829715221d149a08d0086631ce400a86550ca21ae414b80072842264c548872f0662120c63b4331802a034401780070aaa1a7451283310906413c0238c728e5f1ce400a80d1005e195432886b9052e001ca108993152205e43a2872f0d3a21d4833472f8e5e34923a2c555076a0ddc28092b68e730054003942113263502397c215002a05e4068802f0aae011c98e87190e4e1cec8d9810b26e600241688cd7269a0272391c0f5266d1c5e4b78bd512b51bf62dc855308b24f24931400b801607a2369d34904e61c8c39686cc843716fc2e385530aae086c0ff8fad01de4392356cc27256230b2316c4931a6d16562ca8ca302ca31e22cac16b02fa31922c7cd3502fa31d22c3c03f0b1e15f42c3883900b9163e01f855312aa20ec2c7805c8b17012c3bf44b9875e113482584ba879b4934273437581ae034461542e5808e0114671429f87d24d2214bc13b02723412127c2011ffa331a0f7c0d925c507466208c7318ea1064839410d806200cc63440a39a864bb469540a18aa62e4c5ca8589171d005600a80a1021a028a094c21121b5049664983a7191104360c88744816f154c588896317aa162458a40a38146028400a80b7000e2e44a108479132631646208c5f0caa16fc32c85b90ca20d5c1aa82e50c72313c35c82d72525040607b92828147001c00a80a30782049409486550b7e171c32c828b21420be2051c015000e))) (q (q (ReplayFast.packedGroup 6 0x11fc1df8151007a3eb46358563183e005423c9265000a31b459083df0b7e171c2a980b1269209cc144872711761dc403d81eb044206fc6344005800e000c23c847f16420efc01e85c50b72028420780ef1966001463e803f18e6002410a820918de4274635403f8142001c001847f000a307c2dc847916421714207805d07be154c7e582b3082a039a004c015000a001c001847f001231bc09c80a1183e034401783bf0b7211e459085c5081e32cc63e829700ba011c1d39066801300540508007000611fc0028c1f01a200bc1df85b908f22c842e2840f196631f4077805d07be00f487690451882012c01f804f2692318c6398727025a4642002c297000e000c1df85b908f211fc59085c50142103c65980150cb2154c328800501a2032c61e8c1d05663f148768c33185234241738c2d0ac6309c16c8b0508ca134405b400580ba001400a8133052e1c92002c2970b72001c001847908fe2c842e280a1081e01742a98385069e001461986fd1f9500161c2834f0662005409982e9000e000c1df85b908f211fc59085c50142103c659805d07be00f41789349013e01f4002800925a610cc9c4812500960c3c7f880ff193904962a981250566310a219c00718ba154c1598d28870b0ba40038003077e16e423c847f16421714050840f196601741ef8015007a30f41789349194e317c0248f3906ef35349c48c92869f011c00a8133006216e4003800308f211fc59085c50142103c077805d07be0efc01e83a7066233c438c92d30e760024085809f05a230848af804b184e41149b98c2c866316e4003800308f211fc59085c50142103c07783bf007a08541078209066230b484e8c288663001c00183bf0b7211e423f8b210b8a02842078cb300ba0f7c00a9349236a09142d98cc71f8a3122174c00700060efc2dc847908fe2c842e280a1081e32cc02e83df002a31e461c8d49069e04cc0688d27008e0e9c1749349013e46d462d8009048a3f1496985b3198d0ba6003800308f211fc05080151872034463c8133052e017439242978142001c001847908fe2c841ef801503a20a5c61c80d1069e349c19882e919450d3e003800308f2028461c85b908fe2c842e2840f00ba0f7c2a98fcb056610548b58c5a86630054003800308f2028414b8c3901a20efc2dc847f164217142078cb31a920744099803100ba0f7c1d3833118b64d2439390610e7a4c747659181042a33a464782ef1a0d0cc6003800308f20efc2dc847f16421714050840f19660a5c6a48c3903a2005401e80491f8a3ce46749257191d0a5e0038003077e16e423c847f16421714050840f196600540d0803d0aa6145c14b804905663f148768d09198e0cc479c8d4d1a520e9c5894331800e000c1df85b908f211fc59085c50142103c65982971f8a43b46848cc70aa60acc00a851703a204cc02e8d4d194a30ec69480d1074e1c8a178c0d105d346c489b8586852f005428b81d10a2216e4003800308f211fc59085c50142103c077805d07be0efc2df8c5d1aa230ec319934908ea1c9c21c873d061e460464841d1800e000c23c847f002a31e4086c51718f5039e8b58c408147145c69b40a181ce155c12b800707f6017400183bf08fe005401e85bf0b8a196432882e901420434876904503de012c027843303a20a5c0518c891886320c20c82db118d028e00a81330146460214bc01503de001c00184791a6a3f1c64541d18b8a16fc0278433009a00fc025801503de04cc003800308fe194432c82e908f2154c1a781d119a6322c16d916911a20df446341d1800e000c23c80150a460e8c66c8c8f19d2080c678410d802a001c0018479021a0744291824f8a3a351a0e8c015014204cc2ab8257000e000c23f92cb00ba042c3a0878907f6340c97c8cd2821b001c00180a100ba0054099855704ae11fc965810b0e821e241fd810d00a603641838d02821b001c00180a100ba0054099855704ae11fc965810b01471cec99340a1800e000c23f855704ae043407383fb00ba11e41df8015007a31e463a852301b202840258145061e411403d8c7318de080402383a30272419a050c007000611fc6319273002a04b4003800308fe0fec63a847918f2148c073805d16420f7c1df803d21da41140278c730746074202ec007000611e423f801500ba060c63c405d82f6005202bc007000611e423f85950029000e00394210aaa000c1e0845e800700542a98557052e000c1008be500ae350c02e8213041233dc673825719d6028c0ff405797ca000c1008297000e50844c98a91002a16fc2e385b90aa6155c2aa80a1041e015c2028377076a093c0ff82ef05e2077c12b93ac85e331a46698c83199e14940798c9a849f155c66f8257198d015e00180a104122f9414b80072842264c00a824f19ca149402b424f802a2f9400180a1041e0a5c100821305e233ac02982ef049d0bc62e385b90aae2f04664424f8aa6155c0ff82691f8a028c6348c27190631243668f732579028e2ab81df25ba448c937405780ae014c100855718d630a4663925903be0b441228179049d02865f2800300ae014c1008297000e50844c980150aae4abc63e80a124b2077c168824502f6028c61e824f85e24c9a051cbe518fa0054a1082970006001c4c992af014205ec2ab8555080a095c1bb8cdf076a1f2c17780a28143) (ReplayFast.packedGroup 6 0x156432a86510d72313c2a0869d034a28ba03ec4150196314c0018005000e317c2ac8655188601f41e1845b18b212b424c8bcb034a284a03ec0cb1886000c1b28005000e317c2ac805500fa316424c837f01431e8c3b6837080fb032c001800500a6031c02e8c4b2022158c3d4877322990176026803e80af00140658015018e195418583b700ae01742558531234218cc630405d818e032c00280150006001c62f855704ae31242ac830b076e015c2008c5d091e014402a805306da19441878c590a36122c25d813f01f2044c3e7938505a21dac12281d680af013c001836d0ca2040c01b8655095600fe8229272801310a40044015802a19449b8800306da0124926848c802b02142e292c109cd00262a9855526cd001e1e28cb2800b035c06c8be906ea33d40428005258233e2002c37517d20124275800306da171432883cd0919000e0038015000a000c1ba83fb00f9000e00a80090266001c001847908fe015c01f9265034d00fe00383fb007e0054001847900ba001c1fd803f002a148c0514057807e00540048007000611e423f875b00ae49940be83fb00bb093c69a4057800e000c00480150e7646c401f847908fe2c841ef8057230201741fd80a1181a322c2918c8e814300fc003800308f2005464f85231945017601f8007000611e400a8c390a2e30ea01fc015001204cc0188005000e000c23c847f16420f7c01f83fb06ea499402e80a1014a1d6c3ae805718561dbc61940a5802a001c001847f08f200fc1fd9265000a0dd400481330361028602e803f000e000c23c847f1642154c7e58fa508b2115c262854080bb0054003800308fe11e401f83fb24ca00141ba80090266028402e9327002a001c001847f08f249940028375001204cc59083df0e76015c0858c2d05a20b6493e8c2680bb0054003800308fe11e401f83fb24ca00141ba800902662c841ef805c81430054003800308fe11e401f83fb24ca00141ba800902662c841ef8b1b00bb30f49938057a0c21cec14d403f800a001c001847908fe2c842e285b9081e01f402e80a5007e34e467d80e70422342a01fc0a5000a00fc02b8215042633ba01fc0070aa60ec41d380a11a461d74027803f1f95015e02b807d00124bf400a405780ba01f42dc8007000611e423f8b210b8a103c00a8009026600c400283df00ae163c0be8c0d076233e486c8c8f042611540219048814b16fc2dc800500ba18e403e8007000611e423f8b210b8a103c00a8009026600c41ef8553014a02dc08680e70762150407784c102fa3e9486c83812099039e0048007000611e400a8d4901ce05f402383a301fd04360028003000e16fc2e385530aae080466f8637051607fa07fc015001204cc0b28cf1194e303464940ef814a16fc2dc800500ba18e493740e78012001c0018479077e00546a48d2b061e0dda05bc0a5000616fc2dc800500ba18e4003847908fe00542c7926f1a71029600186af1a7a154c0038003098a3e942dc86af09a216fc002805d0c72202c5e68beb1296288c00a8009026600c40028007000611e401e817d249e33e4693821306fa3e7202ec003000e0174358878e80bb01f42dc8007000611e423f8b210b8a103c00a8009026600c41df855300ba168482385a50d5613145ed820104463e9417280a5016e015c0be93611a0e33646748d27048a0b641d19050816f0054004813303624bf43ad83a30e7602da052c0091a06334c12580a080bb01f400a8009026600c40028007000611e41df847f0b7e16e42a986170c761aac9c385a700c6080410e805d1f960b94052873d0e3602dc1d1858f1a064dcc66940b78012001c0018479002a349c6678d0102fa4dca052c07d002a00240998007000611e423f8b2107be1d743df80a108aa0e8c693817d0361028603e8015001204cc003800308f211fc2c781b080fb001400a80d901ae33d202ec015001204cc0028007000611e423f8b2107be105402e875d0f7e112c2c78cf501ae06c202ec5c50b7e10bc01fc73d0b72001c001847908fe2c842e2840f002a002409983bf007a16fc2a98fa5061e123c21a80851fe203c4083929b002a0024099915880130014003800308f211fc59083df077e00542a98c7918da035c0048fcb1f4a0c3c20a84c518f6318c28b812d007e168430b845918ea06bc83a844a807f001c001855300123e9426284c1002a11e423f8c7918f6145c5128fcb000a2c842df85b918fa50643c04009802a001c001847f0b7211e459085c518e60024207805d00ae3034631812d07be001463680d718ea0e8c63c8523007e11543e18761035d0176003800308f211fc59083df002a001463680d718e6002463a83a318f2148c01f84550f861d840d5403f800a001c001847f18da154c30b861918fe301463e4009802a0014003800308fe31b406b847916420f7c2ab83fb24ca307c0048c7d163631bc09c81d103621d6c83080a5048a0934a778c688013001c001847f07f6307c00a847924ca001463680d716420f7c1df803d007e31bc0a8821b001231ac07186d3188100fe1d38005000e000c23f8c6d04260fec60f802f002a11e4932804701ae31e409c810d20cd00260028007000611fc63683fb183e005423c9265077e00f42e385b90aa605447d68c6b0ac60024620804911f2497c1108c69049a2692004c0070006)) (q (ReplayFast.packedGroup 6 0x11c42c4843f1e0e0fac6ce42f1807200f424642e989f61b8c7d0429b84ae0a6c14ac039007a19c414a429784ae00e401e866d091a13f414b829b91be159a14bc257007a00e4336848d09f613f44c784eb091612c435e895125ea24fc034806700d601b44c1847727b624ac28388210cca25a2144c4f72135095e12b8288852b13f42464289864601a4036940309ba00e401e934f2215095e37d86e8849f1374245424b807200f433a848c83df00e401e81ed8c9e12320ebc5eb04c10756061937526d9074e15f91de83a301fc06481d50d9906c63858546820719848fa40a3820601ec0d880a303a23d3c9e580010b26069c5b288da8147040c03d80a303620746061801927b623cc1cc918d03fa0a143188f93218611da051c1b1020601ec5b68f6309d6205425893db08763f641bc80c30146049c0ce81a1201200e401e90c325ea13f40e982ab050a079c0e881d71196219c1a4894c83af14bc3ef87f10ad225d4486910512e106c6081807b003207bc093881503da00e47ec83970aa646340d881a70af250c40eb84e109d651e42588f3d0496142c44a88e51299092e49288c51122249c33c8663219e44220f7c1ed020601ec0f7821b84362464284891a8437142c286892c83df00e401e81ef09ee123442b86750ce223141a4892683df00e401e850d09ee123442f86750ce223241a4893c83db040c03d8039006e00ec01e93cb125607b449f850712a240347fa84f70b7617240b1848d0cea19c4a1b830883db040c03d93cb00023d3c47f81a703d7220c19d88da83af46342e493b1055616aa0e9c0c30c2a11dc91e41d1904e20a43f887130ad214bc4a341b1a31a07f435882f6835f25a4286891e83571f64874848a834f1a5c0cac67522f505f615093cc82cb00e401e84c1090d04fe2e78ffe824b19d415f941e821b08c42f492d08217013402485c90b820a3a081c04d0092012c14282f706a2067207fc0e1285903be1da917081cf09cc14a40b784320bda052c4810cb5028e7b18127102a030c7e9405d81ce277c02e89e11ec611ec40a409187ae0e4c7a5405d8122278c02e84b50145017605180b713de1a0404889e30a12197402e81f101de40ba02ec9e500ba03fc052405d8122278c05b89ef0d02142432e8653104a207c3ec8f470db217fc02e40ff81ce277ca7990fa81df20c43ec869f0afa2792073c0a30122278c05b89ef0a1617f432e86790db220bc338871101ce27b205bc64f016e442c4d840b78c0a27a404889e30cda27ac32e85f50ce227944f685d50b1203bc30d8445016d03be400871101cf430405bd0c313b9029633889ec812302444f786fb0c9e1b9a048c091014719b44f540918cea271c32e867113ca27b4a6389e1014627a403e850d012101f62c485d50cf201f480b40a3836e1c3433889ed0cea271c1a3899905620d7a050c4f70a8d02467c989de80fb20cc5b487e9241501769d289b080ab015400140578b7219441ab86ce80ab0db4328848c802b00dc2ab85550f09002624a8100800f4b6c001400580aa000c06880cb000a005495c8c1d000e3f1461e8c29001230cc1b2856300ae308402e8c2301ee01f41c191ad251901f60048c33093a30ea02ec003001230cc1b2875f183e30ec24e9189101d015e0688015000a4ae40038c3d019630747e28c29001230cc2b1805700923ce402e40578006154c01d805712a5017600a80d1000a032c60e8fc518524ae40038c3d001230cc2b185c70cb2154c611833703e20cac61740578ab2309a00ac00501b2014400185530aae00dc12b801503de334c02480851f8a3fc467280f100ae156469c807d0142327c048858b00ba31d43a082db0f123e2c97f8d03235e3502050c55704ae334c9268c7525b209149bb4091802a001418081ee80fb036400a8557000a095c66981ef009200dc0428ff101e201443b187690e7e01748dc8c8a80bb00dc03e405781b2155c0028257002a334c0f78fc519ca012401b80851fe203c402880570ec61da439f805d191601f6606858b257631d416d810480bb01448dc4057837e014c0e98245247100fe3b28783060d00562ab800504ae032c00186550ca2001c00a8c5f1892156402b8c5300fa00fc62c8091009a028417786b9189e017434e8bb706fa049c5e940a198b2314c0d0800318861e6c620924d032902460658015007e015c6298003000a001c62f855704ae31242ac8c4b0ac601741a98c6080bb316462f86550aa6194435c8c4f0d3a2fe201fc0cb002a015c6298003000a001c62f855704ae31242ac8037018e154c1e1809100ba312c2b18955007d02461e180030196005402b8c5306ca00140038c5f0aae095c6248559006e0154063804b028a01ec10c8c4b0ac602443ce8370812306fc02981ec80fb000c065801500ae314c1b28005000e317c2ab82571892156401b8055018e105403e804b01220f0c0a2807b06e208643ca8c4b0f424042048c037002a155c00282570196312402b807d009610546298003000e317c02a80c706da194404880a11896086403d813f086e3102050c00306ca15640509010812300dc00a8557000a095c0658c4900ae01f4606841518a6000c0038c5f0ab2171c32c855308b6117405182ef18960cdc80885630f4607c43b292f706720242051c0cb002a31640018005000e317c2ab82571892) (ReplayFast.packedGroup 6 0xc0436a8949218206ac40f8f470db20a6c4ab8509061e248a1c1c383024a3d3c8524383824a17941e690a686030e0c09283010726230c447803700760cf43fe88dc879b00dc01d87fc872713ec8a143858c06165a180c1250706234c180889c870704941a390c311850dd628486d8869f23747bf888e8663359c6b143019efe0cf447b42f1a02e09fe415946684af1c24843424f824e0bda0ebc675063e1ad20bec5f10c39028e7a788fa805b00b412b8039007a0a5497a866d02fa24f434080a310661f9c127827f129a0bc44518231211e26042f885cd03ae15e42bd830083af00dc01d861b0c3a111414881d712250bc641987e9005a41ec46b86690af246344ba857b15a22602127c17d12c1028e035806900ce01b4051802d04ae40bc36c89750be242544c0417d849e00b483d8f5902fa4164446424f805a41ec7ac824e85d3010c67841af835e24c213fc289005907be33290c0821b3f84473402d852a00b4086827f070607bc848427f805a043433a81ef049f0d1c1a088c083df04343298f56821b092c08641d392c216244c0402d852a095c0168679021a00e400c803d00da074c304908f1146225c32f8f9309ee224424381ef02ca12c444983951fda53741e690f31135074e12b802d0cf204340e9889d112e16247c984f7070a22440b28fed1125074e01b803b04620a8413085bb201900b608684f7005a0a544c2402d805a04341ef81d3211e228401c801906ea52420e9c10d02ca24e40f7802d04ae0064035806d080616ac7c98925072a0f2c21f91eb21ce25c2016c02d21862442016c10d04ae074c016890a849713dc178402d8daa01a40338039006e00b400c803d00d601b42808487081642640b2843b0a7a115c2d5895712620e540d78da929aa3cec7178f0d1e3604cc068859121b9074e08690c30cc2095c33c81d3096213041278811103e4834487908f0e02223c48985d90d8e0d1c275824b1185093e48282571e8e3fb47c9890283a700e401e84f7090d043612b8039007a01ac036827f05d20d3c33c810d120e074c2bc85ab0b4e423c447829512260f3414d8903049e121c275906f039e4554461424f80d201b41c941d384fe0434174834f0cc2095c33c806900ce00e401e806b00da028c8c6890d0afa40bc41883cd0fb2244c34f86710b19043614a82e9069e04342be857907f6198412b8679007200f419884330cea093c4ba91050916209425887d90d460c0c0e9424f8cea01a401c803d00da44c41274433821a15e4174834f0afa0cc41fd806900ce00dc01d803d00d601b4219844b211e10dc44488cf2262211c26e88c9013612d46ca85591b0d112e2c4857d0af2095c36a918d151910de1a782e9021a15f42bc918d068e226a219c2e9069e04342be857906010cc6174834f021a0fec2be8579060215f42bc8257220a207c7a3829b06610dde14d882b220904361fd8257069e19e4174827f021a0e141bb829b11220a5449384ed035641bc33a81cf1189043612b86d500ce01ac036908f0b5611dc1c0810d0e1d0e0601b803d1b563c3c1f38f2e86ef0fec12b834f0cf20ba4034806700d601b405183770866423c1c2902f052a3d8c275838112ea226c0d5906f0cea073c467438183fa0e021c2c3cd052a0e14451443380d601a4033806d0146095c1a7867905d21b542d5918d052a2a344c083cd205d0fee174834f0cc2095c33c806900ce00e401e806b00da0a544a683fb1ec613ac85c8827104a207c3f487d91e8e10cc34f84b1091619d44658669112a423c0519017129110ce174834f0af215f48c6894687f7246c219894727d6095c14a894d0cf201a4033806b00da0fea219c257052a253433c806900ce01ac036857d07f70f3405182a6879b198401c803d106220bc3ec87110d3e43ec25884eb090d0e667a98f6b054d0e4e80484dc870b20cc41887e90fb2198401c803d0cd21a7c258848b070719d433888d68703030ca2243778bae17c42c484452382515a1a7c27f122228941a7843d124a10ec9ed434f84ae1b5413f82e9144a0a541a7908f11422614488806900ce01ac03680a309da43ec414871321020dd633a834711a90d3e4888067007600f4035806d080616ac23b870f088a1f8c79742e992ba0ba44a141ab8cf200e401e865f220a06ac41242e985d209fc12b806b00da242c1ba834f0b4e0ddc14a896086ef095c32f9105104a207c3ec8f4720560a6c4989009123d0dd648586d500ce01ac03685ab12ae11dc2228f2f052a1c3a174c57912ba0d3c4ab858305d10d3e4a1895d04fe242c1a784f912c10d3e882881f1e8e01a4033806b00da028c12b902f05d346344a9429b8a160a9a13fc2570daa00dc01e829b05d21c3ca06827e860346344ba42e985d215e4180834f0bc641fa1a7c067006e00f40368475066f13ec2054331a31a2482191c58312a50c3e2bc85890afa24dc8988a8c860313ec7b1427f80ce00dc01e806d09f60f4413f840a85d301ac03683010c120ba4a7c8d52860301b40338037007a13ec14bc40b1ec611d212bc257052e430c48b429b807200f4338850509190a5e14a825705360a5c4c4898f0cbe260c1809467104e1f9c2e883df00ce01ac03689650b5616249e8892b1f26254423b870f088a3cba180c3df130626240338037007a01ac03684ed12a23e4c4b285ab1256))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e033806d02ca074c1ef8471035e00e401d803d04d6004c0e98295124e06bc0b2806700da0f7c238824b10021c4400b424b8026074c01688b102ca248c2fa8295124e176c30f401983a6004c14a8927068e06ba009c0692356004a00bc5db0cce1b1c1f5824a802700b40b28017117a10fc0d7806700da074c1ef84710072006401d8397049a004c20e8e2705b63aca009c02d02ca005c45e843f035e019c03681d307be11c400980c5007200ec14b8dc8849b00e401d8e2505b63ac200bc017035e059414a824d087e0d1c4c0424d80ce0594016806b04da0ae403681d307be11c400980c5006e0c8c149827b049a0c3c6ad432380ce0594016806b04da0ae403681d307be11c40d780390076385c16d8e9c802f09b40b28295113a005c451430f806e363413a8d92852f0b6c6d7426d84da0a260b28295061e260213dc165052a26040d786670d7e1804033806d03a60f7c2388013005a031401b803b007a33447578dc91b0a0fac85c882727de09dc755426d80ce01b40b281d307be11c4009802d018a00ec21f826d19a233546e48eab0ba209d413b900b0e2a1ffa136c1af007200dc01d826d1c5609741a982d51c3909b616d81ae802f10fc2e8806700da05940e983df08e206bc01c803b007a1afc33380170d8e092c1f5826b9d5e0b6c711424b807200dc01d8d6905b6361200bc43f0ba218041e5806700da05940e983df08e201a4009802d018a005c0358827103e1ee43f3861f0c3615e4125842118aa0de438a940704d607fc6e7424b887e174413a826f1a1e1c52034c069052a263c0d78349110507ae333946683a701a490c81d303d623fa10dc1551e95074e90c8f7f00d20a544c781af068e22920d7c06911b6486403488db003201b446281af119246ac1cb8fd8835f01a446d81af0df6232c14a88d70dea23540b288d30b9e19f425a91ef119906be0b288d300d2236c033801900da074c0d788cb0436232490986e508ea23141ca88cf08820df478a421b80d238b446d41af835e074e034869111b506be03493b511b505960b2860500d200dc01d8805114a0d14441416580d2181446d410d8b9a537a051c3230b1215f44b54069852a049403488d7014621ec45140a380d2028c4c281af02ca2604136810c814706bc0518165005a019c01c8037007601ac0e982b904364f3c1258e128437019c0b2802d00d6074c15c81af006e00ec16b93cf04960c6c10d41d3835e028c01c803b1c160b5c18d8e9a835f01a40b28981035e0432051c06902ca260408680a3035f0a440e941ab82da394a051c069035e06ac051831b05aa086a0d5c069130a09ec9e688a3024a06ac46b427b80d205944c0810d005a019c035826d0571028e0348165130204340168067006e00ec03580a305220ae49e7824b130a09b64b08069239a0d347bf88fa849701a40b28981021a17fc01b803d0e1625344b0826d0b9a1ffc30f843b088a244c2f5840c814701a40b28981021a028c0e9c29304f5028e034816513020434125898503a61ffc7a39247069a028a0e9c28900d205944c0810d0bfe074c30e428980d205944c085d304f74f34451424b80d21c2c125894c84db01a40b28981021a17fc7a3877511e224f4051831b024e0d342b8827a849701a40b28981021a17fc01c8037007a4bd449e88f110661f9c4b085cd0c3e10ec2228337122506ae0e7896082cb01a47fd8165035e01a40d5421b807200ec75482db1c3d06be09288d683570b4443d416580d23fec01b803b100a228a086c02d00d20a5445f4069835600b401c803d02ca04340d7881f1e8e01a4457890711e2241497a8911248e0d347a788dc80d313ec03441af80d213ac0d5946721f6197c333895d119a21bc7ba834311d50436086821b035e209c88281ef12b906be033806d02ca06ac30b83df08ee00dc08684450d8a1b5410d870f1b3e00f478483e300763ad469d85f1035e173c360802d0fce1fcc30d861f0ab2257445c826d248d086e08681ab0be201a427581af11e211142e7802d007200f497a88b320f623243339467104e1f9c30f833d0526238c7bf8892835f11142e7802d106620bc3f387110c3e07bc14893cd11720a4c44b410d80d213ac0b28039007a06bca5592f5021a20bc38890fb128504360b2892d0d0200b445b81ab202e3f9410d834d021906be0b2802d116e01a427581ab0cbe519c40f8f47248e0d347a788e680d305940d586170d8a1b54034806700d601b40d783df08ee0a2438785ab07020a5c12594aa852f13b42228f28851300e401e8288835f00e401e81af051319b424641af82ca06bc4838039007a121c25881ab122219e448594a71ec6240a125c589128906be033806d0356185c0b2803d006e0a5a0b2c24b0cda0a240d58039007a13dc7c9848702ca12c4198881f035e3d1c1ba433180d6185c036866d0b5619d432e8039006e00eca3383830692062c0c4833111990e0e8618852851306ac034806700d601b4144824b0cba19d4336946709d613cc0b28f93108e215c42f886f10e6143403e4289903e3d1c01c803d051213dc7c9848702ca12c40d7837592723fb449241af903e3d1c41287d903561b54034806700d601b433c9457241a06ba0d5c38303560c3e469833d1e9e23da180c68106e906ae33a824b070641ec201865f0cf219d401688bd0bfe) (ReplayFast.packedGroup 6 0x1c9a3e5c49912691f0e2dc85c5081908263e182090426081476142098f863aec1048ed48f87081c10a82111d7d1efe76282051dad1eee16b82db1d451ede10a93f28483090401547a99da63bbc30c8ef08f4f05fc6af44ad8d2612b23d2cfe723d11e860b781731ac10e0620e83808f3f0e8c20b8380813b23d404e479d9812106c20b8de68f3708341088ea0835706ac6c7437386e600aa3cac65f096a20823c9c803278d1e3e1de84768f0b53ac015478386d600aa3c0c6750aa61a548bd426d829a03b4136477f8986122a009c049002504061d781008efb0f6c1ee85d68eeb01d4a3147739cf20fac6be42d99caa37ec16c8e4882a706cc0a9476f80961dae02682f68ed315e48f44767809a087403d4765824e06b23b1c18f06bd1d8697a80ef04951d763cf8f2c8eb7111421e8a088eb305cc6d44745944627d421f8a028ab309442ac81a680e701cc03c82b88e831a24821403b807644cc5ac403b80762cb42208b288dff394c72d86191cbd1b4612881d08a63147428d8f2288df14c4237458f888a45020d3c1a70b1e2a24322c6ff21e917760d981b50a05163e3a28a610686268a1fbc66d240d069e4d1874514c2069c1a18a88834f2a1c8f98a7d09fa268c2ee8a8b0c8a294c33a83f70b72163c0d38a77096a142436846458e8a298419d89a28b1f13bc3ac42c38586077a0dcc1bb0372163c28184d90a7e18c22c7c1bb0372163c2818469245517768cf85dd0df629f22eed19f0df21bbc54486f5150e197c322942b104e1f9c2ee8a850eb629dc9968a71294a160c3a0475ba33e1be43778a890dea2a1c3228a85096a1bc43a0d1ab150519168cf86ef0e822a2224fc6830b06191424f47599ec229ba2d7c3db0b5d1d1644c85908e8313c44d146d1a41240a45378a8516c21b4453e44918cfa3f743ec880d0aca124434f4739871e0daa167c2cf02b60cca39bc6610fa61f642ae86a1039a0c0c1714735a77e20ca398c22304520a2237ec5d1088a528a13fc27f11e1113e37e9086847b07f411e4157810205cc0ab42ff844a088412e40bf81ea02fa12ac0e904aa022604482fe8733142c1cc433181b21a8c34f8331089d1bce2f984410de51cbe07b81588e4b0afc171423d8c1a45441c780c3051e08f411c85d70056048c89a46df869a1b7a214c3b7085248fa38fc13d0e3d02f605e81b503391c8e10b93e48bc31784381863a8e37298c7c480c10bad1c5ea7385d68e03118493f459b83ee166c84146fd94c6161a1e2c3c508ed1bce29394010c351ba60da81b300f51b9e14993b887df00bc01a83ee8dc70ef423841af8cda13440d78f9487e300bc01a83cb0ba210fc1f846d3903a3fcc7f646cd8e161a2c18d86b70ca61aec0db908714c602542a546bd8df638b2356c6b106c51a7638584d122310fbe22283ee8027004c47c45038026140a2d7c0130b5d1a6e00988368ce7004c37946698026206a31fc013163918de0098f908c63004c31f462d8026532a300c0132229175e00991668b57004c7c745a980264e722d2c0132875165e00993d88b2b004c9db459180263fe2162c0130589025600980948b1f004c914458d8026496a154c0130551162e00990708b0f004c82043d580260f521e7c013079d15c60098ff08ad3004c7d6456780263e7a015c013005501ee009807a8643004c190454194ba29cc1a1899c8a0b004ca264501851a4c0a27cc6730d9d12fe00983c30f2512e620d8515089a3d449954037875e00da073c0cd01cd00ce01994e2896717349e84069887e01a224bc5c1271912062ab8a3c88cb197c7c341058256041207fc28101fd117e348936488b70afca13445789ee4eaa22ac67526d50b8e33a82e288a70a940f98284889719d491244378cea434a219c6bf27dd108633091f687f716eca1243ed8cc247521f1c67927250f3601a90dc872717441f6438380260f1c113905e820b03cc0824381825603cc24e800d254900de28c803686eb0d2c1a389da86e31a447bc40a59f7a02921a7cd7f1d0a0f9c73d433789e642e2198c13b02721a8a191c64f09590c3e027804b1f2d0b9e1aa82f6852f147c7434295857e44fa144c67505cd09ee3dd880884db004c259400d8e661e9c05a800d06fd09ae1b283a106e1093609885130e39092e344907c83a701cc03885a8838719f42f9837d0b0615943db841e835f3fd4a608488835b0bdc89382fa82cb19b42444125806200bc6b040a38a1a5322036c5cd0cfa12d48f7406b8be61f9c3dc843f035901a61e585f3083d019e0338bf709de291a033c4ed09e628a201ec131023100ee222843f167500e62f4825d04c6070c0f04037826e125425d905d101d004e0928012805b16dc2e18264803300b46f94013835e00e401d8013006e006471882db1d7100de00980690dca0594035806d0b4900b678182791da1006600980690dca0a240b280a3003225c42bd895c8033004c34280688027004c0d782950032244c1a3833d069d0066033806d03a6059403486fb08ea00dc01e8336802f104c79f401380d2074c0d78165052a00b400989271162248c33385db0bea005c37d86f51236249422290c1104e1f9c30d8589123d005e0e9801302ca248c00b8445123601a48f181d3002624840b2892300ce01b41ef847100d6169448f857b0701005e0e980130032224400b82912799)) (q (ReplayFast.packedGroup 6 0xbea238c3c308e11e7618f83628def1e7437b8c0885fb194c17e480b96ba0cec5844809819e036c6eb47a791da369a00bc017233d1e8606980d51dc111c607184708f2f05fc0bd8d6e8eeb0fa41f28d7a822f045c70c420b8416385416a8e0a8e7f391471e86191c85062e0c58d7c86d307141b4472b9b1e36ac30c8d9e8e53019403084dc8a03386471886191c5511de1e18476802f486400b43cf85020bda1cac113262e008c05582e0805b00b40bd817f1ac900b66bb81851bfd005e37d8017005a1bd414690c3015d0bb60bb818b1ae507160b481830729005e809801708fa444200bc6170df61bd41468b5705da07140a2801709b907161e786fb0dea0a340e28f3e888735b443343cf8c2e1bec37a828d16ae0bb48cb8017877e005a176c6fb079e1bd414686170a0246ac22188570e5205441a984dd27963cfc1cf83bf0b7e1cac23d82ed27211ca630b83cf0dea00b41ac93cb0ee90f3e37a8355079e10260c69216879f465c870840f10710dce2dc85c508110b862dc85c508210b0e1618fb2859f0f3c1b98782848308fc167824085870b0c17046e19d0a05fc6cc461182de391a129c2c51f65082e16d82d71d3507163098611272101fe394820b1d36083c76a402d80fe14cc37a828d005a094c03f84fb0389094e27d916c838b01fc29986f5005a0a340cbd4ad015904be3d387a1281237da016c07f08fa44bc097802d1e7d04be8f6807f0a661bd40cb83530e7e11ec09781c50dc2094c26f81988e7f0d5c0cb44438d5646a2207c079234d0fe60018c7318de04e41e643a79cee32c43cb8c66872b05fc6ba43699afe05cc723407fa43201fa188c9cf144e0cf44f141ed948627ac19e89d680ff1bd403f419788923cfa06cc139062102762dc85c704c901fe03f814b013a1bec26e807921c203641aa883881b3066422f8faa81a316e42e382628197032c0bf81831b49032e6c0818b1d290276809924080ff185c37d828d16ae027403f90e121be137440490e3072a01d433a802700520da40f0886904b901fe04e86170df60a345ab91a910ae032c0a8814f028a01fc1fc881b0c9a0344207885b01b20e9a03fc07f2642065a03fc245103621bc03f864d01a2103c221885b01b3217c40540cb8df6027426e83bf03da03641fc80ca8e57102c32680d110b6217c7448d9d1c523c9c7898f0702661cac1f5919881b31bec26e83bf03da20a404e828d01964c8406c83551f66067c37581c526dd036614693210335032e22486ea80ff21bc1b6807e813b138c30b809d21c2036204ec3570522185c37d828d16ae09148d48857013a0db41df84dd02a20514990807f011a4bc481c80c480ff1934065885b00fe1cfc5128a1f144217bc9de409d83da21cc437808d013921ce04388690b821baa437c64d0196102c42f885b1e563a246ce8e291e2637a439f8133083a25f2434d35b01590fe602a932501ba4aac37081ed07f2447240dc5bb220511262db943e81b3437c9cc839480ff193422480d910360b5c03f464d90de21a46b0818b1c090eee331864d077521be0bf817b030635aa434c189030a35fa433ce07030a360242dc61710b5217e30b87450eb611044f8485ba52e49b242bc3b90735103e2f5840e90a7153c2a88bfc908f173433091d1241920ee2f8920290734f2c410482b8c2e2c3c2c48b0c84df1aac40e41c5828a137403c82eb03c207148ee4247848e09bc0e84797826a4b4a29ec53d05ae0b54707478f8f2e4f045fd47278e4e0a4c0d3858914ad1c9e5508589154514f675282db1c39140629e850081a30344393429f8c2e2bcc2208ae481b30a7c06c472984161ca2068c0d701a11c9e06880db01a635f2224c0d91c050e9e30b85a11f721c9c1d380d3089235f239fc73f1e56145c793473f8a3a148c79b44438c2e3ee41d384430f1d1c9e7dc87271cca1cfc6bb48298ca61232410c69103591dd6039877509b91f36348921901bb0374042809c8893036c22447278e4e380a3aed32d0d1e46ac7e584ae874f1d7473f8e371c060e9c744475d8c321d72105c213041608441048ea68e530824394478f818e034c3c78d7c8ebb1f341d18e808e7f10ec06a882a84130bac1044729841a085474f47279bfe186470342e99cc61864737412fa2be087c8bc4125809a086403d40d981b238140928dad1bea3584700812f1c0d036606780d91b590a7e21d80cb0e4e460439f87290eba0ba47368d79053e36fa3aece951b8a0a7c6c047278876032c3938db48a6314c43ae403180624ad23f1c2150fc5112622480d91cce2084512410581b220a203fce031afa041403f8e368763013403d42e9876208541744837843e089417044438892111c2218b7c81a320dc06880d91b1920de6bb80d51cc9032e065883701aa033c6aa48379afa03246e040cb81a203640658d5a83af1a2c0eb482b9cca399c71983b105d11c9e02080311ae238ec71c8e35269604d4393412f853e0ec4021812f042a41a2082c0311b7e37046da8dc5026a010c0828215076243f2414c0cb1bd520862c18be2903b0f1c26e481b9c3a36446ec807f1c7d203630793e8876b013c1da807a901738a47938f2b271239021d3c3a705d12026871848c813b442c062407f80fe02723fec31f0e1d1f8e1d992c88f9f03a423b47cd9c0e0ba471d47b7a0fe0aac92147278f6e) (ReplayFast.packedGroup 6 0x15c98f815f0e120f0c33680ed029e1a940af8057263e1c241e1866d01da053c917831d00f5057e02b83c30dfd056e13a82791d79025e2df830b087101ce303889d0a062e6c318405780ae053c0398241031a025c163881c812f06d402b80730482056c0af826f029e18f428182b5047e1a6c04b91970e520cd2137c14f06ae09bc3848919047e465c39483b9066b0efc3c14241829e48bc19a82410bba2072120c14f0a0618c48588240866b053c1ab826f066901ce02b8097232e01cc45282b11ff623e2039c501029e025c40e8057232e0d5c38189190e5205740b084e108fa01ca280c14f012e207402b850109d2140e2dd85c10c6914060a78097103a015c1ab8385923213a204bc057036a053c3848097031e06342808709029e18f43db82b50d360e14465409780ae1c240da814f245e140c26a863080af025c02b83c7029e20740da86a904de19c4352c18d0f8919c604b8057029e09bc917838306b5025e00b894b0b22005c5ac910f081e005c8d58097031a20e204bca2328e60d0c5f8405780ae22742c88057113a06d404b840f0c5a063c7a54097a10a191402b8357012e063c91e90c32662112447c40979e96015e02b816300ae063c04b9197077217a487a86f714062cec1a18bb48bd31c3c129c4fd293d025e26a8057031a06d40a7876f05ee245c03d872b03ee215a039c80b11f2094c2cb90b080af015c03994730e1d01ce02b86a70d4a48bc274877d07e9015e7a6835b245e42148cb873f00ae3dec7b086710b6e16ec2de85e9216201cc89e918d012e064497882f6812f48bc0cf828f012e175c17a865a8e7f138c274847d07ba0f6c129880a8147289472e8f0106562d245af8b591676028c5aa4619a32e0ee437b8ba517661cfc3f2849d0c311e165f98bcd0a1a2eca395c16102ba18fc23c8784866b241c19a45018d520f1c3e2416d8a0205b439549218ede222248fc20704223b0248ec2b128d11f0e001836d0f85088611082f68a6314c448e48ed84624982298c53111d924762988e909237194432a86b8825303d409449198b76170431c49178592487a17ec68b05fa1ada1e0c3c10ecd244e06980cd1ab104a616b8128922311249bd49078b7a170c31c48ed9d321464745472f8e5e48848a941d9a93e4eac0ec48eb91d6241c47642af855e28a20ecc1d909c522eea688313286907660ec88bb11f10abe508850d140507660b0863f046624440ec84e1218616ec15749119176202a487c0f3250524362c48436921719842c485f128ae2da441983030fce47941ac4909a8c21b62483c8eb06920d2c52848f991f22416482834b0686297a482ca81067e2d72405c31110160c441a1834915b1240e18981d90e4923fe189944b0e4923ee3c08a2091f3289c9af89a091ef0d64315835c91eb19f45e848ed939e0d1c4d048eb9502289c1a28b08858f1a2c16348e78562095a472c9a9096a267a230c45d08c1238e1a68fc891bf27b44ec8339135523764f48a3f0682269a45cc85f1171236e52a89e891af193c9b148d594aa29941a28adc91a7173c2e989aa91a30d044cf48cf96ca2b8c1a18b26919b44044ea8a3f067a27a2465c68b035923260fe82f68fc704f43f148c7a97e48e2462c31306b1230ea6c824303920b8a460cb6513b50dae1de83b706d50c6618c831700f522ee86188ba917f0d2c52548bb91760a5a45ec341068e271a45dc4e3273213841eb88bb24f2468a292c679244e1a82233c3131f4d0a5e14b8466878b40941e245178cda1212233c4670a4a146c28e8f1e88cf3a3474985191d090a5e28b829688c7119c231807a917701dca5845259e4a1494798429791760a5c74745178a26145c28a8e82917714842918f208c53188c314460b8a3a148c77f42cf9e7e049c3058838815302a416748b98eb627e243dc87b04e209d46ab487b90f6356245bc8b704e209d46dc48b79b7609cc72548b380060fac1f28c348c5318a42e545639e363cec2b18ece91630f1c1e18638915f181c21c48a5878e0f0c31e48a380060eb41d08d2a9143049c0f9c1f305ed227e2e2858d09d12276024804f0861226e0fd802a91331dbc2c348979e0239d428e8efa8e2f1c5c17d40bb8c1202ec890446188c201ea44ac5e32835224e09394b685f3194c17c4891898a1c3a447cde104e209d46e941ab83563862446c595095d11de093819881c7038c23b45a587ba169237fd0c30ad5186678a8f1d0c323b7a0b6c16d0dfd222e9839361033d022e04584e89113175c17d48838cbe3faa081c67b020518de31b8f4a83731c240dc47018c0e1c02373c5d30dcd09362e794a481cf081407340b7862e02da021c0430499112e33d844a80fb198c03e45758bde15d22cbc6750b2d05ae0f8857b16c5059e0b58167187111d61e180ed08e9082625783b9072d01fe104807e8e5f020c397487b84e63622439c66d0d691fbe0c78ff48fcb3cb48ca8ee68f8b0bdc3b387ee8abb1f942ae46e18dc23c946d183e71e151dd67f28fe702f91dce2aa85530b8a16fc59f46118f0249021a7c611069d1b863708d9707ca366a370c3e907d63c12308c7750ee50ba62eb93fc83130ba473541698312184470281691bf118460c181771bed06260c4817b0c21128634086d90f8a12820c5c6e10306062a326d3770c9921be8e1861e90cf0b5c4e3481b9f7a))) (q (q (ReplayFast.packedGroup 6 0x1a745ef85830aa22f745d790c31716174421f94950ffe516c0468ac883f3054c15780570d3a0d0c5a68b3903e22d3c41d85cf0cbe160c0fc833721862caa0fcc81f1e8e40bc41387e70fe219fc2b284172929054e157815303f2304c5e48c190bf20f5460d858328ee3f744018c192186524c5d141f980ae0abc0a981f906862dca0fcc343168e07c434e8b770cbe51dc3f6871121860cdc59b408d836e46148068ff502ba042c2e085c9011a07e42258353050d054e157832d02a60dac2018bc318164f0c369436b80ae2f0c605837d0a1a0daa0a9c32d055e015c34e83bb168a07c40a98b748777015c157832d10761a741dd840f07b5112e27b900d218618fc2a385490b9217040fc8471051d103e3c786d287b720ec1dd850d181e515c41887d910661a041ed86750fd213dc8e98bfa87b70cec58c43bb978a2ef41ed83bb28ae20c43ec840f06060c4c9ee866315f50eee2a885830d021b0424d849307762bec189840f92523fd427b900d218618fc1e485c90b822dfc2e8808d158a0d341178f48811b07e4143808d051d0eee15e83ba87b7160c4948681100e15941a68fdd158a200c27b900d218618fc2e485c116fe07e42e8828705224f1a196c3d5055e015c1a1832d1682100c7f6865f105e1c4419b8a92865b07c41ed86d30b0606dc19643db83e22d0c2c1834b03ea1504470845512062cf40e685810c7d0dae0db870b06d63c6a1eac69d00ad0dae42b839d1e820e6c1b5854a855f0abc02b432d88062d0c2868fed10661ec42e784f7201a430c1e48b3309e610fca458e9286230cec59142af836e1a5480684f7230a125c0fd863e83eb0d241a18ad480af07d4a7a805683eb3d3c405901300ad064e37a911880af094c02b8ff70621015e47c81f50622289c508805703260abc4358a2905620cb45128f4b057e1e045018a1f1442112c7f6432d863e1c241ea42af83ea064c4f18311144e28a4508868108ba26e4a4082af121220cc3f4844f081e0cb41ed445d83ea28a45088681069a08bca0a88331e963fbc1edca031452288c2f88a2713ea10cc2a78a1e832707d41888a2714522844340886b02ba16341ed85e5056243e41fd8e970c7e13ac51489e313720d340c9941487b707d40aa831114220f6c861840e889f17ac11882a11f46097c50f92632745103e5138a23145223bc417871113c61a044fa840f29023d8c4dc84eb014a191c85c440f93ea28a4501874517ea23ea1edc1f513c60c445138a2914221a0443582af290226e41a69415120620bc50f86ed0c7d0c461ed8f4d06210fd632b86b687b7058c188c1f506210cce19986532051042e1ee83db021600aa18ecb25245907d67a781f480d7174403541f584a607d20a9c5830da5047e345831b0d6e1aec3b786530b3a1774227407387ae1c047b18f4b0b361a540398599063201ec08f81530e36120c39c41f5863a07d448282ab01760b1c891431d90160c744748b4916be07d402b890507ea44bc48188bb06260ac422a8a25022206d40ed8b5500f614040f881ff0afa0bdc369818d1e962cea1fac90510161c2418f82b107ab0fd43ce431d80ae07d41a18bcf07aa103c18e8a2508c22fb45fb845d179d118634a81fd2891103e02b81f506862f3c1ea8bf723f228942078bed08bb11742be8be688bb253c36984611769103e584866317ee2f3c340894f00ae08f47a1935d176a438c1539149081d0f565fb8681129e2b341a6941510661fc4482880b225e240c8fc831305621154088810f144a22ec0ed8be7036a01ec2808bed03fe538417b8bb50322181c1ea845d0869140630186950b324dec1db935888c30aac061944f08a63e24230440fa31a15e4a6986a109160c0c92088c887eb177435d431d80ae47e20fac1f516be0d0c5fb41f583ea103c1fa8a25063a1c3c2808b5d03e2173c2c1880b057e53c45aa82910e6e1e4a280c40f07ea28943878343179e2fb42c186d3176a2414405948129e22b345f3829129ad103e3c0880a87eb0c6c345876f10160afc33a80a3215d0f3e2d58f4a866b0e249fc4073a6264fe40fd838f0b55015e0398057002e1814511407380e653d402b426f8dde3d9a039c0730e52164402b80170c0a07d65f8834316b1015e1378ffb00e60cd402b8f4d03e90cd6039805702c607d60fa88f8863b19e447a42bb8f0207c2137c25300e61ca42c880730e1e015ca68880a84830bbc14241f59176202a0c9c82f0e22503a0b6c1f52379057e052858d0575029636f8f5b11c5028e32a826e80e7015c03986ab0d620d72039c15f02da015c8c2831b0d16028c0528709056a12fc03940a582da02941e190c3234902960af877300ae0c6c34580a3245a0292051d18500ea028a052c15f0ee61a2c18d80a482bf0c6c345887304821a9c02b868b02bd02360468192861713542c5424182da0584120819381c2064c1e780c48483015c8c2858d0b221a2c7c480a5814a44b4322880a82db0c6c0b64145a30a1c5a051c1452886028a0b6c05706b1057e8c2826f02bd028e0a2871b035a0e3c9fc405780ae0d548cf814f0482207402b828d06aa4c7c1a8863d0e5212c42c882c706163d2c27180a308fa0abc0b687848617053c40e931f0c7a0a34394840f031e06343168618858f430c8b6819684df19642c683f484830c6c02b415f8d1613a42d290ae80af) (ReplayFast.packedGroup 6 0xc3c16784cb099a162c19b42ed89fa0a7c016870f059e1abc1ac42cf902a00e214fc4250071095689d802a83eb193c25541d38e821c3a0e2c369038a0bb20bfc41708363792090c693111903160628243085502963dd8e0d05aa386a016c605005901be1d7871c805b00e4a01812724323cfc7a790352356170c1b886ef03ea02940cc93ff272252dc03787cd03a6098c221802d0e4e4402052c1f500724864a0181210dde0dc435e8f3f0bda170c8d590351e9e049c34781a1036a0d541678fdf05ee206c8c986531cfa12ac3ae888b0962123420984eb014a28945838ae9160a2bcc2ba8b08814b05fc29787df0fce440405285650b9e20ac30d41f580721bbc79f85c3206a3d3c90c8127280607d49ff94b70f9a098c1a241f58dde3cfc2e190351e9e049c1aa82cf05ee39f41a2417f8a220a7c88b416b828e431a081c60928390266284858f11e100e6129803908960264081816b15e22c0c27891ab15fa18148878aff160211042ba90c315cd05ae08180990072112c0b591ab15f62c641be85070c0a443c58f8b23002e12d42c18f17233a3cca0b5c1030132112c0b5910f02fe141c30284030cbe12d484f90c315d905fe28384f10f2a3d3c1a18ade82d700e422584f1020602648d58af50c0a443c57b825515f1040e08183491e9e151a081c09902d60d2488791ab02fe112c3028c0b08060df42fc84b502062ffa0bfc44b02fe198c25a806d0d062fea0bfc44b0c2e303c8618b9f06d61a320b5c09900720d242258f4f0c0a46ac8878b4517862ef45e286c3057a17bc2c186630922200c86186fd16fd02660b580991606103c7bf854a82d7430c01c809902fe2bec593844b03ea2b8457d8aef079610f42778fed17ea20d458c87131ea612d459183f7163e17441dd816a83eb2bbc5938fed10661ec47bf902714b105fe86180390132112c27881f506123fb4419882f106a1ec4388871321f62bac27885db02fd0c2626d837483eb0d2c0fa8f7f149905fe7c6817f1f05026601c844b01320c241a48baf21862f845ef829b10661ec45c5902714f23dfc2a343098072112c184834901323d3c19a90c3062212d418e833b16690c762778398861302641a480391836233c225830909d613bc7af8ba28613112c5e48507096a3dfc0b18a9d06123fbc5d14309887a40cc8134099863a152418e832106920e3c19d809882d723c441a871310661f9c3dc87b10bfa142427783ef23d20e4c034905320163d4c81383ad008e084c06684b721910266225809916e20fdc0f8866d0612117204cc44b0a1223c4419809903e205ac36940998896026422ed0c31669026634387e70f6213bc2e8806b20163e3481385b70b860a4404c826314d10e3e01c831d06920cd619d8b4486430c7446743098d1a15e4568428d8fb246342bc902a84ab12d43784039a43200e2116c6c10bfe08b43fa415f8cf2197c17840398b2600e404d40a596460d2c52b409b9e9e0cda039c44501363c8c9c28da080730a342f2860700e63d5415887030bc22474855916104aa088c01c407386120a340af844b1fc23d2ca79832102aa3f84a4082b10c0e1a04284807308ba0cd41a18aa5014a1b7c32384f2866b14243408ae1153e197c2ff84f30db101ce284868107ae126c2c6900304660cd47f094810562181c24b8663069213cc36c8acf00e60e3c39544f3896a20c441a87d90e2640aca4d8526892f0d241884309851a3fec26d428da186164c7f0830902be520414683218a921572146c44b0a223d2c0b0815d02aa1c3c2848f6309d60c8422e84b50f1a0a3416384f288bb2b7c1a18b228643142434085110692140447888310fb20c4425a86632056160c3c68b610af22e5c394849686230c445ba43098b26136a0afd0c308960c240af86450b020c84207c45d081d160628483d70e023d2c0ae916d0e1213ca2b2c3450ac913ce6d4817f030a3a6491b8e2e868b0d1419d834914d10c8638483d709361c0430385e50562247485485dd06420d820afc15f0c8a3d2c0b18337866e13cc2b2ca59067e2b82279c343117d0cde1a48337068a29a20afc6450612112c7a58163290213cc0af855d9606152e1a18ad682bf3d2c0b181550d0214242a58aa515c223640af454b89e244041a1827f0cca2b6a279c3091e96058c27985498692151e19d8b5089e752042258f4b02c605543408509069214044788833106a1f9c38994f3067613ca280cb7115a60af405244f3966a11148f4866d0a4e15e4227c4b11f9d0dd622783750692296a184c4f30c8a3d3c18444f38c8a136e7bf88ce89b317342ae449b8092013c45744978d2a4fe4989838f113511c62f9858327d911761a4834b149d113e59383451539112e02b808d089606dca2f85908897058c046440f96060d1453c406fa4823eac037939087b708f40f843d58b12211a046c05723e602321ddc34d106620bc3d8948d0f160fcc32581731f910dae3c793c4866f0cec19f8a58866b16ac274432d8b320cd2157c65f0d3d08f634a823c83ab17bc2c193e30aca079c1bc81d4811b015c7c9808c847b203411e408d80ae0abc046411f8e0e06dc08f831b210e136c26c8898855f13dc0db870d03f346142a38549099e134c2358587063248020a9c6792829023602b8b4b02a602345f0834316a502360a982af00ae07e45ec8b5117ba)) (q (ReplayFast.packedGroup 6 0x29c2b84075806201542ab80e303c6078403a80d081c7001c119803100aa1abc0b340c785c61c241e185c70b72155c98187cf00e22f02020ccbf01b2341a018c007046611f435786591f6604e41e185570062078c0688709258900c6001836d000e08cc35586af0cb211f47d9807f0aa6155497a8b2f02721c2c38480070d5e4b2c35588a30786005434c8003006a4c0c07187cf018e010404e80d9026600c46374139800e11f400382330d56000c1b685b90b7e18e404b86af0e16005432c85530aae15547d9807f25ea2cbc13081e1042e0b9432c8fb300060db48468243258e000c01a813884c3001c11986ab0d5e19647d985b90b7e18e438580152596090e4e489d5139e49ac2228d3882cf40b40a58659053d034e0b380d2846708cc32a865120ad08ce35680068447000c1d083a91a45074e00b89f882734084099c133027231ba069c5c70b720984001836d03a5027604e82cb000500160028caf01a630920b3c55722b9025e0028cbb01b632ba020c0470082314a00ac00306da16fc2e286590b72154c2aa82330486025c0b383c3005a3dbc18f82230e1215ac23a826b082213140878b2f002a10e2111c097005a0c7c32a865104461ad482d85dc82cf025c121865902ce1abc1ab802d04fa0344a14903084fb090c0b386af0cb200b4171809700060db41358373227a4acc0ed84d5266909ae32c825588fa3eca0b3c0970caa16fc32c85570ca2059c1a8802d0d6a2e6417193a729dd059e2dc81668447090c32a86590aa6194411186b482cf16fc32c863b04fa2f6c81840978486095404b40a38e321db4135409780aa090c26281670b8a1944051804900be025c27d846e84ab17148c14167848619440b386af20b6028a0b3c02d03ae090c355823300060db42e285b904aa0b3c02b829908fa10340b3866b0b1a352c45984f112290b3e12186ab0d6241e214cc02d04860a6412a422385c6088c788429980060db42e2847d021e0dcc92584e684ab090c35586b10b7e19642dc8553005a1cc41448f111a1218ea121c0070caa194412182550d71090e00386510caa090c35b802d0cb20d5c1718223053240c2121c243000d0b36384926884fb0c540164007800e08cc2a9850f0ebe09f448d82cd0afe430c1e242cd8caa4aa45d58f35094e015a13ec00704fa143a165ccab184a1564661429f85c63eaa13ec3151f4d099e18d927284ab0d5485b424386aa1954883802c846f161c5cc423389a21c2c114c6550ca21f1a0b3c167184a32fc0ba8c9684333efc39282f70d2a50420e9c97919fa069a0c0c06500c653e20b3c1671946060461141c7843209f40e3878103fd072648f87be835b03ac15c419d85ee0b340ff4023804a006c01182370c01065e7f793ba82bb100492e40fd842e0bda03ac07100ea4a1a01cc82100ea206a016c02d036a03f40a68039024e1a5c18b80e1895e1a6c255402d807203f416780e1005905165988b9d069a2b02070c151044a049c0ce80e10d363f62016c039024e067401687630331049634b888882431e5c6c181851c1103f607e8039024206cc0da81270d2e0bdc7bb84c30249048607e8039024e3f7c17b82c90596539c0ce8219050204840ff40fd805a0d6a043c7710ef500b6043802d00720d5c1a982b50556049c34b81ad012252da043c039010e1a5c40a8fd91ec613849cc8a7f07720e5c1ee863f0bae07ec802409b8ada128a044c0e90111022e9208740810f00b401c809b036606d404580870c42189c10e87670782159c45884a70952193c8954087807200b407e808b009a026c0a294c1031e06340ae8161010e40f448381c70c6e04840cb4087805a03f401c809b0116051426f816102ba06340c794c1009a227c7a7808703a618a40e38243024207220e9c02d0e063d3c0438911066d05162748f4b12324b8440a40fd8072049c016809b036606d404585e3007203f4310821d0ece159c45884a881fb026c016808b06aa06cc0da808703a63fbc4c3804d007203f43118463042e228401688051e9e00b40b08fae81fb178c31c81450c0603f20e9c5e308b2502c1e088948393279c4888233032e126c457838d079d065e97080fd03ea122a07ec4790aed022e01c812703a5021e04d81b5005a00e4045818f22da4d8404393710bc640fc07e804d032e08741338814832f241c9bd88231cfa180c9f240fd8136022c0c682e68117026c0da81970072049c2028039005a022c0e4809b036a06cc07e822904aa013410e87670ace099c191877e84ab0a14a3e9306845300e4016809b036606d41aa808b0392074c10e87670b321a5c0d641d385ce026a045c08b258107261c2802c81fb00e404d835501fa48da04dc09b08ee00e204dc02d013605840ae80390e120b3c23d84c306b208a47ec848103a5026e016870d218600e404d82cf04aa3f6204dc02d013607244884255885241b204dc02d0e06026a0e4d0c30391074e2ca85a6839300e499293fe828b178c48c840c805b051427085bb1e8a00e40a284e107ba171414f9399005a1c3c18788150d4e19ca0a2c039028a0a7c016922f059e22443648668828b13f40a2818d053e00e401681d2828b0c2436486cb05da05840ae803906a6461444f81270d2e05147ec82f7033a07241c892f08393196c2578255039210aa184c2ed02c60a7c01c802d0e1e) (ReplayFast.packedGroup 6 0x4cc46c7402f9dce14fc77184950a723b940178e1922fa394c0ba8d8f030e097a017c14306ce045401782b3267e1a4c80d402f9dce14fc7718495026214e47728dd7005e394c0bb9164805f050c0768147076a08041b3804f0a723b9429f8ee31dce03eca6081751b1e00bc064804307663ba41fe87bd0782109c049802b058a403c0e5417587fe4cc20a1cee70a7e3b8c24a81310a223b7c1d287ef1bae4a0c25d841d0022050c3e44139a64a04e4983415d8ad23b0204fc15d1cd102063d0817501020fa43a8809e82bb06841af4001a58206a48d0815d0bca00020dcc51d0a363bb2059c1b909a21c1c18d804b009a0bf2005c72d0e42002c05940bf866e02fa14ac4d3099e161a144cec921a2161a13ec04b216909ae34480e8826704cc288844b13e5096627b8544826727cc0998b8b005a3fdc1a18b2a826719145c48259171a19e41358703170e04cc80b88330fce43c453689f3005a09f4595823b157a1b9c2c48b8484fb27cc878833f14d904ce4f98b830a162dec0168ff702662caa135c26b1efa29b2135c9f304d63f0419f8b2a84d700b44f9425993e6116c016413393e6164c1a18b8a818b1a2409940c184d6271412c89b9136203044df80c5132a0d0419c89c3135e191413e89c0818b26c406289af067a43c44e140c5818226fc13589c504b226e47b480c50512270432289c304fe2db44db4289818226fc13589c504b226e413ec67908aa2db40e689bb136e12d41ea40c58cea09644dc84eb08e6270c27690c3136503060608ffb1385030613589c504fa26dc34080c110621f647b48259137203144e084b50d460c0c4178711136244141a0833d136626544d782b1120603441ac818d1fdd03164d886450e120c6c4e1835b06820ac44ca40c184d6271412c89b904fa26dc28486811082210c7f686d9205e26d42f689bd07ae1c0434a859b065a0c64374807b11ee48c41ac8a631f1210bc15882c90182031213ec9b116da26bc19e8253138509ae8cf869104b226e47b494f5138609ac37a86f9138226fc8d592130b9e26f44da867b0b064ea4a52426ba33e09644dc826b136e12d437a89c084d753d44e189b116da0cf44d7425984b2531c4db425984b22d2c4e24259836e47fc4218259137e173c13589c11f2626d4286890b137509ae26886cc84b306dc8ff89b10e1a047c12c89c11366483c2ed86c3079617f428682a71e02353c194883281a30c4c10c40af81a202ba108c709063e0842133c0c7005909864478eda819f029c50e867d148902fe05f88de801b033c20c800c84bf04c48bf425b8cbe486a12ac6070869090e3628337017d08dea3f901508d611a418c423385420d7a114c51101aa112a111d4130ffd08461588362841b0f2c3d891e080471f9c07140018002008a044c0010111031600080c482d700040b541e38002231a0cac0010329077e000840683b70004a1141af800220b20c0c001227d024e0008092811f00040474169800212920b3c0011ed904e6000911c82670004857412580023f0a078c0010b9503a6000865a81c7173ca4a40d98cf611c206acb6d0059034e36c902f0d022852068c3430696299a063c001052902fe45e8999067a265a05dc9e1067a2732057cb75067e2a62022c65f28ce20943ec88270fce173c37884650aea4f1c9ee8045040a111c09e806e815317bca2c40a78cf252ea04ec0012421025e32983f480ff096c9dd40758ede049202ac3e900a901c615180ba80871254021405581aa12e2020c64d02d100d63b782e8806313dc0d74015841a02fa000d4210002195444f8065002a00c429a8a7f232d00c60188015113e0d5482d4015913e13dc00a4031913e1e1c0008181009e013402585531a8a32544bd87cb1a5900560008181009e013402586550aa629fc3948c51127624bc49989350afa4bac4c64007a0521682002c1f1134a0d0451c400180020014357905b113d001644f800520b50006114889f00020d54166891a800b227c030801d002a0c7c92c884b02260012001c2110e3d000618d905b00060c6c32c803105c616cc003800102960c2a018c0012482099a000c0550c8a13ac18d80031a124b2c32c828900620a4400a87090dea00042a989d113a6276493589d50bee3bd2018c31b20b6001c26b80030caa194418d86b5000e0f1c11b400598fe0b6c66e400386b20c7c00381510062000c1b6800506e60b8407485b90caa171c92c825f072a0154002c0070cb2010412a800708fa00c401a84010b8e16e4131800700e21aac2ab81e3013a000c1b6804100fe00141ef80150aa6155496581330e124bd41e68b2f24d634aa038c3630083171c2dc8031006a100413180070d5e1ac4069403580620f7c003801500060db42df86590b72154c2ab8555012e1f0c23e92f5165e088c0208fb300e21aac31c807f006a4b2c0f190ad05d602a417280f1074e52e41fc407186c6010600380150d5e1ac42c28cb525ba010201ac0150d32000c01a926b1092342c06c8cc28083000c1b68979145900c6003865904661abc3858031018e01d2018c00704661aac2a98555098a2cbc45184d709aa00c402a86af0e16005434c85bf0cb216e42ab80970c7201d416882e3021e029ca1481df19be0b9403880af008222cc4fc89f513ee30042918a9a8083000c01a8040814f03440ed92b300f6)))) (q (q (q (ReplayFast.packedGroup 6 0x69408e88250fb21a8c81582151805047608c8aad09e20472098c119155a13c43ee8711023904b627890f68233144408d811882572ae490c8aa8823703540604117956a045c4bf8aaa822f2ad408b80c1005a2ad48878ab902362ab428484f1023a207c7a3902f0575047687d8aae8237144408c8ab5036e13dc26481b08233023406041178c8a2ada089cef90c1639ca084c217044103f617f80fd04b9041e2e685890cc217c433c82bf08aa10dc0e6945707aa146426c41058a1240ac8a4902e82031a44a2440f78fce4fd207ac9dd13360d044fe40f3831206e43d440ed8bfe1b72072c5370a7614cc12c40df89a2430c7c984f70a2e1b8c2a1400180020a22064c001052902e60008236816b000437440b180020f3a04fc00103b1026e0008318812b000425f408580020e0a041c0010b5d0206000863e80f700042824077800218c2034c00107f5019600085a880c700042cb40618002025202fc0012045016e00082a880b300042c3402b800200aa02ac00100f5014e77b860b1ce1014639b880280030004189876e800300b4000404f8be221ba026c735248d01267c086d8801b13b42ba4001a30a014c027804d00923f643b7835506a20c6c028800d00020a1413980c080a706dc8c2405190c621dc030804d00ca21ac26e84b51d99012e126827b00d1010e2f99498807b466c24380ef094d00de33c9205248d00ce0ea8fdd1006030c01993c7045651d2019c5510bde160c0ea87ed1fba1fdc40183c91fad007e72184991e2900762ed85fd0d7e13b428590c1104e207c3d887b91e8e3e348298fdb0db2074413b86490e29006e01689d6802712a40fa947b0909003e2628016801b00346ee804b1b6e017c00e801b002602b400f80331b8e04b40bd81831b6637bc0a48043001d00ce00f806100ca018c02f801312ce00346ee804d06a20004142888f06263dfc453833b1159007e030806500c6017c0098967003602b42f5801d003e00dc089884b1b660b6c6e684f90079003e168806100ca018c02f801312ce09140068ddd009e379c0268dd305be003c0198dcc8087100408240138026371c6ae8061003a00dc0898db302f2212c16d90ad1b9900f643f833d1efe214201bc00d06263772009cd5d001a3774026801d002636cc0a482df1b9a09441a88001050a09744478886802700346ee804d06a200041428185111e210a007c3a1074a378c23f8dec801b012c181876a8003027c0008ee6801300b40604001800238f400780371dc6053c0048e5301ee00346eb804901be004c34d807b1dc23b7c1df849d1dba4c8c3d5874f0239003600480010162067a004c0371dc6053c0078009031e375c01e8ee10836010c70c847d1dca11fc00685151dba015c1d4848f098601542168d8f1dbe013c9824043831e375c01e8ee10836202401b8ee3000238f4007812b01e61e7c76f804f07724cd46c78451265500f676d818f1bae00dc771814f000238f400780ed07861a6c1d8807b1dbe3b04142849d04f23f6445a4037800238f424a8131001e002401b8e5301ee00f43a3874f0ea61f440d980431dc203b40288edb033e144c772832b02ae4b0c6c74043892a14640804037800238f424a84b1031e375c021805300b600dc03b8147029a386476b81c9101e0e0410a879b0e963b7c77481c10e66026c2b68269102a0e6c20a80b8806f0d6c01b94c100121fe4750820f04063ba4760804d04da3b8428c80108087000471e849500863b5c0a6803729821fe422a40518962015c25d827d073e01ea01bcedb031e375c0008e3d092a12c40078e1901e600dc77080ed00b201ec1d8827d1d820a1413c88b48087000471e813102361d343c4830705a200b4a60811680232db402b400fa6220c5c76b4001828200440078ee101da06340c88dd71dce386472980f500b200040418edb00861d543ab873d0e66041c0288135261a057476b40019ca6386400481710356000477240599c320e7c1e183bd076e3b8c76e8edf026e0d9420e849306fe1e8c39d810702120b44016404382b2394a007c18d1ca6004470c816f002238640c68e5301ea003c773402f84ba11244764011861a0d6a004c009013d003e0c88dd71012020c20d800f0169002627b80091c7a0634271400d87be0fa40214009813e14440048ee10022394c07b800d0a6a3b9c7718495075e4a0a006c0090a8600bc70c81471dca004472980f700123b842888ee70102363c072800d1dbe0ee434d80c900b2123c08c8085264904667298dd71012112c397408587723ec4042847f10d103260728ee1082a106c6eb8085264a4c1c955823102da3f2c5eb935a80b303dc9a387d50fae1d243e08733023201640289153089a375c1ef9324801b03dc1d18417093a4d1c3ea87d70e921f0400681191bae014499e9324805f3b9409580111ca603dc0b881070e861e440048ee10a223b9c8be84f5093a0f7c1f28edf01de3b72008c0091dc2004476e818f1bae20240178f930192386477385430f3e3b7c26090e2819300bc0088edd001211fc2a1402f80223b740048ee10a2214d42418ee71dc6386424a83af121d00460c780091dc200bc00883a90a22375c4048798805f063c6eb841b1dcd00461ef83e700850026288853f0a723b9c7718ee5026212540178edd07560024729928300220dbc1ef83eb0087) (ReplayFast.packedGroup 6 0x1ec41f8882f0e2213b402481ef072612dc051401f802602644bf886110ba284428580331e8e04aa009c253001e0f7c30b846d0132040c52380bd0d82142c01e8045003e34cc021883311e2004c50d401f808a040c04c8253001e0f7c30b846d007a291c05e850b0cda0f2c2f981650a2e01ac29080131436438c4788bf5106628e43dc87e70d0e184420f91e9003e12642bc93551c6d004e34484e10106004a035c1030132094c00783df0c2e11b40228a47017a142c790404582060264129800f07be185c2368a47017a142c36083cb0be617442628a1b0d0223c45fa804f106620bc51c87b90fce1a1c03584230c1e03042d882751a1e1fda01eca47017a142c2f984eb007a12c426280490d02286a01ec4eb148e02f4285887910fa19b41e585f30ba200f43da87b90f661ebc3ef87ff07260fcc295946d23d2531430f403d8a160f2c2f9841f06f202747e78fd9001a15e43d288f0801f00f40078192807b46ac01e82531696040c04c83df0c2e11b40228b6d1f9a07b2022c48f015202f44328a21008a13aca2340a98ba202a425881070b0619ec9ea88030fb20abc34f865d0cc6076c15f89d8820f28e488288270fce12cc51540a98d1e0f2c2f985d127c212ac1bc80a91472441441387b9083e28e4882881f0d1e442c06081071e9e146c0f88d2f28b502a633d80a8820f28e48828f4f0812207c0f88cb928b500f61ef8617169611b404c83cb0206005c08391ab023a00f4508411d823a141c02b411d83863c8425a8a20820f2d2c51291ab0132286451b885b0d1902a62e8858301521fac9ea40f3a31a274a021c3cb0be617443d887b90fce1fcc1f99053048e010a06fc5b1018101361a682930099026604c80d784a6283204cc0991416040c06f8a0309da15d450380d72356283a06bc09901ae282a06fc09914162d2c50780d78cf2040c2e88f4f13be037c06080d7292a200c19e89cb057e1cdc50240df8132282c081834d23b6281206bc5790b06463450340998132185c268870b014206ec06f4099a21e283c2f886c510b2215408185d107be185c2368a0309da25fc500868111e2142413f809910663cb402780490cce068406b87e7052212c44e580e30ffa15e43f180f28207041c21f8103233e283a083c43f0206283c1ef86fb10bd040e083843f020628045b683df10be10fc08381031402185c2124107887e28341ef91f310bd040e21f811d0be2040c50581071066197ca3393951409047640f8f47020f10fc0818a0b0d020f7c42f843b0ba23f940db845704b2277c258834d0182041c1f284211409041e378825b27d6281a081c3df0d3a217a069cf6313bd01567f68054817b094c51340bba31a28e2059c5ef23e1014625a867d00a20abc4098711220a430c4ff40518d3223f434a819513b601440b1890080a33fbc7a589ff00e6283a006c00d142e029c3028a1c801b003450880a7143a005c028400d816628640538a1d24322804220800d218604ca059c0a7221e2872053c05b142e3fec8618a1b13c2234402d8a170266029c08180c0814f284c332805b142e27841a68341067a267c4e685e50562029c50c87090422424c0598a1520762842053c5db13c20cf44e6834d142619940a98455106620bc0e687e9291e1c442af83e12171016e0258a1100b647cc50d405b800602ea02ac055000627340258a1113c206dc05d8a1b0e0a08cc19c899e80ab01547bf899e80ab08ec4e68055068e286a02ac05523e6284202ac1350275014637d81b70141000e02a8a190daa033c15f8a130b9a000c2c4805080ab012c34e8a108007094c50d85cf05a217c436a885d10c22864067858908aa038c30e81cd01b60f541f683af0005012e01988330096030409a8a1b00aa3d6405d404b806620cc3f385f10096278402d8f7f133e0a4ca4b94170265016e50d80330096278441987e71efe267c3738347139a19d404e811d10b5012e0258a1b067a273402ac2bf1426041c0a6404b869a191450c8f61026651c4509403380963f9405380330c8a286a019cf4f13c200cc0a180c0809700cc09b80c0806717c40a3803301a6405c098823d231a3d0c0fe8641014e286c500857906f2463c220804b1426273409984d91f46073c4cf40338d82142c36b8a010c2a23cc9ed80c3047a0edc50a94811f12114c4cf805500b6174c05e828500660bcc0a6c1811431051ea3586db0a16285411e8a0082870d3419e86db139a1e0450a413b8be220cc09d80c10262034c2858593140104ee41986451432491c09bc34d1e9e2782098c23d14020a6c0984135826a285409b87e723d23d8409941358fce04d48c68769026504de2c18130826b179c30783d109fe03c411c80808263191450c412b89da057c22285d10be21f6c3ff85270a56187c30d83b30276035c10984bc807b443c50b844114320036a7a91ab1436003450a40138026490401e411d8d2a059a08dc4410cfe142c5584119857e09aa08bc43d0b461f8429340738cbe12d4283909e80130304095800902362aac08b8119155a12d408e8ab7295e2acc0398ab929922aba039c11702322ab4004812b023a2adca578ab30cea046c55584b50dde09bc00b91e7149201cc553412b82322ab408d8aab0a0e1424095411d8262046455684f1022e197c00482d102362aac25a867d115622a429485270346)) (q (ReplayFast.packedGroup 6 0x12642f282650112390a031c9c9079613dc2bc806713a6180c031919b090e03bc2b740638af2017c4ed8fed10661ee428685fd00c610ec20f83792881018e2a6850300c5019e02f89db1fda20cc3f894e113a1018ea6084e880631c1c018406193aa000c030908b139101864ea800313923f444ea80110d8a02fc4e889c71396017c4ed850b000627245d0866513a63e8c06080ed105e1c44030946680bf018c8cf86f500361be44ea86fb0022017c4e684eb1ec6274403689ca80c7467c37d801100be273437a801b096a19f4a7a89d90df227542e7825b0b12274202fce2d265a1be44ea800300bd0186276805fa186272202dcfe1138e0d3406094810c8a02fa02ac0f30181013e4fe8003147d012e38480010096013c8fc88a50169013e000825680971c2418d868b0b3e21ca023cec71db209cc6ef40438e1a02e201cc62b03c500a60b7812880430d6c003835c802b1a4401c400186361c243458000800f001c1ab919e800f00540db83510522001c016867500520bdc9b291fd238e11540f3869500ae071c39182ab05420a04141806b015e010c010804703e2160c9f18fdd100620c40be88f10ba6173c53c404786860cfc53c8a8f11e23fcc9f1402986a2009611f8235058230541714007802a0d5c1a880b711ae0bdc01480250c8a1b3c85190291ece013c47f82eb00fe03fc46d82691192001c42d8eb91be61b446d54029847e3d640ce4025802a02dc05a835105ee06dc0088357008e012c158805b1182233401281ff0d2a0bec02a81ed00be019c0064025919a00a4012891700ea07b4006805f896a1424a64930880b7240c10c404b91fe02fa023c01506a20bdc1508fb500c100561ab81b701d6050402f8015008e0644008805b054a0aac15088dd017e2d6c025812703ae4634006850910b63cea030c455017d016e0db805f002206341ab8015008e0d4403084552482230402d808480c306341a8806100fa03e4031924080fb06dc02f8011031a0d5c00a804706a244bc4608127001a142472e8f011c5e3bcc195886680c3087c05a81b700be00440c88357002a011c0a080eb06a202fc15c912f043e012c05f867505ba30547da8029004a01841db850302d2095401a839c80c32d6c2b980050ac6016e28481270019012e030856708621bdc50689df06821502023c18d1e9900560c68f4d031a0d5c1a8807d00b6005415081e502464e8400cc10b09d1005603e835706a2016c00a821f05d60124027401580be030403e818d012e06dc008835706a2016c3228085002a00647b3808700b900660608191008e50bc0d6822700320264284812700950266a508a44812f0d5c1a8805b05620aac814833303ca030402e8015010f0cac1a68dfd1cae0b5c4ed40159c423bac75680151cb1021672e8e2f1de6005475b407d86ae064492086752252520c2db85bd08aa01ae10f8fb5051e013a02fc35721ea017a02dc83700b5017e0168351225a03ac0db818d1e9a0d5c03e88f90042049c7a582c700d642cc285834300bd01f607c802d031a0d44031406b8eb23972031c06309d1019e261838b0959017e1a58a5c80b7520c1614055812e194c32b80850d69013e1ab8f67205206b2024c64f05f100860108a6b06862a72023c8d511b501160d3833f06962d8a021c04306860cfc54a404394ca0d2c5b8403f9f7a47ea01ec087053900ce10381bf05aa00fc3fd401f844e017a009c209095500460088f4f04a6202a007c7d90fa619d48e940038ba2040c04c82530026003c0018a4714863d3c4f6801f018200cca4a87ff1e8e0a6c02a94c7017900ce2bc85830175007e00982530006290c04c810d1461000e12980130006007c4d480331efe07b2019c03d0006004c04c810316da28645fa8781146d007e009800310ea21c401e80990206010c33a82bf01d219dc0198a25008a2db400f40458ba2013c14980c104760d044f540338be6142c01991c50255010e0018013068e006a001c03d04a602640018043008a090c22b88ea808b142c276815e80872db4001803d04a6040c02287810085011604c82a705363fb400f8a10808720cc41787e70e22038c8828583000a115c5104003807a19e404c81030ba2010c5b68781057e000c7f68bf5121a28aa021c099007a197c122801d0c2e010c4e78425139a3fb441987e709662742021c099007a197c122801d04a6185c0218425003e01f422b930880873dfc405403d801e004c52294a1001e004c5228253013217449ea880310021c448828a29007a26b422b8020807b17445228f7f11822db415f80cf0e6e28ca009c69d0025007e04c850d1fea058c02d4013801e094c04c85f30206004c00f84b1098a00f402b850b09da0124320909e807b1afc1e585f30ba228a40338a1d0a0e045c021909f0a4e1bcc51d83790c861f7c2bc868721ce1fcc3dc87e701bd007e009866d001e094c04c8103003e28a401e8507143a03143a082bf008900f6514804306f200f41258a1c808b019c2e889db248207ac245820d104d010e1e585f3083e1ed43888042807b019c514837d147600f4413804383de28ca01ec6870cda17cc2e886170f621f9c1c9861b06da15e424586b30d7204943fe8148803f004c04c8103003e123c02b80338ba21434340804f1fda20cc3f380e304260f2c2f987b90846033420f837b008e) (ReplayFast.packedGroup 6 0x5c79040938a22023604689dc80a301840288a448073094c01c401f84a6007a047c25316b5022e1298976809f094c027408984a603d2043c253017d00161298004810b094c5bc408384a6233203fc25311a501f612981ec80f3094c5b2407784a6290a03ac253135501b612989ec80d3094c51c406784a627f2032c253147d01861298a4680bf094c59a405984a628c202bc9f100062822023d0c31335011641988350fce1c4ca4a85270af219ba015c02b080500fe77e8f010a3639d2018c67b006100f62f882230c3500c62c180b28057000c4fd402986260082013c1e7049d0096181850b0a49006645c80108027430c00c83550016004c34b900705f60e3416480b0802700641aa800b036606d40099175200e07cc34d401380262db401a802d00320d5400581b7036606d401287031e9e11b40089175007e401c34d81090a7a029442f875b028900960d98b6d1e9e002c00381b5058e1a5c07080fd017d004e5b68007036a514c79f85b70b86430c00980ad04c63d7405f4013a4321a3c8d5800b004e004a00cc0210366006403c800b036a1a5c0704019836a026a005c1270322001c00c8285004a00a4022800b018100a620481b7031a00a4005c02d08aa06dc0c6800b00561024014c02900ad00ae0058123036e015c0c8800700320a14012818d005a3d340809449231e1a54018802d039a50e42748f4b07920f741e8802b272e00f40998047069a142c59c404794f6214c5a98bb10bbe516c3d69026807b1424283885317722efc5a38bc7170229d42ec85fb0afa1b0c11785b5290900c67a580311596141c56340318a12142c561400b8322001c00c8285004a063402280c11e9a0024005832b1b79002e1958e4d1ca2081400540299e9e00f40064019831a048c17a82ef005200c400c4029800e06340db8127242e0bbc7a68123004a064401481f703f602d43c08057005a00d4920800d008e14242839439141e00ac306838907b1011e06082eb041609d46ed82d51b9500a617781270e461c940168035248203041058275008e0b646ed80291b61011e016800d00ae00f628485071e96283a012c047005a0c4c0c68047005a06440db8007036a008402c82bf1f66043c080918f007a019c012403d858e094c030805f00ca244c38781bd040a185c01e81e880170334005833f0ef2039a033c173058e21ec032ce4f02e6362a030d43909d20f74015405f9c9605cc6c44059808e00b417a8194808f063402c8355008e048c17a8195006a490402f80a5038201a4274405f806a49040ee80a4808f06340db8191000e0a140608047242e3d3c0088f4b024e0034284946e80b3001c0c8805901820984177802080b300840c880070481014e28484b516c101160ad8dd104e23752020c4eb01a500e686189ab09da266a01ac02d003500c6164943c804b22dc727402390b64a04201401f81ca1c3a000c01f0002008c15a80250296016404a8030804b00940008023000e1e9a018c3c70a061382012c2b705624eec05583d300464ddc272401f805a008c00084e1056e19d424284890222016400f83bd0a05000601180070e1a027c00080550895000600380010562008c02086330e0618ac37c862f0c4a0d4c15582b5056e0a5c01c814b08fe032c0c581c508161a6c07d8fab012613849cc8b6f00ca020c047823f23ae3ed401a802502261b840578977008a15f40f8834d157d0096205851502fe14740298e611b860d3c02f40238062008c0038025025d017e13c8aba80ab131c2618058804b00b40038f4f004a00c40118120804b0d4c012403185624ddc0cb40238046001c155819b09d216ec2e083d7011d008e27b802301aa015a012c2ab0562001c01088f70c4a00c2011c2ab0562008c1a986250c5600b401280318126230c26f80f08047119c003847d246214c200ec0c7003700747b180230062004400d80610cbe017c4ed8679003a1054422884909d6019c4e684b50a1243bc293852900d640bc36c85ad04b617fc2bc805480d7197c418882f0fb21c44882833080cf00747a5802313aa0f5c0b087010d2e3f64093838d070e026c49040238062004400d80610cbe017c4ed8679003a019c7b1809109d6274c17894670de2160c41385190045019e01880110036017c4ed89cd096a1424a6489d080c301844ec40639fb20e3405840618b26007200dc01d00363d8a018cf930039006e00d804b0061016e0458760806300747c9801b0c8a27644ea801109f62724018882f0f161c44860864700be276c00e8f4b1fc205544e380bf11c6520406040318022017c4ed801d11e2273404889d300b61b6a00ec01d13b200c44e480031ff62752018c01d1ec2276200ed0c300c2272c02f89db139200c400d811f00222744332801d06823d3c4e34031939200c44e6805f13b6272c1bb94c7002100c64e5805f13b600c40088fed105e1c4403189c903de2742031c0630cca2742031c0630baa2742031c3d100be276c4e58fed105e1c4481b86c68063422c4e5806100be276c3408fed10621f64018801b0cbe1c3403184b109a6133c06482af0d4615e4181807725c20d8a031c05f13b617f44e485db0a1a0f2c7f6882f0e22197c85c88310fb220cc3dc87e909ee1a0403186d30d3e274c30189d10a9e156ca42843306da0f940e682490456121c20f89972482))) (q (q (ReplayFast.packedGroup 6 0x182403881af286500160028003001200642f4801d00360cf4a18800e803b53dc0014005a1160012007c065004a01da002c0030012520400281b70542013c01594310046231404140058bca010a001c00500061c3401480868007003c00190c300cd000e007800300c9003e002801d001d009e19e801a803b0d04004400380060012007c9a7008e000e7c98002800b0064047802700120d04002801d010e009c03b8065004a1184007401d8012009c19c801c804f0014008801900ea269c4d685cf11e214240238039088a057c4d48045010d001624780190096033c30b80110012022c0438509004e0d044d4883f107a239401c80470cbe43bc1cc85270a5201ac3c0902f0009009e008804b00ee021c00c808b00b2009c3c08068804f19842be8104803f13dc0db81f88033007c342802f004e007c8619219091e00ac02b8b4b002211b400c84b500e6074c791402fa43a007e37c9219005e282437a801f141500be37a86fb0022009c0178097080500be0139219235600bc37d801126a2430c015402f946e007c51a4027a4322d2c06b802f0dea1be401391ab00d100be90c80d716961b9403486050d0a009e032837d0bf200442838077096a127a004c0090022009c26880090022009c385805d1775009e01380090131009e01780090022009c4ee8003006227a2019c4c1014100be0048011005e27bc01389dd00da277c00189e9079627ac33c85db13321c340438b6d001a14346a7822d27160302018c2b1036e1c341af402f801200ba013c027001300244f79219001227bc86189dd000618144f4400980da00c44f5800913be430c1bb89dc801300c44f5806d00ba430c4ee9105103e3d1c0048509001a12040314009806227ac33c86d9205e17fc0f880c120120034004803113d601b432f9105051a2092018d0c300ba00c4006811900b500c60188033103e3d1c2848301205e17fc0f89095018100ce03690c313ba07bc4f2403193d200cc0018030806727940368665006607c4048800d218609fc27689dc806701b402f8031a18600ea017cb4b0021007e00a90130035005600a801f067a07c48d5807921862774001802f0122029a017c0031f2600442768052804f422c0084009a186002200fc06d05a2021c00a8069057a46aca1880c100c25144417878b11c6055430b8fef0436013a00ac561002a009403c94470d22185c90984fb009d00562c186630b9e0cf400f8b4b002200549ee881910261f9c388824d00821b1a00ac33d003e2d2c008805d0b061584168808706060b5416b869100620a441ac816b0066079c013846505f6005427584ed0462184c017882903be0022019c00b05ed00c62e785830bde1874441880309d600da013c2f301d10056410801505ee042410e8e10803f0cf4427884d0b9e0b44043866300f200cc00f90d7006209c414880c10462009a00fc33d00ba173c34c86170606008400f85e9006e200c9e38291036e0d6201bc67b0b060b447ee87d927c60abc0f384b10912490417b40338b9e1afc33d85830bde198c9238817027e1dd401e83e3006e20c4102851f01b60c14169849100dd009e2c190d727ba2da40f38819050e1fc43f3861501b2277a012c069004e00947a7806c804f198402c4025809a01fc19285830066004408280a70d321b5430b85e90be2004c013834d01820a84a408361004a035a013c58307c6205c1818026809b0c942c1803300220414053811b01ae01ec0608815069a12c401b40338066173402c40338b060c942f881b70066200c41893c70c365144148843b0182513c12c80d709823fb400640338b0619e42f88fdd0fb24f5c34f83791fb213dc00684930db203dc41940238cf2185c2e78033009a1a6419e801b057e008c39b8a2a809b0c9401986990daa185c418833d28a2006c00280c100520c4c150804c8067173c32f85830066200c4128831278e038c19e86c728ae0a4400d8515002206dc46240338b06173c2f886790cbe1f4c7ee87d927c64f5c8ab82af27ba081c1d2813d0112026c1a0803d067a00cc06d939f10da1c7a04dc65f0fb24f741818fdd27c6079c2c183250be21b0417b8127001a0c9c24840898cbe1f649ee83031fba4f8c0f385830b9e0c9433c85f10d821dd419382f70922049c053404d86b206dc2f4400f8182174c2fa800f009a01b41a38781138d003e33c8245013a01b404d808909f627941a38589138e1b9c0078802813b0a4c1a0834d239a016204dc003088a02667c98010812f01cc86189f881270c4c22f808d80160d6202fc57b00bd005e063801680bf1bf47f481ee802f005c5b680ce802f290402f80c10132291416880610baa1994442888108c2115415f8a3b039a1cdc2f7801680bf026452282d100c217543328885110217d422a82bf039a1cdc00bc3d507da1364401813d075e2d9a004c009012604ca004c009002e2cdc02f803b1662012c5998679012e1b6441887d90cbe123c04684b50d460c0c4ee8001223e04b204bc017166e024c09985090119002600b8b370bfa17fc2fb8b2907b6002201dc9dd04ce017c599865f002e2cdc049813300762ca40468f6309d609fa01dc0930266005c59b8fed10661fc4a3b81f10f0200ea049cb6d007700b44ee401793ba035404992190266443c5998b2d096a18140998b29165a141c598803b08da) (ReplayFast.packedGroup 4 0x17a2002c019004208940038f4f000600cc00880050036054404a88968037001c019803f0021001600480050181006600382a11eb253440434005869a534404240018002015440a400180320004002401980023d3400140178026000a007c6170bd1003634b8764800b058c001c00d000600640078005002e007a002c0050006006400d40178006006400280170e1a006e0288010800b0014384801780060064007c00f0032000c03080270011003e00b8a32800b0c6c01040038012000c00282bf004d00160c08004800700240078003000a006c18d801d22b60bdc02482c9022a4904005802301820d341ac80a5055a0782011c04b00ca17c4a40943101ae01a428686d306fa15e422784a0803b012c03281e7003617c4345831b00421c2c00888f110661ddc00e83590366002c40d82eb014a462c9b7825d069a030411881390515007614882a116d60302007c0c7000b0014001800f12060c4c01080e50101003e00280090006006c19e807d002a00c403240058d02002400280c1069a17fc7f188350e2620bc3c588310fb208bc00180110a12003c2f282b1003a006c19e832f00fa055425a86630d463fbc181806706b206842968f4b087a035a00ed0f906260234068400f803217a4014801b0106005403e4005800608c415080050bca)) (q (ReplayFast.packedGroup 3 0x4c008801f003500560168003006a002419e801512fe01da009c01700120af40018359004e0c0c03b81270026198c33c8199102a055425886a3102620443c58f4711c60a6c06080c301ad00060008018804f239c00c40258c120062011c5e50031007e38680188027004c9ff400d8026003200cc0191e9e2db404140198046007c18982bf0302404c00c401f8a22112c00f4023805a007200fc457000500767a78002803706dc0198002803317a4010400d801a1a3c99680dd27fd003634786eb089238b41a9861323561124156800c800b3d3c0029219000e000ca018892800b3d3c00194c71e9e000c002800112fe) (ReplayFast.packedGroup 2 0xc016831308aa000400381b70016024c01091c705ee003c0e08219000a23fa000c229005a0c4c014835900020afc8098008800700745b68f4f000500260c0800e800b001c86180250046521a001c02d0006021c01a800d010a0014004833d002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29176 : (runProg 6 (evenMask 217) (s29176,get4 s29176 0) p29176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h64 h78 h79 h91 h96 h106 h109 h111 h114
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z4850 u78 78),Z970,Z970⟩,⟨Z1965,(R Z5859 u114 114),Z1965,Z1965⟩,⟨(R u53 Z2822 53),Z7071,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4045 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,Z5176,Z1161,Z1161⟩,⟨(R u106 Z2178 106),Z6174,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3011 57),Z7472,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z436 u105 105),Z4420,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5387,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u106 Z2385 106),Z6506,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3304,(R (R (R Z7795 u64 64) u95 95) u111 111),Z3304,Z3304⟩⟩,⟨⟨Z667,Z4714,Z667,Z667⟩,⟨Z1788,Z5662,Z1788,Z1788⟩,⟨Z2670,Z6791,Z2670,Z2670⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4884 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2000,Z5962,Z2000,Z2000⟩,⟨Z2890,(R (R Z7144 u64 64) u95 95),Z2890,Z2890⟩⟩,⟨⟨Z251,Z4178,Z251,Z251⟩,⟨(R u96 Z1210 96),(R Z5202 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2214,Z6274,Z2214,Z2214⟩,⟨(R Z3074 u64 64),(R Z7511 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4534,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1438 96),Z5414,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2467,(R Z6626 u64 64),Z2467,Z2467⟩,⟨Z3359,(R Z7834 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z4761 u78 78),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5706,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u114 114),(R Z6877 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4900 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,Z6030,Z2038,Z2038⟩,⟨(R u57 Z2914 57),Z7281,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4258,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1268 121),Z5254,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2269 106),(R Z6338 u111 111),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4649 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1509 30),Z5538,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2499,(R Z6678 u111 111),Z2499,Z2499⟩,Z3418⟩,⟨⟨(R u65 Z840 65),(R Z4781 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z5747,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z6940,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4015 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R Z5109 u114 114),Z1125,Z1125⟩,⟨Z2066,(R Z6098 u64 64),Z2066,Z2066⟩,⟨(R u57 Z2948 57),Z7419,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4380,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1335 u94 94),Z5338,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z6418,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨Z3242,(R Z7677 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z4686 u114 114),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u96 (R Z1657 u95 95) 96),(R Z5572 u114 114),(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩,Z3475⟩,⟨⟨(R Z914 u114 114),(R Z4817 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1929,Z5816,Z1929,Z1929⟩,⟨(R u117 Z2781 117),(R (R Z7008 u64 64) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4855 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z5863,Z1971,Z1971⟩,⟨(R u117 Z2836 117),(R Z7081 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4126,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R Z5181 u114 114),Z1178,Z1178⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6206,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z3028 121),Z7477,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4489 u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5401,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2407,(R Z6522 u111 111),Z2407,Z2407⟩,⟨(R u96 Z3308 96),(R Z7807 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u30 Z671 30),Z4726,(R u30 Z671 30),(R u30 Z671 30)⟩,⟨Z1797,Z5677,Z1797,Z1797⟩,⟨Z2677,(R Z6809 u95 95),Z2677,Z2677⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4888 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2010,Z5978,Z2010,Z2010⟩,⟨Z2899,Z7161,Z2899,Z2899⟩⟩,⟨⟨Z264,Z4197,Z264,Z264⟩,⟨(R u96 Z1216 96),Z5224,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z6290 u64 64),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3092,(R Z7521 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z546,Z4548,Z546,Z546⟩,⟨(R u30 Z1449 30),Z5521,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2477 u64 64),(R Z6642 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3376,(R Z7839 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z780 u15 15),(R Z4765 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1831 4),Z5720,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2717,(R (R Z6882 u64 64) u111 111),Z2717,Z2717⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 Z1081 30),Z5059,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2050,Z6046,Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R Z7317 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4278,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5283,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2274,Z6354,Z2274,Z2274⟩,⟨Z3196,(R (R Z7604 u64 64) u95 95),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z586 68),Z4658,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1519 30),Z5552,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2504 u111 111),Z6694,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3425⟩,⟨⟨(R u65 Z854 65),(R Z4787 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z6953,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4023 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,Z5113,Z1129,Z1129⟩,⟨Z2073,Z6114,Z2073,Z2073⟩,⟨(R u57 Z2955 57),(R Z7433 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4396,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1339 u94 94),Z5356,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z6434,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u125 125),(R Z7687 u64 64),(R (R (R Z3261 u95 95) u111 111) u125 125),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4692 u114 114),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1698 65),Z5578,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6742,Z2639,Z2639⟩,Z3493⟩,⟨⟨(R Z938 u27 27),(R Z4822 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1939,(R Z5842 u114 114),Z1939,Z1939⟩,⟨(R u117 Z2788 117),Z7025,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z4869 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z5867,Z1975,Z1975⟩,⟨(R u117 Z2846 117),Z7093,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4146,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,Z5186,Z1182,Z1182⟩,⟨Z2191,(R Z6222 u111 111),Z2191,Z2191⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7482 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4502,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1420 u32 32),(R Z5405 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R Z6582 u95 95),Z2454,Z2454⟩,⟨Z3331,(R Z7820 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z736 79),Z4731,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1805,(R Z5697 u114 114),Z1805,Z1805⟩,⟨Z2684,Z6833,Z2684,Z2684⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4892 u78 78) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2025 u111 111),Z5998,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2904,(R Z7172 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z281,Z4210,Z281,Z281⟩,⟨(R u96 Z1223 96),Z5230,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2242,Z6306,Z2242,Z2242⟩,⟨Z3098,Z7546,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z555 4),(R Z4598 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5528,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2491,Z6654,Z2491,Z2491⟩,⟨Z3385,(R Z7843 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z784 u32 32),(R Z4770 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1837 4),Z5724,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),(R Z6898 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3996 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1093 30),Z5081,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2054,Z6070,Z2054,Z2054⟩,⟨(R u121 Z2932 121),(R Z7340 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4296,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,Z5307,Z1288,Z1288⟩,⟨(R u106 Z2280 106),Z6377,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7632 u64 64),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),Z4670,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1649 96),Z5557,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6706 u64 64) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3441⟩,⟨⟨Z885,(R (R Z4793 u78 78) u114 114),Z885,Z885⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5801,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2756 53),(R Z6968 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4037 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R Z5142 u114 114),Z1134,Z1134⟩,⟨Z2079,Z6138,Z2079,Z2079⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7457 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z387,Z4402,Z387,Z387⟩,⟨(R u91 Z1377 91),Z5364,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2364,Z6462,Z2364,Z2364⟩,⟨Z3295,(R Z7730 u111 111),Z3295,Z3295⟩⟩,⟨⟨Z659,Z4698,Z659,Z659⟩,⟨(R Z1736 u42 42),Z5582,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,Z6749,Z2661,Z2661⟩,Z3501⟩,⟨⟨(R u91 Z945 91),(R Z4838 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1947,Z5848,Z1947,Z1947⟩,⟨(R u53 Z2808 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z4873 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z5871,Z1984,Z1984⟩,⟨Z2878,(R Z7117 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z228,(R Z4168 u114 114),Z228,Z228⟩,⟨Z1205,Z5190,Z1205,Z1205⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨Z3052,(R (R Z7487 u64 64) u111 111),Z3052,Z3052⟩⟩,⟨⟨(R Z515 u15 15),Z4518,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5410,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2459,Z6610,Z2459,Z2459⟩,⟨Z3352,(R Z7827 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),(R Z4754 u78 78),(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨Z2698,Z6870,Z2698,Z2698⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3950 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4896 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2029 u111 111),Z6014,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2908,Z7198,Z2908,Z2908⟩⟩,⟨⟨(R Z306 u15 15),(R Z4230 u114 114),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1231,Z5234,Z1231,Z1231⟩,⟨Z2261,Z6325,Z2261,Z2261⟩,⟨Z3102,(R Z7566 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z563 4),Z4610,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1505 30),Z5533,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2495,Z6666,Z2495,Z2495⟩,⟨Z3412,(R (R Z7850 u64 64) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z803 96),(R Z4777 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1853 68),(R Z5742 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z6919,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4007 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,Z5086,Z1115,Z1115⟩,⟨Z2059,Z6082,Z2059,Z2059⟩,⟨(R u121 Z2943 121),(R (R Z7369 u64 64) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4308,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,Z5333,Z1302,Z1302⟩,⟨Z2285,Z6386,Z2285,Z2285⟩,⟨(R Z3232 u64 64),(R (R Z7657 u95 95) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4679 u114 114),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z5568,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2576,(R Z6722 u95 95),Z2576,Z2576⟩,Z3469⟩,⟨⟨Z895,(R Z4797 u78 78),Z895,Z895⟩,⟨(R u117 Z1913 117),Z5809,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6986,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4041 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5163,Z1146,Z1146⟩,⟨(R u106 Z2173 106),Z6154,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3000 57),Z7462,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5370,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u109 Z2376 109),Z6478,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u96 Z3299 96),(R (R Z7784 u95 95) u111 111),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z663,Z4706,Z663,Z663⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨Z2666,Z6782,Z2666,Z2666⟩,Z3545⟩,⟨⟨(R u91 Z954 91),(R Z4845 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1957,(R Z5854 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2818 53),Z7064,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R Z4852 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,(R Z5860 u114 114),Z1966,Z1966⟩,⟨(R u117 Z2833 117),Z7076,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4046 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,(R Z5178 u114 114),Z1162,Z1162⟩,⟨(R u106 Z2180 106),Z6178,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3013 57),Z7474,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,Z4470,Z440,Z440⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨(R u106 Z2386 106),Z6510,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u96 Z3305 96),(R (R Z7796 u64 64) u95 95),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u30 Z668 30),Z4718,(R u30 Z668 30),(R u30 Z668 30)⟩,⟨Z1789,Z5673,Z1789,Z1789⟩,⟨Z2671,(R Z6792 u64 64),Z2671,Z2671⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z4885 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,Z5966,Z2001,Z2001⟩,⟨Z2893,Z7146,Z2893,Z2893⟩⟩,⟨⟨Z253,Z4182,Z253,Z253⟩,⟨Z1212,Z5205,Z1212,Z1212⟩,⟨Z2224,Z6278,Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R Z7513 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4538,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u96 Z1439 96),Z5415,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2469,Z6630,Z2469,Z2469⟩,⟨Z3372,(R Z7836 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z771,(R (R Z4762 u78 78) u114 114),Z771,Z771⟩,⟨(R u4 Z1825 4),Z5707,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u114 114),(R Z6878 u111 111),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R Z4901 u78 78),Z1070,Z1070⟩,⟨Z2040,Z6034,Z2040,Z2040⟩,⟨(R u57 Z2916 57),(R Z7282 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z327 79),Z4266,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1270 121),Z5259,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2270 106),Z6342,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7586,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4650 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u30 Z1510 30),Z5539,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2501 u111 111),Z6682,(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3420⟩,⟨⟨(R u65 Z843 65),(R Z4782 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),Z5748,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z6942,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4016 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1126 u94 94),Z5110,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2068,Z6102,Z2068,Z2068⟩,⟨(R u57 Z2950 57),Z7423,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4386,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1336 u94 94),Z5339,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z6422,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7681 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z4689 u114 114),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5575 u114 114),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2623,Z6734,Z2623,Z2623⟩,Z3488⟩,⟨⟨(R Z915 u114 114),(R Z4819 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1931,(R Z5838 u114 114),Z1931,Z1931⟩,⟨(R u117 Z2782 117),(R Z7015 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4856 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,Z5864,Z1972,Z1972⟩,⟨(R u117 Z2843 117),Z7083,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4128,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1179 u95 95),(R Z5182 u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6210,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7478 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4490 u114 114),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5402,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2409,Z6526,Z2409,Z2409⟩,⟨(R u96 Z3309 96),(R Z7812 u111 111),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R u30 Z672 30),Z4727,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1799,Z5678,Z1799,Z1799⟩,⟨Z2678,(R Z6820 u95 95),Z2678,Z2678⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4889 u78 78) u114 114),Z1023,Z1023⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨Z2900,(R Z7162 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R Z275 u78 78),Z4199,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1217 96),Z5226,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2238 u105 105) u111 111),Z6294,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3095,(R Z7533 u95 95),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z548 4),Z4550,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1450 30),Z5523,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2478 u64 64),Z6646,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3380,(R Z7840 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4766 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1833 4),Z5721,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u114 114),(R Z6883 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u30 Z1087 30),Z5074,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2051,Z6050,Z2051,Z2051⟩,⟨(R u57 Z2927 57),(R Z7323 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4286,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5284,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2276,Z6358,Z2276,Z2276⟩,⟨Z3198,(R Z7620 u111 111),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z587 68),Z4660,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1520 30),Z5554,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2505 u111 111),(R Z6698 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3427⟩,⟨⟨Z859,(R Z4788 u78 78),Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z5796 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6956 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4024 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1130,Z5114,Z1130,Z1130⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨(R u121 Z2973 121),Z7438,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4398 u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1340 u94 94),(R Z5357 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R Z7704 u64 64) u95 95),(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩,⟨⟨Z656,Z4694,Z656,Z656⟩,⟨(R Z1706 u105 105),Z5579,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2645,Z6744,Z2645,Z2645⟩,Z3495⟩,⟨⟨Z940,(R Z4823 u78 78),Z940,Z940⟩,⟨Z1942,Z5843,Z1942,Z1942⟩,⟨(R u117 Z2789 117),(R Z7026 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z4870 u78 78) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z5868,Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R Z7094 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4154,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,Z5187,Z1186,Z1186⟩,⟨Z2194,Z6226,Z2194,Z2194⟩,⟨(R u121 Z3039 121),(R Z7483 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4506,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5407 u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2455,(R Z6594 u95 95),Z2455,Z2455⟩,⟨Z3337,Z7821,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z742 79),Z4732,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5698,Z1808,Z1808⟩,⟨Z2690,(R Z6850 u95 95),Z2690,Z2690⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4893 u78 78) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2026,Z6002,Z2026,Z2026⟩,⟨Z2905,Z7190,Z2905,Z2905⟩⟩,⟨⟨(R Z302 u15 15),Z4218,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1224,Z5231,Z1224,Z1224⟩,⟨Z2247,(R Z6314 u95 95),Z2247,Z2247⟩,⟨Z3099,(R Z7554 u111 111),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z557 4),(R Z4600 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5529,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2492,Z6657,Z2492,Z2492⟩,⟨Z3386,(R Z7846 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4772 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1838 4),Z5734,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z6900 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4002 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,(R Z5082 u114 114),Z1103,Z1103⟩,⟨Z2055,Z6074,Z2055,Z2055⟩,⟨(R u121 Z2934 121),(R Z7342 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4298,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u30 Z1289 30),Z5308,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u106 Z2281 106),Z6378,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3209 u94 94) u125 125),(R Z7640 u111 111),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨Z595,(R Z4674 u114 114),Z595,Z595⟩,⟨(R u96 Z1650 96),Z5558,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3443⟩,⟨⟨Z887,(R Z4794 u78 78),Z887,Z887⟩,⟨(R u117 Z1907 117),(R Z5804 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),(R Z6970 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4038 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z5146,Z1135,Z1135⟩,⟨Z2080,Z6142,Z2080,Z2080⟩,⟨(R u121 Z2979 121),(R (R Z7458 u95 95) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4403,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),Z5366,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2368,Z6466,Z2368,Z2368⟩,⟨Z3296,(R (R Z7731 u64 64) u111 111),Z3296,Z3296⟩⟩,⟨⟨(R u30 Z660 30),Z4699,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u106 Z1743 106),Z5583,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,Z6764,Z2662,Z2662⟩,Z3505⟩,⟨⟨(R u91 Z948 91),(R Z4840 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1948,Z5849,Z1948,Z1948⟩,⟨(R u53 Z2809 53),(R Z7036 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4874 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,Z5872,Z1986,Z1986⟩,⟨(R Z2880 u64 64),(R Z7119 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z248,Z4170,Z248,Z248⟩,⟨(R Z1206 u32 32),Z5191,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2200,Z6262,Z2200,Z2200⟩,⟨Z3066,Z7501,Z3066,Z3066⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4526,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5411,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2461,Z6614,Z2461,Z2461⟩,⟨Z3353,(R (R Z7831 u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R Z4756 u78 78),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1816,Z5702,Z1816,Z1816⟩,⟨Z2699,(R Z6871 u111 111),Z2699,Z2699⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3954,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4897 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R Z6018 u111 111),Z2030,Z2030⟩,⟨Z2909,Z7200,Z2909,Z2909⟩⟩,⟨⟨(R u79 Z315 79),Z4236,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨(R Z2264 u42 42),Z6326,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3103,Z7567,Z3103,Z3103⟩⟩,⟨⟨(R u4 Z564 4),Z4612,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1506 30),Z5535,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2496,(R Z6669 u64 64),Z2496,Z2496⟩,⟨Z3413,(R (R Z7852 u64 64) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4778 u78 78) u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),Z5743,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R Z6923 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4008 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1118,Z5087,Z1118,Z1118⟩,⟨Z2061,Z6086,Z2061,Z2061⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7387 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u30 Z1305 30),(R Z5334 u114 114),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2287,Z6394,Z2287,Z2287⟩,⟨(R Z3233 u64 64),(R (R Z7659 u64 64) u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4681 u114 114),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),Z5569,(R u96 (R (R Z1654 u94 94) u95 95) 96),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩,⟨Z2581,Z6725,Z2581,Z2581⟩,Z3470⟩,⟨⟨Z901,(R Z4798 u78 78),Z901,Z901⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5811,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2761 53),(R Z6989 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4042 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,Z5164,Z1151,Z1151⟩,⟨(R u106 Z2174 106),(R Z6158 u111 111),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3001 57),Z7464,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4414,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5371,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6486,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R u96 Z3300 96),(R (R Z7786 u64 64) u95 95),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u30 Z664 30),Z4707,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1770,Z5654,Z1770,Z1770⟩,⟨Z2667,Z6785,Z2667,Z2667⟩,Z3547⟩,⟨⟨(R u91 Z958 91),(R Z4846 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1961,(R Z5855 u114 114),Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R Z7065 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R Z4853 u78 78) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z5861 u114 114),Z1968,Z1968⟩,⟨(R u117 Z2834 117),Z7078,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4047 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1176 u95 95),(R Z5179 u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6190,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z3026 121),Z7475,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z461,Z4478,Z461,Z461⟩,⟨Z1410,Z5398,Z1410,Z1410⟩,⟨(R u106 Z2391 106),Z6514,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u96 Z3306 96),(R Z7805 u111 111),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u30 Z669 30),Z4722,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1790,(R Z5674 u114 114),Z1790,Z1790⟩,⟨Z2674,Z6800,Z2674,Z2674⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4886 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2004,Z5970,Z2004,Z2004⟩,⟨Z2894,Z7152,Z2894,Z2894⟩⟩,⟨⟨Z254,Z4186,Z254,Z254⟩,⟨(R u96 Z1213 96),Z5206,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2235,(R Z6282 u111 111),Z2235,Z2235⟩,⟨Z3084,Z7516,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z532 79),Z4542,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1447,Z5416,Z1447,Z1447⟩,⟨Z2472,Z6634,Z2472,Z2472⟩,⟨Z3373,(R Z7837 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z773,(R Z4763 u78 78),Z773,Z773⟩,⟨(R u4 Z1827 4),Z5718,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u114 114),Z6879,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3985 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z4902 u78 78),Z1076,Z1076⟩,⟨Z2044,Z6038,Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R Z7292 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z330,Z4270,Z330,Z330⟩,⟨(R u121 Z1271 121),Z5266,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2271 106),(R Z6346 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3158,(R Z7587 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),(R Z4652 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u30 Z1517 30),Z5540,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2502 u111 111),(R Z6686 u64 64),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3422⟩,⟨⟨(R u65 Z845 65),(R Z4783 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),Z5750,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z6944,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4021 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1127 u94 94),Z5111,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z6106,Z2070,Z2070⟩,⟨(R u57 Z2951 57),Z7428,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4388,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1337 u94 94),Z5352,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6426,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R Z3259 u95 95) u125 125),(R Z7684 u64 64),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨Z653,(R Z4690 u114 114),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5576 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6736,Z2634,Z2634⟩,Z3489⟩,⟨⟨(R Z916 u114 114),(R (R Z4820 u78 78) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1935,(R Z5839 u114 114),Z1935,Z1935⟩,⟨(R u117 Z2783 117),Z7018,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4857 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z5865,Z1973,Z1973⟩,⟨(R u117 Z2844 117),(R Z7086 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4134,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1180 u95 95),Z5183,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6214,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 Z3036 121),Z7479,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4494,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1418 u27 27),(R Z5403 u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2418,(R Z6570 u95 95),Z2418,Z2418⟩,⟨(R u96 Z3310 96),(R (R Z7816 u64 64) u111 111),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u79 Z732 79),Z4729,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1802,Z5679,Z1802,Z1802⟩,⟨Z2679,Z6823,Z2679,Z2679⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u53 Z1027 53),(R (R Z4890 u78 78) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨Z2902,(R Z7169 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R Z276 u78 78),Z4200,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),Z5228,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2239 u105 105),Z6298,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3096,(R (R Z7538 u64 64) u95 95),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z551 4),Z4594,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u30 Z1455 30),Z5525,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2479 u64 64),(R Z6650 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3382,(R (R Z7841 u64 64) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4767 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u4 Z1834 4),Z5722,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6886,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3993 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5077,Z1088,Z1088⟩,⟨Z2052,Z6054,Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R Z7329 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4290 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,Z6370,Z2278,Z2278⟩,⟨(R Z3205 u125 125),(R Z7626 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u68 Z589 68),Z4666,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1568,Z5555,Z1568,Z1568⟩,⟨Z2506,(R Z6702 u111 111),Z2506,Z2506⟩,Z3428⟩,⟨⟨Z864,(R Z4790 u78 78),Z864,Z864⟩,⟨(R u117 Z1900 117),Z5798,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),(R Z6958 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4025 u78 78) u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1131,Z5129,Z1131,Z1131⟩,⟨Z2077,Z6122,Z2077,Z2077⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7440,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4400 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),Z5359,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2362,(R Z6446 u64 64),Z2362,Z2362⟩,⟨Z3292,Z7718,Z3292,Z3292⟩⟩,⟨⟨Z657,Z4695,Z657,Z657⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2649,Z6746,Z2649,Z2649⟩,Z3498⟩,⟨⟨(R Z941 u27 27),(R Z4824 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1945,Z5845,Z1945,Z1945⟩,⟨Z2806,(R Z7030 u64 64),Z2806,Z2806⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z4871 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨(R u117 Z2848 117),Z7107,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4162,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),Z5188,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2196,(R Z6230 u64 64),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7484,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z493,Z4508,Z493,Z493⟩,⟨(R u91 Z1424 91),Z5408,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2456,Z6602,Z2456,Z2456⟩,⟨Z3341,(R Z7822 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4751 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1813,Z5699,Z1813,Z1813⟩,⟨Z2691,Z6858,Z2691,Z2691⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4894 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2027 u111 111),Z6006,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2906,Z7191,Z2906,Z2906⟩⟩,⟨⟨(R Z303 u15 15),Z4220,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1226 96),Z5232,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2248,Z6318,Z2248,Z2248⟩,⟨Z3100,(R Z7556 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z560 4),Z4604,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5530,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2493,Z6658,Z2493,Z2493⟩,⟨Z3388,(R (R Z7847 u64 64) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4773 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1848 68),Z5736,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z6902,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4005 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,Z5084,Z1108,Z1108⟩,⟨Z2056,Z6077,Z2056,Z2056⟩,⟨(R u121 Z2936 121),(R Z7350 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4302,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u30 Z1299 30),Z5329,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u106 Z2282 106),Z6379,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩,⟨⟨Z599,(R Z4676 u114 114),Z599,Z599⟩,⟨(R u96 Z1651 96),(R Z5566 u114 114),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6716,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3445⟩,⟨⟨Z888,(R Z4795 u78 78),Z888,Z888⟩,⟨(R u117 Z1909 117),(R Z5806 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R Z6979 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4039 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z5147,Z1137,Z1137⟩,⟨Z2081,Z6146,Z2081,Z2081⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7460 u64 64) u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),Z5368,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2370 u42 42) u45 45),Z6470,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨(R u96 Z3297 96),(R (R Z7779 u95 95) u111 111),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z661,Z4702,Z661,Z661⟩,⟨(R u106 Z1749 106),Z5584,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,Z6775,Z2663,Z2663⟩,Z3536⟩,⟨⟨Z950,(R Z4842 u78 78),Z950,Z950⟩,⟨Z1950,Z5850,Z1950,Z1950⟩,⟨(R u53 Z2810 53),Z7038,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4875 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1995,Z5954,Z1995,Z1995⟩,⟨(R Z2881 u64 64),Z7122,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z249,Z4174,Z249,Z249⟩,⟨(R Z1207 u32 32),Z5192,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2207,Z6266,Z2207,Z2207⟩,⟨Z3072,Z7506,Z3072,Z3072⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4529 u114 114),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1429 91),Z5412,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2463,(R Z6618 u111 111),Z2463,Z2463⟩,⟨Z3355,(R Z7832 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R Z4757 u78 78),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨Z2709,Z6872,Z2709,Z2709⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3977 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4898 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨Z2910,(R Z7237 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z316 79),Z4238,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1242 57),Z5249,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u42 42),Z6330,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3104,(R Z7575 u111 111),Z3104,Z3104⟩⟩,⟨⟨(R u4 Z566 4),Z4614,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1507 30),(R Z5536 u114 114),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2497,(R Z6670 u64 64),Z2497,Z2497⟩,Z3415⟩,⟨⟨Z811,(R Z4779 u78 78),Z811,Z811⟩,⟨(R u68 Z1857 68),Z5745,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z6929 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4013 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),Z5104,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2062,(R Z6090 u111 111),Z2062,Z2062⟩,⟨Z2946,(R (R Z7396 u64 64) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),Z4374,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,Z5336,Z1322,Z1322⟩,⟨Z2293,(R Z6398 u64 64),Z2293,Z2293⟩,⟨(R Z3235 u64 64),(R Z7666 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z4682 u114 114),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5570,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2582,(R Z6730 u64 64),Z2582,Z2582⟩,Z3471⟩,⟨⟨Z911,(R Z4814 u78 78),Z911,Z911⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5812,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2762 53),(R Z6991 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3759⟩⟩,⟨⟨⟨Z175,(R Z4043 u78 78),Z175,Z175⟩,⟨Z1156,(R Z5172 u114 114),Z1156,Z1156⟩,⟨(R u106 Z2175 106),Z6162,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3002 57),Z7466,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4416,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),Z5385,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6490 u64 64),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3301,(R (R Z7790 u64 64) u95 95),Z3301,Z3301⟩⟩,⟨⟨Z665,Z4710,Z665,Z665⟩,⟨Z1782,Z5656,Z1782,Z1782⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,Z3548⟩,⟨⟨(R u91 Z961 91),(R Z4847 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1962,(R Z5856 u114 114),Z1962,Z1962⟩,⟨(R u53 Z2820 53),(R Z7067 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z4854 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,(R Z5862 u114 114),Z1969,Z1969⟩,⟨(R u117 Z2835 117),Z7080,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4124,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1177 u95 95),(R Z5180 u114 114),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6202,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 Z3027 121),(R Z7476 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4486,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5399,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2406,Z6518,Z2406,Z2406⟩,⟨Z3307,Z7806,Z3307,Z3307⟩⟩,⟨⟨Z670,Z4725,Z670,Z670⟩,⟨Z1796,Z5676,Z1796,Z1796⟩,⟨Z2675,Z6801,Z2675,Z2675⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4887 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2009,Z5974,Z2009,Z2009⟩,⟨Z2896,(R Z7160 u111 111),Z2896,Z2896⟩⟩,⟨⟨Z257,Z4192,Z257,Z257⟩,⟨Z1215,Z5223,Z1215,Z1215⟩,⟨(R (R Z2236 u105 105) u111 111),Z6286,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3090,Z7520,Z3090,Z3090⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4546,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u30 Z1448 30),Z5417,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R Z2475 u64 64),Z6638,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3375,Z7838,Z3375,Z3375⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4764 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1828 4),(R Z5719 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u114 114),(R Z6880 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,(R Z4903 u78 78),Z1079,Z1079⟩,⟨Z2046,Z6042,Z2046,Z2046⟩,⟨(R u57 Z2918 57),Z7303,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,Z4272,Z334,Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5267,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2272 106),Z6350,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3179 u64 64),(R (R Z7602 u95 95) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4654,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1518 30),Z5541,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2503 u111 111),(R Z6690 u111 111),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3424⟩,⟨⟨(R u65 Z849 65),(R Z4785 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),Z5751,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R Z6945 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4022 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1128 u94 94),Z5112,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z6110,Z2072,Z2072⟩,⟨(R u57 Z2953 57),Z7432,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4394,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z5354,Z1338,Z1338⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6430,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R Z7686 u64 64) u111 111),(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R (R Z3260 u95 95) u111 111) u125 125)⟩⟩,⟨⟨Z654,(R Z4691 u114 114),Z654,Z654⟩,⟨(R u65 Z1689 65),Z5577,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6740,Z2635,Z2635⟩,Z3491⟩,⟨⟨Z917,(R Z4821 u78 78),Z917,Z917⟩,⟨Z1937,(R Z5841 u114 114),Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R Z7021 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4858 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,Z5866,Z1974,Z1974⟩,⟨(R u117 Z2845 117),Z7089,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4142,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1181 u95 95),Z5185,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨(R u121 Z3037 121),(R Z7480 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4498,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5404 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z6577 u95 95),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3311,(R Z7817 u64 64),Z3311,Z3311⟩⟩,⟨⟨(R u79 Z733 79),Z4730,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1803,(R Z5693 u114 114),Z1803,Z1803⟩,⟨Z2681,(R Z6828 u64 64),Z2681,Z2681⟩,Z3610⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4891 u78 78) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2024 u111 111),(R Z5994 u95 95),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2903,(R (R Z7171 u64 64) u111 111),Z2903,Z2903⟩⟩,⟨⟨(R Z280 u78 78),Z4206,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5229 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2241 u105 105) u111 111),Z6302,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3097,Z7540,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z554 4),Z4596,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,Z5527,Z1473,Z1473⟩,⟨(R Z2480 u64 64),Z6653,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3384,(R Z7842 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4768 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1836 4),Z5723,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z6895,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3995 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1090 30),Z5079,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2053,Z6058,Z2053,Z2053⟩,⟨(R u121 Z2930 121),(R Z7334 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4294,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2279 106),Z6374,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3206 u94 94) u125 125),(R (R Z7631 u64 64) u111 111),(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨(R u68 Z590 68),Z4668,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5556,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6705 u64 64) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨Z882,(R Z4792 u78 78),Z882,Z882⟩,⟨(R u117 Z1903 117),Z5800,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),Z6965,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4026 u78 78) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,(R Z5132 u114 114),Z1132,Z1132⟩,⟨Z2078,Z6126,Z2078,Z2078⟩,⟨(R u121 Z2976 121),Z7442,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4401,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1375 91),Z5361,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2363,Z6450,Z2363,Z2363⟩,⟨(R u96 Z3294 96),(R Z7720 u111 111),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u30 Z658 30),Z4697,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1734 u42 42),Z5581,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,(R Z6747 u64 64),Z2660,Z2660⟩,Z3500⟩,⟨⟨(R Z942 u27 27),(R Z4825 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1946,Z5846,Z1946,Z1946⟩,⟨(R u53 Z2807 53),(R Z7033 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z4872 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,Z5870,Z1982,Z1982⟩,⟨Z2859,Z7112,Z2859,Z2859⟩⟩,⟨⟨Z225,(R Z4166 u114 114),Z225,Z225⟩,⟨(R Z1204 u32 32),Z5189,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2197,Z6234,Z2197,Z2197⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7485 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4510,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5409,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2458,Z6606,Z2458,Z2458⟩,⟨Z3351,(R Z7824 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4752 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨Z2697,(R Z6860 u111 111),Z2697,Z2697⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4895 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2028 u111 111),Z6010,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2907,Z7196,Z2907,Z2907⟩⟩,⟨⟨Z304,Z4226,Z304,Z304⟩,⟨(R u96 Z1228 96),Z5233,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2249,Z6322,Z2249,Z2249⟩,⟨Z3101,(R (R Z7565 u64 64) u111 111),Z3101,Z3101⟩⟩,⟨⟨(R u4 Z561 4),Z4606,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5531,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2494,(R Z6662 u111 111),Z2494,Z2494⟩,⟨Z3390,(R Z7849 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4775 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1851 68),(R Z5740 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z6916 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4006 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,Z5085,Z1114,Z1114⟩,⟨Z2058,Z6078,Z2058,Z2058⟩,⟨(R u121 Z2938 121),(R Z7352 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4306,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u30 Z1300 30),Z5331,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2284 106),Z6382,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3230,(R Z7642 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R Z620 u15 15),(R Z4678 u114 114),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1652 96),Z5567,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6718,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3446⟩,⟨⟨Z890,(R Z4796 u78 78),Z890,Z890⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5807,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2759 53),(R Z6981 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4040 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1143,(R Z5159 u114 114),Z1143,Z1143⟩,⟨Z2082,Z6150,Z2082,Z2082⟩,⟨Z2999,Z7461,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z398 1),Z4406,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5369,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6474,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3298,(R Z7783 u95 95),Z3298,Z3298⟩⟩,⟨⟨(R u30 Z662 30),Z4705,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R Z1761 u114 114),Z5585,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2665,Z6781,Z2665,Z2665⟩,Z3540⟩,⟨⟨(R u91 Z952 91),(R Z4844 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1954,Z5852,Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z7053,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R Z4883 u78 78) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1998,Z5958,Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R Z7127 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z250,Z4175,Z250,Z250⟩,⟨(R Z1208 u32 32),Z5194,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2210,Z6270,Z2210,Z2210⟩,⟨(R Z3073 u64 64),Z7510,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4530 u114 114),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u96 Z1433 96),Z5413,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2465,Z6622,Z2465,Z2465⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4759 u78 78),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨Z2710,(R Z6873 u64 64),Z2710,Z2710⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z3979 u78 78),Z88,Z88⟩,⟨(R u117 Z1067 117),(R Z4899 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,(R Z6026 u64 64),Z2033,Z2033⟩,⟨Z2911,Z7242,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z321 79),Z4246,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5253,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2268 u42 42),Z6334,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7576,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4618,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1508 30),Z5537,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2498,Z6674,Z2498,Z2498⟩,Z3417⟩,⟨⟨(R u1 Z814 1),(R Z4780 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z5746,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z6935,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4014 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),Z5108,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,Z6094,Z2064,Z2064⟩,⟨(R u57 Z2947 57),(R Z7397 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4376,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z5337,Z1328,Z1328⟩,⟨(R u109 Z2330 109),Z6402,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3237,(R Z7672 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z639 79),(R Z4683 u114 114),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z5571,(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨Z2585,Z6732,Z2585,Z2585⟩,Z3472⟩,⟨⟨(R Z913 u114 114),(R Z4815 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1924,Z5814,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R (R Z7006 u95 95) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4044 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,Z5175,Z1158,Z1158⟩,⟨(R u106 Z2177 106),(R Z6166 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3010 57),Z7468,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4418,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5386,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u109 Z2382 109),Z6502,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u96 Z3303 96),(R (R Z7791 u95 95) u111 111),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u30 Z666 30),Z4712,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1787,Z5661,Z1787,Z1787⟩,⟨Z2669,Z6789,Z2669,Z2669⟩,Z3550⟩,⟨⟨Z966,(R Z4848 u78 78),Z966,Z966⟩,⟨Z1963,(R Z5858 u114 114),Z1963,Z1963⟩,⟨(R u53 Z2821 53),Z7070,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29176 ok29176)
