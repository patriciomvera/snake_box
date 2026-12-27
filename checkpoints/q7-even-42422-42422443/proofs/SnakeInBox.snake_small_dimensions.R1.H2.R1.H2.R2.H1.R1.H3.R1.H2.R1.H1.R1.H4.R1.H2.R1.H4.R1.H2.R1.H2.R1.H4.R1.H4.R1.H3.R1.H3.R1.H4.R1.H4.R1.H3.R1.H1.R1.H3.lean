import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s28148 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3383707) (lf 999902477678215228) (lf 286725)) (node (lf 122606218076303) (lf 918839882200645637) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091053) (lf 8855464078357723643962) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451359) (lf 720652912099065868) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 7379454317793767374980) (lf 3473719) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 127005875298467) (lf 1026940570734198874) (lf 127005875298467) (lf 127005875298467)) (node (lf 97322144410151951708749891) (lf 1144052857642664014) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394278) (lf 8117360104038119899150) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 9371864810638310735902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698537163) (lf 1022431474555158548) (lf 14698537163) (lf 14698537163)) (node (lf 15906676941) (lf 7010456384819777716246) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698143899) (lf 1144001175697211422) (lf 14698143899) (lf 14698143899)) (node (lf 34638307680295) (lf 138552290164788) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948557) (lf 1022439172344627238) (lf 16174948557) (lf 16174948557)) (node (lf 958565) (lf 7010555469509138186272) (lf 958565) (lf 958565)))) (node (node (node (lf 1335443) (lf 3178773) (lf 990899676335767620) (lf 1335443)) (node (lf 1297071879269629968) (lf 138551351091264) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691372703) (lf 963883582840488000) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699579599) (lf 5534689832924518449166) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 12416524455) (lf 1080989263820882020) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 1135039062123348058) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 8117243013746342936596) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268876947) (lf 3391859) (lf 10268876947) (lf 10268876947)) (node (lf 1071961176731369614) (lf 9372026940224896368670) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724082885) (lf 1022438071759241238) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974511) (lf 738672808166719510) (lf 1974511) (lf 1974511))) (node (node (lf 12684845197) (lf 1080958477495304236) (lf 12684845197) (lf 12684845197)) (node (lf 7010591510958326464662) (lf 1135009372893036598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973254165) (lf 124807186939964) (lf 5973254165) (lf 5973254165)) (node (lf 17114783959) (lf 8117450185926272122912) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 581639) (lf 3244321) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 138552155930629) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228145) (lf 1135033562820296768) (lf 35738356228145) (lf 35738356228145)) (node (lf 811075) (lf 7674521152677973508110) (lf 811075) (lf 811075))) (node (node (lf 9961593097067841052678) (lf 3178833) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1532075) (lf 138554572333168) (lf 1532075) (lf 1532075)) (node (lf 8486430125394151096454) (lf 1022408384273760268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 8560027921910960783380) (lf 811083) (lf 811083))) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686353) (lf 8855355984270085161004) (lf 16174686353) (lf 16174686353)) (node (lf 61029271347279) (lf 1022420480244023328) (lf 61029271347279) (lf 61029271347279)) (node (lf 132507057856689) (lf 7674701301061115166742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990895282853200012) (lf 126450682724357) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953526441) (lf 8855473083357955145782) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 1044959921273897028) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 8560172045895129923620) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605869320014184452) (lf 3440941) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 125905692598437) (lf 1144027563506122759) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421881) (lf 9371972922318135263308) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474179749) (lf 6493974567954688507918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 3440987) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307602444) (lf 7084369466302363254814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399367) (lf 1022424877082640398) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 7305766418486741418004) (lf 2056395) (lf 2056395))) (node (node (lf 10268893333) (lf 918821194328277022) (lf 10268893333) (lf 10268893333)) (node (lf 837769598262853778) (lf 1135039059036340268) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781587041621250719886) (lf 1022413883442593828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 8117360110635189665818) (lf 2023669) (lf 2023669))) (node (node (lf 34636696870927) (lf 138550679355397) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029082) (lf 1135019268766269498) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 7231763265011608305676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1148555360443678942) (lf 8560280138883256778800) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 882809986475393086) (lf 77978150488493595035746308)) (node (lf 122608365592727) (lf 927847085414924352) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738356244511) (lf 1135033562417643578) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070927) (lf 747674509863337996) (lf 14967070927) (lf 14967070927))) (node (node (lf 2885787659) (lf 3277113) (lf 2885787659) (lf 2885787659)) (node (lf 2751782949) (lf 1035947770123173978) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 1080989269256700004) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 8117414147233648443406) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 3359083) (lf 12013707411) (lf 12013707411)) (node (lf 12819243175) (lf 1026938373388664862) (lf 12819243175) (lf 12819243175)) (node (lf 8043708269824413548682) (lf 1044959918052671508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 8117261029244364079126) (lf 15906480301) (lf 15906480301))) (node (node (lf 14698111115) (lf 864785695381127212) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407855654) (lf 1026940568519524404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855378520966094717072) (lf 124806381633584) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007269) (lf 6936804522011184791584) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1089541) (lf 3326229) (lf 990900775847395398) (lf 1089541)) (node (lf 10805829777) (lf 1144019866924613639) (lf 10805829777) (lf 10805829777)) (node (lf 12819325111) (lf 1026938375670366272) (lf 12819325111) (lf 12819325111)) (node (lf 14967087313) (lf 6936642382528994508814) (lf 14967087313) (lf 14967087313))) (node (node (lf 81000834017446539126980612) (lf 3260743) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637749925) (lf 1144039658134208517) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 1135039062794436708) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 8117261028144852451348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10256524826167014998022) (lf 3539315) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695672361) (lf 1135007173198659628) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306155323589) (lf 1130500273828397082) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 7010555464011580047382) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684894357) (lf 1144008872278605868) (lf 12684894357) (lf 12684894357)) (node (lf 9076653869361651826838) (lf 9371810780636921724982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711091220) (lf 1022424880303865918) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16577650871) (lf 8560280130087163756576) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1630343) (lf 3424547) (lf 1630343) (lf 1630343)) (node (lf 12013838499) (lf 1144026464464650316) (lf 12013838499) (lf 12013838499)) (node (lf 4362592305) (lf 1144052856703139904) (lf 4362592305) (lf 4362592305)) (node (lf 1859779) (lf 5903651735997144842254) (lf 1859779) (lf 1859779))) (node (node (lf 10671480971) (lf 3424597) (lf 10671480971) (lf 10671480971)) (node (lf 1417261) (lf 139654889193477) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1130507969470382092) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 7231952420594004721684) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7896026205551422750854) (lf 105562176487429) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607889) (lf 1026938374328188972) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858300615) (lf 1022424878290599968) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587504) (lf 8117459187627968741398) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18144022454295) (lf 16912523316) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638710399003) (lf 1144052856032051254) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961242) (lf 1022438075651555408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 8117360117232259432486) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1384583) (lf 3211569) (lf 1384583) (lf 1384583)) (node (lf 1026915284316102788) (lf 125358687969380) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115691389089) (lf 9372026965513663807564) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003056068993060733092) (lf 7231844330904412749838) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805715087) (lf 3162463) (lf 10805715087) (lf 10805715087)) (node (lf 103915728511141) (lf 8486340030305348829214) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077641) (lf 1022399588717477908) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 8191210134026410508308) (lf 1941613) (lf 1941613))) (node (node (lf 12416393365) (lf 117658348462110) (lf 12416393365) (lf 12416393365)) (node (lf 33538930286629) (lf 138550947823668) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 1022421580024102948) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 8117423161029972967450) (lf 2007219) (lf 2007219))) (node (node (lf 52228882882575) (lf 1144014369366392839) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 981902378993926202) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 6051198665889813790732) (lf 16980353243) (lf 16980353243)) (node (lf 9408965512754617893054) (lf 7231979464182001549372) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 8191291221909447508030) (lf 1597573)) (node (lf 8191210140627843104918) (lf 981890280809250880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 1144052856300486714) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587351) (lf 8117396131735627300876) (lf 17114587351) (lf 17114587351))) (node (node (lf 10403029131) (lf 3440955) (lf 10403029131) (lf 10403029131)) (node (lf 3288670245) (lf 138553095921754) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 138554572980336) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 8117450176030667472910) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161207443) (lf 3506539) (lf 14161207443) (lf 14161207443)) (node (lf 16040583345) (lf 1135026963468730398) (lf 16040583345) (lf 16040583345)) (node (lf 44535388872717) (lf 1022408384944848918) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 6936696430122569564182) (lf 8523751535) (lf 8523751535))) (node (node (lf 8043618172539877081226) (lf 117659287986220) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107957911) (lf 138553766740020) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 1022439173015715888) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 8117396142730743578656) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 12953329823) (lf 117661435486284) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 8412697187890150195264) (lf 17114325179) (lf 17114325179)) (node (lf 14899970256) (lf 5903633721598635327502) (lf 14899970256) (lf 14899970256))) (node (node (lf 11611021453) (lf 3457357) (lf 11611021453) (lf 11611021453)) (node (lf 1400875) (lf 138553900974085) (lf 1400875) (lf 1400875)) (node (lf 12027736546106405347334) (lf 1144052859253276774) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175145161) (lf 720657310145576980) (lf 16175145161) (lf 16175145161))) (node (node (lf 118207768879251) (lf 3187075) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645356941328) (lf 9371783753541599313964) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8117504253868195217548) (lf 1022424877887946778) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 7010609507207108591638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832607393) (lf 105562042269748) (lf 14832607393) (lf 14832607393)) (node (lf 31339772813353) (lf 1135020368009478198) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068439) (lf 1022438074443595838) (lf 135804653068439) (lf 135804653068439)) (node (lf 135256306679992) (lf 8560081973902582349860) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 139269) (lf 3260709) (lf 139269) (lf 139269)) (node (lf 8338730055520019054755) (lf 117661569704014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362575929) (lf 1035945575730430028) (lf 4362575929) (lf 4362575929)) (node (lf 57731139018789) (lf 7010456380421731205134) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 3178841) (lf 1187857) (lf 1187857)) (node (lf 33538393350181) (lf 7084324430306089467934) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 124803965714444) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 7231970434992514236436) (lf 1941707) (lf 1941707))) (node (node (lf 3825410071) (lf 16912523271) (lf 3825410071) (lf 3825410071)) (node (lf 3959857203) (lf 8855419034664868462636) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967751) (lf 137999447425056) (lf 131405666967751) (lf 131405666967751)) (node (lf 974965) (lf 6493974574551758274586) (lf 974965) (lf 974965))) (node (node (lf 18144022421519) (lf 139646903238708) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 8412580091001303466042) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 124809468690520) (lf 122610245066955) (lf 122610245066955)) (node (lf 1139548160517701820) (lf 7010591507102250238000) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384581) (lf 3375413) (lf 1384581) (lf 1384581)) (node (lf 10847144904496058220550) (lf 16913186821) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115288670369) (lf 1144031966921736270) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 8191075022739054264334) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (node (lf 130304812916909) (lf 7527136360068471586846) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 990873288056700948) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738740763) (lf 1026907585385365534) (lf 50031738740763) (lf 50031738740763)) (node (lf 93089501971846011145191444) (lf 1026926274868150324) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716465226540187664) (lf 124805576327204) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023603) (lf 6936714450018637217824) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615247) (lf 117660227510330) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977645) (lf 138552827920442) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980353243) (lf 6936651388628737638412) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 882808886963765308) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 8117459212916736180292) (lf 1597575)) (node (lf 35736342749201) (lf 1035933474257108997) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823216672799) (lf 8412634137495366893632) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114587295) (lf 8117423153333391573004) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 7046832169) (lf 1035953265466703877) (lf 7046832169) (lf 7046832169)) (node (lf 6778626117) (lf 8855464095949909688410) (lf 6778626117) (lf 6778626117)) (node (lf 132506789404901) (lf 5903633724897170210836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 16040583311) (lf 1135032461026951198) (lf 16040583311) (lf 16040583311)) (node (lf 100344827885064449117683724) (lf 1022424877619511318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 720658409657204758) (lf 8523735119) (lf 8523735119))) (node (node (lf 14832378011) (lf 1026915279751708677) (lf 14832378011) (lf 14832378011)) (node (lf 101717107859607) (lf 1144046255204073524) (lf 101717107859607) (lf 101717107859607)) (node (lf 981902380672499858) (lf 1130507972691607612) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023655) (lf 7305766425083811184672) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 12953329817) (lf 1035940071326973957) (lf 12953329817) (lf 12953329817)) (node (lf 9371810785588751548574) (lf 8486529200181396406336) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14899871904) (lf 6936651389728249266190) (lf 14899871904) (lf 14899871904))) (node (node (lf 43432789811215) (lf 3408207) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417387) (lf 1144040757645852677) (lf 1417387) (lf 1417387)) (node (lf 127007486173379) (lf 1022399588180606988) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 6936714443421567451156) (lf 909411) (lf 909411))) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460905) (lf 8412580083304722071596) (lf 12953460905) (lf 12953460905)) (node (lf 8707854109071898083468) (lf 1130525562596212762) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111225344864161882050265136) (lf 846759199223808022) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14832607373) (lf 14362402868) (lf 14832607373) (lf 14832607373)) (node (lf 106115288719513) (lf 1135026965079343158) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 124807723810884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 7231979450987862016036) (lf 2056315) (lf 2056315)))) (node (node (node (lf 204817) (lf 3227943) (lf 204817) (lf 204817)) (node (lf 55528894308389) (lf 138552290164741) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362543153) (lf 8412697194487219961932) (lf 4362543153) (lf 4362543153)) (node (lf 107598678058756990325784612) (lf 8117261024846317568014) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5435957263) (lf 3293529) (lf 5435957263) (lf 5435957263)) (node (lf 90671650296583557193433100) (lf 864777994169122846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973352521) (lf 1022399588314824718) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 8117414150532183326740) (lf 1958091) (lf 1958091))) (node (node (lf 5972893717) (lf 837756401035460638) (lf 5972893717) (lf 5972893717)) (node (lf 12282388643) (lf 1135032461966475308) (lf 12282388643) (lf 12282388643)) (node (lf 122609439694991) (lf 1022439171941974048) (lf 122609439694991) (lf 122609439694991)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899))) (node (node (lf 52229017165839) (lf 918834388602028086) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399583387) (lf 9371810782835944980538) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 5903597691702104670220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523604031) (lf 8117423173124600873008) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1646737) (lf 3522869) (lf 1646737) (lf 1646737)) (node (lf 15503532199) (lf 139652339114110) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305052832) (lf 8855464089352839921742) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108203214782563297027211302) (lf 6936723447322287325198) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486564) (lf 1135012669817356318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 1022418280415428628) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 5903651740395191353366) (lf 16980517101) (lf 16980517101))) (node (node (lf 10404368998033136959498) (lf 1080950781048127518) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93091568025196665124454420) (lf 117661435002932) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948559) (lf 1022424878693253158) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 7231871362397781671968) (lf 1859763) (lf 1859763))) (node (node (lf 87421577519247) (lf 1080966174076698682) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 7231817308207136849932) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 8117459208518689669180) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 1044938474623008828) (lf 548869)) (node (lf 122608365592731) (lf 918839886025949248) (lf 122608365592731) (lf 122608365592731)) (node (lf 1135012671898730668) (lf 1135032462905999418) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 69825364353055) (lf 8117288045344570212364) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1138699) (lf 3522871) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 1026940570868416602) (lf 15503646887) (lf 15503646887)) (node (lf 13356277955) (lf 138553096585306) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 6936804512115580141582) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 3178857) (lf 1812127763) (lf 1812127763)) (node (lf 11879669927) (lf 963883580558786590) (lf 11879669927) (lf 11879669927)) (node (lf 13893197963) (lf 124804502585364) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 7231817313704694988822) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627475) (lf 1144001175831429150) (lf 12550627475) (lf 12550627475)) (node (lf 34638307581975) (lf 131955757547572) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432081) (lf 1130507971886301232) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 7674638256163890004000) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597587) (lf 3195157) (lf 1044942872669519940) (lf 1597587)) (node (lf 10625612834976808763408) (lf 138551350525959) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200686117047) (lf 8043708263219759530048) (lf 140200686117047) (lf 140200686117047)) (node (lf 122609976598687) (lf 5682263785514463297550) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 42334217707533) (lf 3457347) (lf 42334217707533) (lf 42334217707533)) (node (lf 15637749927) (lf 138553766739973) (lf 15637749927) (lf 15637749927)) (node (lf 1026930679425286276) (lf 9372026973210245202010) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 5903651739295679725588) (lf 15638257865) (lf 15638257865))) (node (node (lf 83572884127876) (lf 3424627) (lf 83572884127876) (lf 83572884127876)) (node (lf 1071961176731336846) (lf 1144052854421438494) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912724082829) (lf 1022405086678351898) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 6936723451720333836310) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832328845) (lf 138550008184837) (lf 14832328845) (lf 14832328845)) (node (lf 9076653869361651925158) (lf 8043645207327418089526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241689621) (lf 1022438074309378108) (lf 6241689621) (lf 6241689621)) (node (lf 17114783927) (lf 891800693055733792) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1171591) (lf 3277089) (lf 1171591) (lf 1171591)) (node (lf 87650737709102135901454371) (lf 138552156397644) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356228129) (lf 9371981922920320254016) (lf 35738356228129) (lf 35738356228129)) (node (lf 811043) (lf 675618015336906766) (lf 811043) (lf 811043))) (node (node (lf 9961593097067773902854) (lf 3244369) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1400971) (lf 1144046255673950320) (lf 1400971) (lf 1400971)) (node (lf 8486466154191170060422) (lf 1022413881831981068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 6936723450620822208532) (lf 811051) (lf 811051))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 1135019267826745388) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232104501263) (lf 1130506871300915232) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057660081) (lf 8117423158830949711894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 990895282450497676) (lf 131948911951877) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953526425) (lf 1135033562149208118) (lf 12953526425) (lf 12953526425)) (node (lf 52233044189211) (lf 124807858028614) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089211) (lf 891802892078989348) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1106053) (lf 3457325) (lf 1106053) (lf 1106053)) (node (lf 774711505958748292) (lf 119861129814106) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691421873) (lf 1135033563625603148) (lf 106115691421873) (lf 106115691421873)) (node (lf 134705543946405) (lf 6789122473134578204686) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5436088337) (lf 3473755) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 8855256897381701435422) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012103) (lf 1022431474152505358) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 7674701299961603538964) (lf 2056363) (lf 2056363))) (node (node (lf 10805780631) (lf 918821194462494750) (lf 10805780631) (lf 10805780631)) (node (lf 31339638579221) (lf 9372026947921477763116) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 1022418281489170468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056437) (lf 7010609509406131847194) (lf 2056437) (lf 2056437))) (node (node (lf 52228882915343) (lf 138550680002614) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150619963546) (lf 9371864826031473524794) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 639588118806249484) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678910) (lf 882806687940509752) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 8117450202418946539582) (lf 1138821)) (node (lf 122608365592719) (lf 117660630163520) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823350956091) (lf 9371981919621785370682) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587355) (lf 8117315066942334484492) (lf 17114587355) (lf 17114587355))) (node (node (lf 5033271307) (lf 3309881) (lf 5033271307) (lf 5033271307)) (node (lf 3288670247) (lf 1080983764853276677) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 138553767673956) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 8191201123528620867598) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 3391851) (lf 14161191059) (lf 14161191059)) (node (lf 11879637135) (lf 138552827691038) (lf 11879637135) (lf 11879637135)) (node (lf 1679437) (lf 1022401787874983958) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 8191048005539336503318) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14698373275) (lf 864785695515344940) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407855638) (lf 1080983764853276724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 138000521166896) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 7010591498306157215776) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 106501) (lf 3162391) (lf 1044949469739286608) (lf 106501)) (node (lf 12953329823) (lf 1144019867529101376) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309471) (lf 1080981571198910528) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967087265) (lf 7010429358823966933006) (lf 14967087265) (lf 14967087265))) (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416589993) (lf 1144039658604183652) (lf 12416589993) (lf 12416589993)) (node (lf 12027628456416746422278) (lf 9372026978707803340900) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132506789388457) (lf 7010483405318030360596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10256632912558071889926) (lf 3252619) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 62126769446957) (lf 8486340038001930223660) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 1022420479841370138) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089199) (lf 792716003695263766) (lf 2089199) (lf 2089199))) (node (node (lf 14832378005) (lf 1144008871808172039) (lf 14832378005) (lf 14832378005)) (node (lf 9076653868811560468630) (lf 8855355989767643299894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 1022431477373730878) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577798329) (lf 7231871364596804927524) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 139271) (lf 3178789) (lf 139271) (lf 139271)) (node (lf 11476983971) (lf 1144026463994478599) (lf 11476983971) (lf 11476983971)) (node (lf 4362592289) (lf 963883583645794380) (lf 4362592289) (lf 4362592289)) (node (lf 1859747) (lf 6493947546356924235790) (lf 1859747) (lf 1859747))) (node (node (lf 113810124955787) (lf 3473749) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941055131661) (lf 139654889250942) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528773) (lf 1022424876948422668) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 828743701202665492) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 126452897726469) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 1080981569856733228) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609573945547) (lf 1022425977802244128) (lf 122609573945547) (lf 122609573945547)) (node (lf 1085498367919390896) (lf 990874387568328726) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18144022454287) (lf 16911859719) (lf 18144022454287) (lf 18144022454287)) (node (lf 32439015923739) (lf 7527136375461634375738) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 1022439175163199568) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703836) (lf 8117414160427787976742) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1646727) (lf 3244337) (lf 1646727) (lf 1646727)) (node (lf 1368103) (lf 126458199580774) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 1144052857508446284) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456911) (lf 3318163) (lf 11879456911) (lf 11879456911)) (node (lf 97318390243469) (lf 8855274911780210950174) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 1022401787740766228) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584194661) (lf 8117450179329202356244) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416458905) (lf 117658348478494) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286613) (lf 918839882200645684) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434573) (lf 1130507971080994852) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 891797394520850458) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431767) (lf 864793387331960837) (lf 52231030431767) (lf 52231030431767)) (node (lf 35738222026805) (lf 1026938375267713082) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810651) (lf 6936642381429482881036) (lf 1810651) (lf 1810651)) (node (lf 8523751489) (lf 855787289199493180) (lf 8523751489) (lf 8523751489))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 990896377800884286) (lf 1138823)) (node (lf 8191210140627843104910) (lf 1026926274868150277) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576148511) (lf 7600977398250670227520) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967038111) (lf 7231970430594467725324) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 3473723) (lf 11476770955) (lf 11476770955)) (node (lf 3825541157) (lf 138553095938138) (lf 3825541157) (lf 3825541157)) (node (lf 6778560579) (lf 1144046261109768304) (lf 6778560579) (lf 6778560579)) (node (lf 108807456308923179341512744) (lf 8191345238716696985614) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3539307) (lf 12013756563) (lf 12013756563)) (node (lf 16040468623) (lf 9371927861033094037534) (lf 16040468623) (lf 16040468623)) (node (lf 51132727140365) (lf 1022413882503069718) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 7010483406417541988374) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805797013) (lf 117659288002604) (lf 10805797013) (lf 10805797013)) (node (lf 105015777091751) (lf 1144039658134208564) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 1130525564072607792) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 8191183119025716002848) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1155205) (lf 3293463) (lf 1155205) (lf 1155205)) (node (lf 1319065) (lf 981896877879017548) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 8855419045659984740416) (lf 12819292319) (lf 12819292319)) (node (lf 122060556337312) (lf 6124994650483552600078) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 13758734477) (lf 3490125) (lf 13758734477) (lf 13758734477)) (node (lf 3020251171) (lf 138553901228134) (lf 3020251171) (lf 3020251171)) (node (lf 118211393167559) (lf 1144052859924365424) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145129) (lf 8117288049742616723476) (lf 16175145129) (lf 16175145129))) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460909) (lf 7527136367765052981292) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 1022431474957811738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 7231970436092025864214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684796045) (lf 105562176487476) (lf 12684796045) (lf 12684796045)) (node (lf 35737953542185) (lf 1080981570527821878) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951430) (lf 1130524465500487742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16510779576) (lf 7231970443788607258660) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 204805) (lf 3309861) (lf 204805) (lf 204805)) (node (lf 1351717) (lf 981897977390645326) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 1080981572004216908) (lf 4362575921) (lf 4362575921)) (node (lf 107598678076773038304280644) (lf 7231817309306648477710) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1140973581) (lf 3211609) (lf 1140973581) (lf 1140973581)) (node (lf 26941055082509) (lf 8855211861385427648542) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 1022438071088152588) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 7305757411287486660628) (lf 1941675) (lf 1941675))) (node (node (lf 5972893719) (lf 774706006252159006) (lf 5972893719) (lf 5972893719)) (node (lf 3557187619) (lf 1135026964408254508) (lf 3557187619) (lf 3557187619)) (node (lf 114912858267791) (lf 1022438072430329888) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007735) (lf 6789122479731647971354) (lf 1007735) (lf 1007735))) (node (node (lf 34636831121431) (lf 139646432870407) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 8486367067296275890234) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 127558583386200) (lf 122610245066907) (lf 122610245066907)) (node (lf 9335178535360133824700) (lf 8117396151526836600880) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646725) (lf 3424565) (lf 1646725) (lf 1646725)) (node (lf 88859811120682653817520134) (lf 16913186949) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7121298999747529801888) (lf 8412697195586731589710) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214782563847118798918) (lf 6936714440123032567822) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14026940557) (lf 3424613) (lf 14026940557) (lf 14026940557)) (node (lf 103915460010125) (lf 963875883977277470) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107553867) (lf 1022408384810631188) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 1044916484390453268) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738707987) (lf 1026907585519583262) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025198314593337380) (lf 1035933474257109044) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 1044959919126413348) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 7231862355198526914592) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282395) (lf 117660227526714) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187757) (lf 1144031965579558970) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353229) (lf 7231799293808627335180) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 8117450201319434911804) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 8560181070686570725444) (lf 1204363)) (node (lf 10625612834976808763408) (lf 1080969471201902597) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691405495) (lf 8855355995265201438784) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099727) (lf 8117450174931155845132) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11476885643) (lf 3375425) (lf 11476885643) (lf 11476885643)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 125907840311491) (lf 1135032465053483098) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 6936651393026784149524) (lf 15638257893) (lf 15638257893))) (node (node (lf 3556941843) (lf 3457393) (lf 3556941843) (lf 3556941843)) (node (lf 855780697633505422) (lf 9371972897029367824414) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947084) (lf 1022425977131155478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 8117288050842128351254) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094669) (lf 1026915281966759980) (lf 10403094669) (lf 10403094669)) (node (lf 135802102669463) (lf 139654889193524) (lf 135802102669463) (lf 135802102669463)) (node (lf 5570600981) (lf 1022424880169648188) (lf 5570600981) (lf 5570600981)) (node (lf 2023639) (lf 7674701306558673305632) (lf 2023639) (lf 2023639)))) (node (node (node (lf 122887) (lf 3277083) (lf 122887) (lf 122887)) (node (lf 12953329809) (lf 1035940073541779532) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 8855464081656258527296) (lf 1581121) (lf 1581121)) (node (lf 14765654176) (lf 7010438366023221690382) (lf 14765654176) (lf 14765654176))) (node (node (lf 9961376916589078724614) (lf 3440975) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11611234467) (lf 1144040757645852679) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 1022401787203895308) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 7010501419716539875348) (lf 1007727) (lf 1007727))) (node (node (lf 118208171532435) (lf 3408255) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174686377) (lf 8855301941074556616748) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 1022407286104293408) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 8117414151631694954518) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 846764701211852940) (lf 119855693643828) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12953526455) (lf 8486529194683838267446) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 1022438074846249028) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 7305793448880598712356) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335889) (lf 3260711) (lf 335889) (lf 335889)) (node (lf 55528894341157) (lf 138552290615374) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543137) (lf 1135026966555738188) (lf 4362543137) (lf 4362543137)) (node (lf 107598678076771388835266596) (lf 8191048001141289992206) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731789) (lf 3342681) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307651620) (lf 1080950779504132126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 1022401787338113038) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 8191201126827155750932) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 837756401169678366) (lf 3825475609) (lf 3825475609)) (node (lf 12282388627) (lf 9371972904725949218860) (lf 12282388627) (lf 12282388627)) (node (lf 122609439662223) (lf 1130525562998865952) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 7674566195271317061658) (lf 811059) (lf 811059))) (node (node (lf 17044242358287) (lf 1035927976698888197) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911276699) (lf 963882482926190650) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 6051171644292049518604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457101795695841518534718) (lf 8117450194722365145136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384601) (lf 3359031) (lf 1384601) (lf 1384601)) (node (lf 127005875314855) (lf 139652339056647) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194036617376) (lf 1135032464248176718) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407277777095) (lf 7305658328797149446158) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8707655931444491223180) (lf 9371810767442782191646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698520779) (lf 1022420479438716948) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 6493947550754970746902) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671579283) (lf 138549068546053) (lf 10671579283) (lf 10671579283)) (node (lf 1499191) (lf 1080976068271767604) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 1022425978204897318) (lf 14027448465) (lf 14027448465)) (node (lf 1728691) (lf 747685504979615776) (lf 1728691) (lf 1728691))) (node (node (lf 105014032031895) (lf 138550948438074) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091067) (lf 1135026965347778618) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 936852082492309564) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286731) (lf 3211529) (lf 8191345264005464424508) (lf 286731)) (node (lf 105014031999119) (lf 918839886160166976) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 9371972912422530613306) (lf 1564735) (lf 1564735)) (node (lf 1576329145188204574) (lf 7231862344203410636812) (lf 1576329145188204574) (lf 1576329145188204574))) (node (node (lf 1006739467) (lf 3178809) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 1035947767908483077) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713411) (lf 1144034166481862746) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7010609502809062080526) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 12819243179) (lf 1135020366398865438) (lf 12819243179) (lf 12819243179)) (node (lf 14698504387) (lf 1022438071625023508) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 7305604289999667413014) (lf 16980484301) (lf 16980484301))) (node (node (lf 14698111123) (lf 94567060111404) (lf 14698111123) (lf 14698111123)) (node (lf 65425170161703) (lf 16913186868) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948553) (lf 1022424879364341808) (lf 16174948553) (lf 16174948553)) (node (lf 958517) (lf 8117360113933724549152) (lf 958517) (lf 958517)))) (node (node (node (lf 1597603) (lf 3277077) (lf 8191345268403510935620) (lf 1597603)) (node (lf 1297071879269580816) (lf 138551351107648) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12953575583) (lf 8855365002464456196160) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 5903624714399380570126) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9887652990688889487364) (lf 3490115) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879653541) (lf 138553767010404) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878448541828) (lf 1144052858447970394) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257833) (lf 7010456383720266088468) (lf 15638257833) (lf 15638257833))) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (node (lf 1071961176328683662) (lf 138550008250412) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 112713566560397) (lf 1130491477735243802) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 7305658333195195957270) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832607387) (lf 138550008913964) (lf 14832607387) (lf 14832607387)) (node (lf 9076653869361651925142) (lf 8855301946572114755638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711205956) (lf 1044959920737026108) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16577781975) (lf 990879885126467616) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3293473) (lf 1237127) (lf 1237127)) (node (lf 11208532131) (lf 138552156414028) (lf 11208532131) (lf 11208532131)) (node (lf 4362592313) (lf 1135039060378517568) (lf 4362592313) (lf 4362592313)) (node (lf 1876195) (lf 8117243010447808053262) (lf 1876195) (lf 1876195))) (node (node (lf 10671497359) (lf 3260753) (lf 10671497359) (lf 10671497359)) (node (lf 12550758563) (lf 1144046255204073479) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 1022420478901846028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007659) (lf 6936768486617095995412) (lf 1007659) (lf 1007659))) (node (node (lf 7896026202252887867526) (lf 3277185) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 9371864818334892130348) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465414) (lf 1022421579755667488) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789224625) (lf 8117450180428713984022) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990895282853150860) (lf 131950321729588) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 864792845495894168) (lf 1135039059707428918) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 52232909905995) (lf 1022439174492110918) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056411) (lf 1044925280483475492) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1187975) (lf 3506477) (lf 1187975) (lf 1187975)) (node (lf 8412490009117514285188) (lf 119861129830490) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 9371981929517390020684) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041039229124) (lf 6936696425724523053070) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436219409) (lf 3490139) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511147) (lf 1135007172259135518) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399365) (lf 124804099932174) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 855765298966937620) (lf 1663147) (lf 1663147))) (node (node (lf 12416393367) (lf 927828393583034398) (lf 12416393367) (lf 12416393367)) (node (lf 33538661834773) (lf 1144052855360962604) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125265038) (lf 1022420480512458788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007267) (lf 8191201130125690634266) (lf 2007267) (lf 2007267))) (node (node (lf 52231030431771) (lf 138550679355399) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224218816401005428890) (lf 8486430117691059191866) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 8117206980551277395980) (lf 6241869901) (lf 6241869901)) (node (lf 1148555360443547838) (lf 8117450199120411656248) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 8191237178713918963774) (lf 1204357)) (node (lf 7010483411371519295630) (lf 117660630179904) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738356211743) (lf 1135039059975864378) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070879) (lf 7231952416195958210572) (lf 14967070879) (lf 14967070879))) (node (node (lf 1812062219) (lf 3359035) (lf 1812062219) (lf 1812062219)) (node (lf 3825541159) (lf 1080983766262743130) (lf 3825541159) (lf 3825541159)) (node (lf 14161633475) (lf 1144039664040001636) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 7674701296663068655630) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (node (lf 16040468647) (lf 1144031963700510750) (lf 16040468647) (lf 16040468647)) (node (lf 42336231399437) (lf 1022405086409916438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 6493974572352735019030) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 918828887084204037) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 138553095569460) (lf 105015777091763) (lf 105015777091763)) (node (lf 745555) (lf 1022438073504071728) (lf 745555) (lf 745555)) (node (lf 2023543) (lf 7231952427191074488352) (lf 2023543) (lf 2023543)))) (node (node (node (lf 172037) (lf 3211543) (lf 999920069864292440) (lf 172037)) (node (lf 1319071) (lf 927853682484691020) (lf 1319071) (lf 1319071)) (node (lf 140200551866551) (lf 138552827969600) (lf 140200551866551) (lf 140200551866551)) (node (lf 14966988961) (lf 7674512145478718750734) (lf 14966988961) (lf 14966988961))) (node (node (lf 11610988683) (lf 3375437) (lf 11610988683) (lf 11610988683)) (node (lf 15637815465) (lf 1144039658738401380) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 1144052859119059044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 7231844334202947633172) (lf 15638241481) (lf 15638241481))) (node (node (lf 10256632915856673923078) (lf 3309943) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11215908654132547092496) (lf 8855274919476792344620) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306155323533) (lf 1022421579353014298) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958095) (lf 8117360108436166410262) (lf 1958095) (lf 1958095))) (node (node (lf 12684894349) (lf 1144008872412823596) (lf 12684894349) (lf 12684894349)) (node (lf 1515577) (lf 1135019268497834038) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1130517868430622782) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443580601) (lf 7231916400593078714404) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 335879) (lf 3195173) (lf 335879) (lf 335879)) (node (lf 12013854883) (lf 1144026464598868044) (lf 12013854883) (lf 12013854883)) (node (lf 35738222010417) (lf 1135020369485873228) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 6789095451536813932558) (lf 1876069) (lf 1876069))) (node (node (lf 13892837519) (lf 3490133) (lf 13892837519) (lf 13892837519)) (node (lf 24741897609229) (lf 139654889193479) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 1022425976460066828) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 8117396136133673811988) (lf 1941731) (lf 1941731))) (node (node (lf 1677910037) (lf 131950455947269) (lf 1677910037) (lf 1677910037)) (node (lf 1466419) (lf 138552827805740) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 1022431475360464928) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367650955440) (lf 8191345243114743496726) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 34636831121435) (lf 16912539700) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665770) (lf 963875885856325690) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 124809334456408) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548161054703804) (lf 8191345251910836518950) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1187973) (lf 3260721) (lf 1187973) (lf 1187973)) (node (lf 30239321546787) (lf 131955757719664) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557171361) (lf 981902380336103502) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 720654011610693646) (lf 1892455) (lf 1892455))) (node (node (lf 14026940559) (lf 3514795) (lf 14026940559) (lf 14026940559)) (node (lf 130304007577765) (lf 1135009371282423838) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1022405086275698708) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 8191237155624174780436) (lf 7584194637) (lf 7584194637))) (node (node (lf 828750302635278484) (lf 981871589111578654) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339638464533) (lf 117660629598260) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523155985) (lf 1022424878559035428) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023651) (lf 990876586591584282) (lf 2023651) (lf 2023651))) (node (node (lf 52231030431759) (lf 864793391962521658) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738222026797) (lf 1035945574522470458) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766861) (lf 7674512144379207122956) (lf 139103053766861) (lf 139103053766861)) (node (lf 25770836080) (lf 8117423179721670639676) (lf 25770836080) (lf 25770836080))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 999903577189843006) (lf 1204359)) (node (lf 8191210140627843072142) (lf 1026926277083037760) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705591) (lf 963882483328843840) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 846753701665669132) (lf 17114587343) (lf 17114587343))) (node (node (lf 13624254603) (lf 3506491) (lf 13624254603) (lf 13624254603)) (node (lf 7046766629) (lf 1144034161046044762) (lf 7046766629) (lf 7046766629)) (node (lf 5167980613) (lf 139654889914494) (lf 5167980613) (lf 5167980613)) (node (lf 13282160193960348811304) (lf 8560280120191559106574) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 12819194023) (lf 8486529181489698734110) (lf 12819194023) (lf 12819194023)) (node (lf 51132458639373) (lf 1022420479572934678) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 7231844335302459260950) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805797005) (lf 981879282806915077) (lf 10805797005) (lf 10805797005)) (node (lf 105015777091735) (lf 138553900974132) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 1022420481854636088) (lf 14698569923) (lf 14698569923)) (node (lf 1684415537855905846) (lf 7010609512704666730528) (lf 1684415537855905846) (lf 1684415537855905846)))) (node (node (node (lf 1220741) (lf 3326231) (lf 1220741) (lf 1220741)) (node (lf 1319057) (lf 981896878013235276) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 1135026965750431808) (lf 17114325175) (lf 17114325175)) (node (lf 14899970208) (lf 6493929531958414721038) (lf 14899970208) (lf 14899970208))) (node (node (lf 7527046280383705464964) (lf 3539277) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959791659) (lf 138553900974087) (lf 3959791659) (lf 3959791659)) (node (lf 127007486189767) (lf 1022395190134030348) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855486620552901755048) (lf 6125057704176870785044) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118208171548823) (lf 3416479) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686289) (lf 963875884916801580) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 124804905238554) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584161841) (lf 7305757412386998288406) (lf 7584161841) (lf 7584161841))) (node (node (lf 14832279693) (lf 112159112134708) (lf 14832279693) (lf 14832279693)) (node (lf 11511056563710617518104) (lf 138552827887670) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 999917328870719638) (lf 1022425980218163268) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16510681272) (lf 846766895805202468) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 335877) (lf 3162407) (lf 335877) (lf 335877)) (node (lf 55528894275619) (lf 981897977524863054) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362575905) (lf 138552828067916) (lf 4362575905) (lf 4362575905)) (node (lf 107598678076773038304280612) (lf 7305604285601620901902) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731791) (lf 3227993) (lf 2214731791) (lf 2214731791)) (node (lf 33538393350157) (lf 1135001674700914718) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 1022439170599796748) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 7674692292762348781588) (lf 1958115) (lf 1958115))) (node (node (lf 2214797333) (lf 86870344499230) (lf 2214797333) (lf 2214797333)) (node (lf 3959873587) (lf 9371927868729675431980) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945487) (lf 1130524463487221792) (lf 122609573945487) (lf 122609573945487)) (node (lf 974947) (lf 6936696432321592819738) (lf 974947) (lf 974947))) (node (node (lf 52229017165847) (lf 139647037456436) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124557991190806554) (lf 8855301948771138011194) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 1022439175968505948) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 8191183127821809025072) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253521) (lf 3473717) (lf 1253521) (lf 1253521)) (node (lf 10847144912192706764806) (lf 16913186823) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 869299194305118384) (lf 8486484171881704013902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214782563847118798886) (lf 7010501416418004992014) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (node (lf 130304812884109) (lf 8043645194133278556190) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107521035) (lf 1022413882368851988) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 8191345242015231868948) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707979) (lf 1035914784640122910) (lf 50031738707979) (lf 50031738707979)) (node (lf 93091568025198314593337364) (lf 138551350526004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 1022420480646676518) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056403) (lf 8117306070738196004896) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282391) (lf 981886982274367546) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953559227) (lf 8412697184591615311930) (lf 12953559227) (lf 12953559227)) (node (lf 1810637) (lf 675616915825278988) (lf 1810637) (lf 1810637)) (node (lf 3227907) (lf 8191237177614407335996) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335435) (lf 3244303) (lf 936856480538820676) (lf 1335435)) (node (lf 1297054836638023696) (lf 1080969472745799744) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953575611) (lf 1135019269168922688) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612375) (lf 891789697939456012) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13624369291) (lf 3440961) (lf 13624369291) (lf 13624369291)) (node (lf 11342766245) (lf 1035953267681312868) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 9371972930014716657754) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145191) (lf 7010438369321756573716) (lf 16175145191) (lf 16175145191))) (node (node (lf 3556974613) (lf 3482023) (lf 3556974613) (lf 3556974613)) (node (lf 1071961176731369638) (lf 1135033560538595358) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939107644646129676) (lf 1022431474689376278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 8191075027137100775446) (lf 17114734831) (lf 17114734831))) (node (node (lf 12684845205) (lf 1035922479140667397) (lf 12684845205) (lf 12684845205)) (node (lf 105015642742935) (lf 7084387493895012302902) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241853509) (lf 1130512370738184252) (lf 6241853509) (lf 6241853509)) (node (lf 2023607) (lf 8117423164328507850784) (lf 2023607) (lf 2023607)))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 1080976068271767557) (lf 1335331) (lf 1335331)) (node (lf 35738356260897) (lf 1135032463308652608) (lf 35738356260897) (lf 35738356260897)) (node (lf 827491) (lf 7231799294908138962958) (lf 827491) (lf 827491))) (node (node (lf 81605370651179753903570950) (lf 3457359) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550774955) (lf 138554572144645) (lf 12550774955) (lf 12550774955)) (node (lf 127008023109831) (lf 1022405085738827788) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 7231862348601457147924) (lf 909387) (lf 909387))) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460881) (lf 1135012670756880428) (lf 12953460881) (lf 12953460881)) (node (lf 52232238784583) (lf 1022408385615937568) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 8191201127926667378710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990879889287708812) (lf 125351036878853) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12416639145) (lf 8855464076158700388406) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 1130524465903140932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 882795692824231972) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598033) (lf 3309863) (lf 598033) (lf 598033)) (node (lf 88253503491431971867082756) (lf 138552290631758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362477601) (lf 8855464088253328293964) (lf 4362477601) (lf 4362477601)) (node (lf 130307766132933) (lf 6051252710184853962766) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473613) (lf 3359067) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 138549068726302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047159881) (lf 1022405085873045518) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 8560136008302017871892) (lf 1859787) (lf 1859787))) (node (node (lf 5972959257) (lf 864777998799732766) (lf 5972959257) (lf 5972959257)) (node (lf 12550824099) (lf 1135033561478119468) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297862) (lf 1044959918857977888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 8117288053041151606810) (lf 679987) (lf 679987))) (node (node (lf 34636696870935) (lf 1080963975053443126) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911211163) (lf 8486421110491804434490) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 6493893502061884063756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310257855) (lf 891809489148756016) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646745) (lf 3408183) (lf 1646745) (lf 1646745)) (node (lf 12282290339) (lf 139652339130494) (lf 12282290339) (lf 12282290339)) (node (lf 869298094524989600) (lf 1135033563759820878) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108608413863) (lf 7010555459613533536270) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 963882481047142430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1022421578950361108) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 6789095455934860443670) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671579275) (lf 138549069389854) (lf 10671579275) (lf 10671579275)) (node (lf 65425170178103) (lf 138552155930676) (lf 65425170178103) (lf 65425170178103)) (node (lf 132505178595473) (lf 1022431475763118118) (lf 132505178595473) (lf 132505178595473)) (node (lf 9224480056518695862450) (lf 6789194540624220913696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218076311) (lf 138550948454458) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953559213) (lf 9371927876426256826426) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 6493974566855176880140) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 8117504244514963456060) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548899) (lf 3227913) (lf 8560280145480326545468) (lf 548899)) (node (lf 122606218043535) (lf 927847085280706624) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356244535) (lf 8855473085556978401338) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 7231871351402665394188) (lf 14967070935) (lf 14967070935))) (node (node (lf 1812045835) (lf 3227961) (lf 1812045835) (lf 1812045835)) (node (lf 1384489) (lf 1035947769988956250) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 1035953272982913124) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 846754801177296910) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 11879669903) (lf 981902377114877982) (lf 11879669903) (lf 11879669903)) (node (lf 14698504331) (lf 1022439171136667668) (lf 14698504331) (lf 14698504331)) (node (lf 16980484269) (lf 7674539171474529533974) (lf 16980484269) (lf 16980484269))) (node (node (lf 12550627467) (lf 864785690750451717) (lf 12550627467) (lf 12550627467)) (node (lf 93694038668630720082395158) (lf 139652339056692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948497) (lf 1022431476434206768) (lf 16174948497) (lf 16174948497)) (node (lf 2072821) (lf 8191147090228696973344) (lf 2072821) (lf 2072821)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 8560280149878373056580) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 1144019867394883648) (lf 10805829785) (lf 10805829785)) (node (lf 17114341567) (lf 1135020368680566848) (lf 17114341567) (lf 17114341567)) (node (lf 9371950412022486253726) (lf 6051198666989325418510) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9887797105876965343236) (lf 3162439) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416524453) (lf 138553767026788) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878649892996) (lf 1135033565236215908) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175145189) (lf 7231817312605183361044) (lf 16175145189) (lf 16175145189))) (node (node (lf 84022336846697872777953286) (lf 3506547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 6863008545114027376684) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 1022413882771505178) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 747680007421476886) (lf 1958119) (lf 1958119))) (node (node (lf 10805747853) (lf 1144008871808172037) (lf 10805747853) (lf 10805747853)) (node (lf 9076626847213796245654) (lf 1135012671427969078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262308438036) (lf 1130531062436134972) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16577781943) (lf 8191345248612301635616) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 11476967587) (lf 1144026463994478597) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 9372026958916594040896) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892579) (lf 8191029986742780477454) (lf 1892579) (lf 1892579))) (node (node (lf 13892722831) (lf 3375445) (lf 13892722831) (lf 13892722831)) (node (lf 12550758539) (lf 1144046255808168048) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 1022421578413490188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 8117360107336654782484) (lf 614443) (lf 614443))) (node (node (lf 7896026205551489900678) (lf 3309953) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833297) (lf 1135020367338389548) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465358) (lf 1130507970812559392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587536) (lf 891795195497594902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302559) (lf 16911859717) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 124808529117264) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 8191345250811324891172) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253511) (lf 3522861) (lf 1253511) (lf 1253511)) (node (lf 1026913085091496068) (lf 125358687952996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691389105) (lf 1135039061183823948) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041039229092) (lf 7010483402019495477262) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9731956877) (lf 3539291) (lf 9731956877) (lf 9731956877)) (node (lf 103915460059277) (lf 7084387480700872769566) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012101) (lf 1022438071222370318) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 8117423157731438084116) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780629) (lf 927828393717252126) (lf 10805780629) (lf 10805780629)) (node (lf 29140480991253) (lf 138550679355444) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 1130506871569350692) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007251) (lf 7231979445490303877146) (lf 2007251) (lf 2007251))) (node (node (lf 34636696838159) (lf 138550680018998) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227823600260169882) (lf 1135020368277913658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197)) (node (lf 1148555359906676926) (lf 990893079266000952) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8117459209618201296958) (lf 1335429)) (node (lf 8191075032088930599054) (lf 981890277923356677) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956087) (lf 9372026955618059157562) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967038159) (lf 828739303156154380) (lf 14967038159) (lf 14967038159))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 7046766631) (lf 138553095569413) (lf 7046766631) (lf 7046766631)) (node (lf 8338874188302428700867) (lf 138553901891686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 8117423154432903200782) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 12819243151) (lf 8412697169198452523038) (lf 12819243151) (lf 12819243151)) (node (lf 51132727140421) (lf 1022407285433204758) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 6789122477532624715798) (lf 7584211047) (lf 7584211047))) (node (node (lf 120409073868939) (lf 918828890909671468) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717107957927) (lf 1144034160575987764) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698602707) (lf 1130524464560963632) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 828750298272432160) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 303109) (lf 3227927) (lf 1044956066809086040) (lf 303109)) (node (lf 10805829777) (lf 117661435469900) (lf 10805829777) (lf 10805829777)) (node (lf 12819325087) (lf 1144031965982212160) (lf 12819325087) (lf 12819325087)) (node (lf 14832771233) (lf 5682272792713718054926) (lf 14832771233) (lf 14832771233))) (node (node (lf 13758472331) (lf 3440973) (lf 13758472331) (lf 13758472331)) (node (lf 15637881001) (lf 1080990361923141637) (lf 15637881001) (lf 15637881001)) (node (lf 12027736542807803314182) (lf 1135039062928654438) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241449) (lf 7674566191972782178324) (lf 15638241449) (lf 15638241449))) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124835161333628944) (lf 1135009372221947948) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8707854109071898132676) (lf 1130507970409906202) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 6936804516513626652694) (lf 1974385) (lf 1974385))) (node (node (lf 14832377997) (lf 105557411659781) (lf 14832377997) (lf 14832377997)) (node (lf 35737953558581) (lf 8855364996966898057270) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 124807321157694) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510779624) (lf 8117360116132747804708) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 598023) (lf 3227941) (lf 598023) (lf 598023)) (node (lf 12013887651) (lf 117661569687630) (lf 12013887651) (lf 12013887651)) (node (lf 35738222010401) (lf 981902380201885772) (lf 35738222010401) (lf 35738222010401)) (node (lf 59930430971941) (lf 6936669404126758780942) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7600770206283894702214) (lf 3539285) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538124898317) (lf 139654889267326) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973286983) (lf 1022431474018287628) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 7010609506107596963860) (lf 2056429) (lf 2056429))) (node (node (lf 2214797335) (lf 16912539653) (lf 2214797335) (lf 2214797335)) (node (lf 3691421747) (lf 1144031964640034860) (lf 3691421747) (lf 3691421747)) (node (lf 122609573945543) (lf 124805307891744) (lf 122609573945543) (lf 122609573945543)) (node (lf 1085497268139327664) (lf 8560280124589605617686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 52229017165851) (lf 139646432870405) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 8043645209526441345082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 122052435230808) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054572732) (lf 6936804530807277813808) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253509) (lf 3309873) (lf 1253509) (lf 1253509)) (node (lf 10846928731713944436742) (lf 131955757736048) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115557105825) (lf 138552828084302) (lf 106115557105825) (lf 106115557105825)) (node (lf 65427989127207) (lf 8117288046444081840142) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511117) (lf 9371783745845017919518) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 1130491477332590612) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 8560172037099036901396) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269787) (lf 981871589245796382) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 981890277923356724) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418129) (lf 1022431475628900388) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023635) (lf 8560280126788628873242) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615255) (lf 864793392096739386) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 1080981570796257338) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 8117234002149041668108) (lf 14832853197) (lf 14832853197)) (node (lf 25770836032) (lf 8191210156016643063868) (lf 25770836032) (lf 25770836032))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 8191345265104976052286) (lf 1335431)) (node (lf 1318945) (lf 1026926277217255488) (lf 1318945) (lf 1318945)) (node (lf 69823216705567) (lf 8043699256020504772672) (lf 69823216705567) (lf 69823216705567)) (node (lf 14966972575) (lf 8117414146134136815628) (lf 14966972575) (lf 14966972575))) (node (node (lf 10403045515) (lf 3522875) (lf 10403045515) (lf 10403045515)) (node (lf 3825606697) (lf 1144034161180262490) (lf 3825606697) (lf 3825606697)) (node (lf 6778593349) (lf 8486529214475047567450) (lf 6778593349) (lf 6778593349)) (node (lf 13282160193960214593576) (lf 5682272796012252938260) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819193999) (lf 8855464062964560855070) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947140) (lf 1130506870629826582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 7674566193072293806102) (lf 7449927759) (lf 7449927759))) (node (node (lf 12684894363) (lf 981879285692973100) (lf 12684894363) (lf 12684894363)) (node (lf 135802505339063) (lf 138554572144692) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569875) (lf 1022424879901212728) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 8191201133424225517600) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 1581217) (lf 1026932871938015237) (lf 1581217) (lf 1581217)) (node (lf 17114325151) (lf 9371927879724791709760) (lf 17114325151) (lf 17114325151)) (node (lf 122060556337312) (lf 6789077437138304417806) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 1171471) (lf 3359055) (lf 1171471) (lf 1171471)) (node (lf 3020251147) (lf 138553901244518) (lf 3020251147) (lf 3020251147)) (node (lf 127008023060679) (lf 1022398488668962828) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 6493992585651732906004) (lf 892971) (lf 892971))) (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (node (lf 16174686381) (lf 8043645201829859950636) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 1022438072027676698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7583965233) (lf 7674692293861860409366) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832607381) (lf 14362386484) (lf 14832607381) (lf 14832607381)) (node (lf 106115288719529) (lf 8855419040162426601526) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 1022431477776384068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16376463544) (lf 8117414159328276348964) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 598021) (lf 3211559) (lf 598021) (lf 598021)) (node (lf 55528357437477) (lf 1026933971449659397) (lf 55528357437477) (lf 55528357437477)) (node (lf 35737953509409) (lf 1144031966787518540) (lf 35737953509409) (lf 35737953509409)) (node (lf 107598382910851810972958756) (lf 7674539167076483022862) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3288473615) (lf 3277145) (lf 3288473615) (lf 3288473615)) (node (lf 33538124849165) (lf 9371720695450234617886) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 846758099712180244) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 819742002660163614) (lf 3825410069) (lf 3825410069)) (node (lf 12550856883) (lf 8855464070661142249516) (lf 12550856883) (lf 12550856883)) (node (lf 113813078204559) (lf 999887084851019808) (lf 113813078204559) (lf 113813078204559)) (node (lf 974931) (lf 7010483408616565243930) (lf 974931) (lf 974931))) (node (node (lf 34636831121423) (lf 864791192939266102) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559963) (lf 1135012671696404538) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 5534662810227242549260) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523800671) (lf 7231970450385677025328) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1384593) (lf 3506485) (lf 1384593) (lf 1384593)) (node (lf 12282306727) (lf 16913186951) (lf 12282306727) (lf 12282306727)) (node (lf 869299194305118368) (lf 1135026966689955918) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108202919607636519910162470) (lf 7231862345302922264590) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (node (lf 6936768500368374268044) (lf 8412580075608140677150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 1130500273425743892) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 8560280123490093989908) (lf 16175177957) (lf 16175177957))) (node (node (lf 10404224882845061103626) (lf 1080950780913909790) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93091568007182266614972436) (lf 1144019866924613684) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027448521) (lf 1130506871703568422) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 6936723457217891975200) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 1080966172666970117) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 8486484160886587736122) (lf 139101174472891) (lf 139101174472891)) (node (lf 2072797) (lf 8117243009348296425484) (lf 2072797) (lf 2072797)) (node (lf 3260675) (lf 891816086218522684) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597579) (lf 3260687) (lf 8560226106682844512324) (lf 1597579)) (node (lf 1297071879269629976) (lf 138551350525957) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953575607) (lf 9371864829330008408128) (lf 12953575607) (lf 12953575607)) (node (lf 122610245099679) (lf 8191345237617185357836) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879653543) (lf 1080989262411497477) (lf 11879653543) (lf 11879653543)) (node (lf 918844288368394372) (lf 1135033564565127258) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404873) (lf 675621313871790100) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182836929063844724740) (lf 3359091) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1071953479747289230) (lf 1135039058096816158) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827939109294114897932) (lf 124804636803094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194319) (lf 6936714444521079078934) (lf 16175194319) (lf 16175194319))) (node (node (lf 14832328853) (lf 1080958476085460997) (lf 14832328853) (lf 14832328853)) (node (lf 135802505322663) (lf 8855274924974350483510) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241853461) (lf 1022431477239513148) (lf 6241853461) (lf 6241853461)) (node (lf 17114783975) (lf 882793493800976416) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 1080976069681348684) (lf 2617548835) (lf 2617548835)) (node (lf 4362592317) (lf 9371972915721065496640) (lf 4362592317) (lf 4362592317)) (node (lf 843875) (lf 7305586271203111387150) (lf 843875) (lf 843875))) (node (node (lf 9961593089371192508422) (lf 3490127) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1400995) (lf 138554572316784) (lf 1400995) (lf 1400995)) (node (lf 7896134315035445444742) (lf 1022407284762116108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 7305649324896429572116) (lf 909355) (lf 909355))) (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174817457) (lf 9371810775139363586092) (lf 16174817457) (lf 16174817457)) (node (lf 44535523106831) (lf 1022413883174158368) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856721) (lf 8560136009401529499670) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990895282853200020) (lf 125353251864628) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12416639129) (lf 1135032462637563958) (lf 12416639129) (lf 12416639129)) (node (lf 189121973256216) (lf 1022439174357893188) (lf 189121973256216) (lf 189121973256216)) (node (lf 1007675) (lf 8117450188125295378468) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3375405) (lf 598057) (lf 598057)) (node (lf 125905692565667) (lf 1144027563976278094) (lf 125905692565667) (lf 125905692565667)) (node (lf 96716463925156082222497824) (lf 1135032464113958988) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307766132901) (lf 6125039686479826386958) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957261) (lf 3391835) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238057828838834188) (lf 1144001175226843166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 1022413881966198798) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 7231979442191768993812) (lf 1859755) (lf 1859755))) (node (node (lf 5973155865) (lf 864777998933950494) (lf 5973155865) (lf 5973155865)) (node (lf 12550824083) (lf 9371981911925203976236) (lf 12550824083) (lf 12550824083)) (node (lf 8191291231262545068174) (lf 1022408385884373028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111830139851395718072385586) (lf 8191075029336124031002) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915351) (lf 1080963975187660854) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150620029098) (lf 8855355991966666555450) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 6936615359831718608908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140203773386943) (lf 990888681219489840) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1646761) (lf 3424567) (lf 1646761) (lf 1646761)) (node (lf 15503515811) (lf 1026940568519524357) (lf 15503515811) (lf 15503515811)) (node (lf 4765294659) (lf 1135039061318041678) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7674638246268285353998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 1135019266887221278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 1022424877485293588) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 6936669408524805292054) (lf 16980484325) (lf 16980484325))) (node (node (lf 12550660251) (lf 138549069406238) (lf 12550660251) (lf 12550660251)) (node (lf 31339772698647) (lf 1144026463994478644) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 124805710544934) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 6936768493214165762080) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 1144016568860000314) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980123837) (lf 8486529196882861523002) (lf 16980123837) (lf 16980123837)) (node (lf 52232909873183) (lf 7231844329804901122060) (lf 52232909873183) (lf 52232909873183)) (node (lf 3547567) (lf 990895278289256508) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p28148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c85f86729b671f1c2018bf1185a2e145a68d6787d6359a6d6c5fb0c71369e359876b0eea0d04040907d008a16e453b4d9d8f861f1c608864d067e0cdc6248b6507da100c1348b9b1acf096c6b34d778bca31aa6b5c9331021350e60e84990bca36f2664c0f501012ade6cc87730ed61b5c3b18cc91a8635ac35387490e8e19943d88667055603e401c8081210e005c6d386d70ee61dac34080490f8e2adc4fe8a251b3a35da6d3c2ab068a098a6cec3eb139935de6d38d770ce236726b5cd990dae44f46b582ab0d661d226ccc76b0ec61ac43d74d8f80860c7a6b5cd430dae35ac3a58aa5154e44e26c1c0f7010135ae6a18aa5154e44ea6a1cd290d4e1dac3b187b30f8e300c3e18cad0dae33246a1874b07860efc5c88c3d07d6102c6cc91310871350e3b587c70ec6300c89e816b07862e443d78c3d0e8a0fac89a845d1a8534962c3874a99933494664484590de089447588449a8f167c6c74d39866e100a697c8071256230a694c76b0ec61eba427c92b109d34963b9876b0dae1f1c3b186a70e921ec4333846b05d2100a664c76b0ec61ecc69281a10f8632b43e38c03225e2a9469483fd08c211ac1e0826916b233246c182d31ad534a669281a50342065c89b87c3195a1f1c601912f154e2a9461e8d291a8e33246d9845d1b0644a48998c5f0a2636b2694c7c30dc61b5c3e38439077a0efc1c98403066e1d2c3a4831f0d6203b40404d258f8e300c3e28c9b226e2c640b887c3195a180489786d71a5e34e489e8461187a100c19b8d2921261174692513d8ed61d8c3d951378ed61d8c89b87b2a2770d040405137954e2a9436b91310e961d2415786b1226e44e62c38080a26f1b5c89887490d3a329c3a585690f8632b43e38c03225e059489b857918f544de3e18cad0f1e1c543e28c9b0f721dd43b585fd09e61f6c49f891d117a151425485b9191544d63e28c9b0f8632b42bc858118f6317c2fe8d930c5217946c751318ed61d8c898822d0c72184c64551338ed61d8c898c7450f5d44be20284150816105c5df8c3d16320eec115912d867e11ea895c5fd18dd44a637085810a6a06b431d5127866e44963908320a2470f4488d85cea2430eac1d1810d02ca050a821c17f07f2410a88fc35f06ba431286ac7c30e56435288ec7bd06aa05c482585c92237225c45088e6a1fb43f43f1511991da22fa88bc8a1112d240648e8900a1631efc20a90b0a22b1efc20390b0a2270fd40c590cc916f24e445b511185060c7a887c0eb019d443636e87770bbd41561fd87c720a9442e37c87cca21315d42b0510789ee14ba882c4e70101431e3e3903707ca40e41ae835f218d20de4988836a207210c404c80900c140de3e386e5058a0b1c81b48879256221a445c8eb1115440611b8634a1ff1f1c21887e69003200442f50fd8ee20f7a87dc7210e9543e648786c8a1ef1c743f050dd8dfa140486e50f5867e43ce390831ca1e317a43e787670bb143be2cf9014a19b1f1c16090cca1db0b0437350eb819a158a873c70921cd43a615e83f921cf02cc17e50e592722372871c4bd206943861fd87c7113d437e08681488b771f1c3f045b58b761dbc2da50dd8e3e1b9a86dc50309fe009a33cc63f0cf143663238725097a1e9434250d78f421f8286ac4310fc5434e21a87e2a1a3200448486c8a19f184c31c50cd883a0f8a472c8e52076419a3fec7fd11c9432e05982fea19324d446f50c78a0e141401350c589fa13e401350c38ad6146a3fdc7fb11bd43063448674a17f23fc49e50bd8c92192c01348b1923a22c244fc5f3113d42ee2c685e50b8d42e638086e6a16f0b0419050b58c8a1c0c84450b38f5204fc1d248ff925e23fa485c90b0d9142c61aa83cca15f171c28d90ad91ba24e445650ab8e4e0a12854c1050245429e1da80611112202648a8808a14b120c26050a3806e0a741228266a1430e541e2509f82aa040408f821f10464276499883ea137163c2ed509981b6086a084c10b02121df281ac7a72069425e27085510b1142563b8877b0b65424e316874aa12300d40b48080a11f0914131508d848a0992845c29f053a0be2844c7c7057a1b9a83fc2b920fd421e02382a1010142163958438a1071754373508185721c2427d86e6a0ff1c9c18f507d8092138c040507b88d60bbc1a5484d9266213283cc29d008e091414248a79262229a839c7c30f2e41ca83bc6350c6208cc11a90758afe0202839c72b084e1f8a838c2bd05fe068c1f2506f8f821bfc3c587cca0db1f042fb83ff0f0e1f3a835c3c107860202834c3bb083e11da833c7bb0f2210643ed506589d20202831c923125e2242824c7c50c124122830c8b30d921ff4488505f8e5a159a820c58f0f8a41042f085050981417649c888c8ff71fec49d50458c7a1e0c3799044a0b704fc2db505991ba163424c8801118e169282bc7c10e0e100482ac7870f99414e3228664a0a320bc495881ca09f1f1427d85dea09b1f1482050478816411a44fc7050fa11ffe3ff889ea09705c41ea461b8f8a163c30d90498a021762447c935111d411e1a883cca08b096c32d5043857a0f8a820c5010b1e1782485c935121540fe24184df0f12128a81ec7bd02e20f4249bc939126d40ee3fe8940a073177c3bd83e4a06f177c2ca8597004d40d6323872705061a12819c7a30fd140c603a807b0695) (q (ReplayFast.packedGroup 6 0x39da2ebc0390cca2a946b38721017e1a7455983cb1c0a272451089a50de61a1c31e87831c4e0fc432a89e311de23d43ce90d30bae24e448e8acb064e223447d88750f761e3c38a867504d63b0418e82b10582411c4fd4ec1885227ec22c835106e53afe1b0877c9cef08ac4be4063817e1a74559868700721994552863d0e42359c4d286f300c60cfc8398acb0f1e1c544e4878304b6195447788f51272247444688fb10ea19d41358e5d08f211ec18e83e9075a0eec160837319de27ea72ec41f083a278c4fd82b507de42c2031c0390cca2a946b389a5017e1a1c5108e0500c6278c4e48e278de618f43c183f1069e0ebc32a88dd86e61b1647a891d10e9018e7028d670e4202fc34e8ab300721994552806d0016018c00883cb0bae0c9c3a586c506ae0b0421483e70dce0c842a680cf0b02063428446c59442269401b89fb07da100c22e8f708baf1e7451089a50de61a1c31e8e2713921e0c1f8865511de23cc49c892f11ba218416d82b10d8a1b1c15a86e713f60d5c86a842907ce1df4565816f0bae05fc2c58a9112fa18042e74e278f3a1bcc343863d0ed21dfc3d68655139223bc47983f1127224bc47d886105b61afc15a89fb21aa10a456583a30f1e09ac33a4e059ace269401c8665154a37ee12d89c89bd31dc43d94ddb856a0fb488a4d67806600dc19b82b905f52066479892f10c120461a783af0711201e831875e8f73183c31c40bf817e1b5e3b2876d0f5d125e12d8d64856f0c3c6d441f99ace018205fc0390cca2a9401b83cb0f721da44e48ebf13c602fc6fd872112121d243a38a21066e26941f88581148612647d9819708060b0421483e6817f07e424b80bf0f7227243bf80390cca2a9431e872112121d243a38a21064e0cdc4d286f307e20adc16d8861125e23cc40c865a892f44bc55989c9007219945528035006e1a3412c8ec11f8216847e240bf817e00e43328aa503f2125c24c8a430e4215d62c08746892f00cc01b80391ee6036c70241f9939200e43328807154902fe6f480390cca2a943dc912f092e2acc75f89e313921da43b08951005200dc1e580bf1bf61c8448487490e8e288419b86d7023a01844028933102207e42ba84991ee6112c7134575806600a40058063006e290c0538575221e376a713c037007239dc1878fb883f300d4019803708660eac72e81f9060e06ec1f384028daf00d40318011006e01cc71386d70aa613026fdc9c9100f096c4d283371bf502fe6f480390cca2a948978497156627244a88063002201cc39087490e8e0cdc4d2825b100e02fc29d84c1103200dc01c8fab1f8219c47dd51318e3a1f8a80dc3bb08420e8a73ac3bb084211ea6fdc033006e1d2436d82fa892f2acc0318011007201cc345849720461364267901f203615e42604de9a25e2acc3dc89c90ec200e43328aa5006600dc1e5872112121d243a38a2106120c2c19b87e3134a2b2c12d91311cba37a406a80d31bf537a64e480390cca2a944a888071bd1397672e844b1ce937a601c8665154a254401b80bb08223ee440cc5810932290a403c035006600a401b8039103a20644958931100e203c030811d1bd23af424c80a6a26300dc01c868b092e3f02897cebf13c61ee43b082831d693afe3dc807100de0dec3b08909078a1ed275ac71b0d0134a682e889a956f1c7c2bc8746921f1e6c3d749098e420cfc3a447b98f5e1b863cd8a728daf00d401b8ec11d7e19c475a46658c8a1e24353866487971b8c3e18ab71a521a1c34e86d7006e00cc5658ab30f1e1c5448787c713f61f145488033007218f43dc86e10a66290c37884f10f02163424c85e50ca623bc49c88dd1212247c2e686c907961d7a487c74505f6160434e863d0f8a1f0c3dc87c714861bc45488acb13f62acc4d284f1056a1c54364890f123a238c2bc8a5b0bfa42ea895c91d11e942fe30b8638973b10645ce509d8e2a19ca6d9c92b100e0182697c5711a5e01826d3c165010136660ae84d50446369c2df4d9399921eca415c931105533260b58cc8924324d4490875e9b1f08746c9882e9b17038411248239266208a6b3cd6b1009356e42082249aab010c023831e8ed703fc09446d78ed61d8c36b87b29aa3427440847759792101c62446d78dae359c6cc86e30eea0f0c6aa8d5120d5355636b8d2499ef1e3c3c98bc899df0d441aa8b6690ff24bc43f47759a521b5c6b3874b0d3a1acc55b8d9919de33dc6aa806702d605941df85791ab60a14012864d04d21dd43b584c10b7236ca67bc6d71ace3492677cd290dae359c3a5869d0d662adc3268d990dc633bc6aa80f319ee0bea6aac6e30dae02046a8d0871b1d350e3c18923925e248c3af4cf784ce005c89c4cef8c9a1f14371806702d605a40b283bf1ab60a14122802505f20bec05981b9094233bc6a18c3499df33dc6a88d550b3e33ba46ac92b11a9351e498881899ef117467b8d471b15369e46a8d93925621026adc7c30eea1dac37186d70f8e0c7c18e8439041603342db8da7185a364c6ad4da78f8a1f0c64a8d9da256320a6c9c45d1b25359e694869d0d661a1c55b8d990ed61d8c3d98d9d1b4e0f0c0b283bf066e1f1c894864d04d242fc6b35129a2522f5c20a8ba6a253102c2078ba09acf1f1c2018b5d188230246b38b94a17f18f43dc87750ed636cc6dec78f0e2a16e42db85fb0952) (ReplayFast.packedGroup 6 0x40ea493c7a920b524963b78faa8ed700f43b5491f8c7e427248ec2ab1991246e3cd85b8922b059485049138e12432a47dc7bd217523c6078907a8cef18fc33b43d18f7e0f42329c63d0ca5047e016811e8ce718fc339425d805e0972054c02b0151029601580a4814f00ac05340ab805602aa095c03d025504a601e8128825f00f4097412d807a04b2093c03d024d02ee01d80ba817b00ec05e40c38076030a060c03b018109c601f827084e700fc139426f807e09ba13ac03f04e912b602084ac895f010425744ab808212aa258c041096119d631f867491db24d447848a39272228a405c9391015231649c88fa90f724e443d47f7922a1fda42dc91510b5214648a8850902b245440a486d922a21b240fc915103d22a648a88c49143245445447f592561fd242cc92b10b120be495882e910722844414879914221e2433c8a110cd2036476880c919b23b446648b391da22ca483c91d21f1120648e848091e7247448d4243925e090a439c92f10e5232649788c891d724bc47948999132241a46dc89911b522ae44c88aa8f2b23ac3ca490591d62412437c8eb10dd2176475885c90a723ac429491191d6251a3f9c9330fe51fc649887f091d324c44744855926221523cac92d0f291d7e494875e921b249c3af48a5924a1d7a451c91f0ebd1b2648986c8909324443644847921a1b22240c8a309012036452848084872124121480b908e090a030c80d00c1201640580609007201403047f990060182004c7f900111fde3fb80088feb1fd400447f38fe600228b3c4990de21e0428e80a105fe094c32d4897912e22848b2c9430fb54306387863f2181458e300841702e20f3c3ae87bb07a21b1c3ac86bf0fb6237e49d893511be173a1e6c7bf07990f563df83d4879f1efc1e743d38f7e0f4a3edc7bb0fb5172e3de85ca8b9f1ef42e745c78f7a171a2e4c7bd0b9117363de85cc8cab18f432a46598c7a196232bc63d0cad196e31e865aa29f01248a751518092454204cc043013115f637e857c9d831f0c76051318f8644c2887c043221d3ad63238eb4a1d31c2487443cb8f820f2a821c7c72085449e15c9126a2171f0488550f78f8643da87fc72b21fd435e3e190d6a157011c85550a9806a42a2852c0492149437e02290de913f1f0444f509b8f8a426a846c29d21190a1602382848987012426144c78092131a260c049098112fe02484be898b012426247e58f861f923f1c7c30fc51f9e3e187e68fc31f0c3f047e98f861fa2819c7c32065099601b82648bbb1f142ee45db8f8a176a1f3c7c707cd17863e285e08bb31f142ec45df8f8a177a3e7c7c10f9d09463258250891f192424746858c8e1a120a1c045028505160228144829301140a44147808a051a067c043019d02d601980b4824700d40914141808a0502333c6450ccd19a632286688d07191c34146818c8e1a0233fc6470cfd098e01b826284d300dc1344267806e099a250c0390941127e01c849e894b00e425244a38072128a253c039094d0f7e3e383de87c31f1c1f043e38f8e0f8a1f2c7c707c919ae322866a8fa71f043e947d18f821f423e6c7c10f991f2e3e087ca8a9b010c2a64ee3806e3b8a332c6f70cc9359e37e8d66a21b1f14886503f807240fa8afc7c322bd1fc63f88008a2c31f0c3cb915f8c2a1f828aec4cd1a5d456e261864909161df28acc77d022e027a163c6df058e0b143be8fcf8b22164c013409f8dbe1b7404f90bc9eff3f3c7c484591efd3f3e22d845d1f9d455e011801b0a1145562468509003616628a9c1c5037e024405a503b8e2a19d245fc7bb0e32151c3ed903b117d1536076854d013145462a4914f891213028a6c54b0c4d026604c80cea2970c1418183a2a2930b042148320917b191c14188bca28f1e2435387aea28b1bcc12d82daa2871ef43dd8ca4a1a7434c02485b4a283192c36f826705f544fe31e863f194d44ee22d8f848afb0d1c2be4f9388b211747c951378f1e323a89ac1f7041618e282dc61320b5411e1df9046a2671e243d7512f826e16d288ac13522293dd67d086511ee9434e3cd85b521a616da88ac79b0b6a16dc27090d3891613023dbc4890a0a16e431347b58f6a1d843db50a782ca1eca831c7690f5d411e1de80809dc701a400b82669dc338ac771853f1dc13e667cc8e670a7e3e6a7acc045008e0eaa734ce691e2a076c7ac4f5d9eba3c6c0ed8e6e8afb1c7c2be874aa0371e741df813307493f1619f83bb083e08dc23d4fc18f3a406a7ddc23108f522360ab90a6900320044464fab8ece1eca7b9c64711793b063cb91309cef1e5c86a4e5d8ed21eca713c87510c724744314e058e3e15e42b24dfb9e1e398c0ed8f52917b1a743cc8eb485cb0b9437345d78e3e15e43a540bf923a22f2031c0390cca2a9431e80bf0d0e1a7455980630dbe1b542eb89c90f06359c19f9073134a2b2c379825b0f1e1c5432a88ef1272223447d8e5d0cea09ac18e45d780c602fc34380390cca2a941e58a211ace26942eb89e3139223d612d8e268baf2694510876d0daa1b7c3bc803721a62b2c4e4825b07e2359420184291ad20f9c208817f12f9018e05f869d15661a1c01c8665154a018c3908d67134a175c19f9073159637ec4e487150f1e1eec379863d0f0619544778939111a23ec72e867504d60c7415882c113f60d441f783cd082e))) (q (q (ReplayFast.packedGroup 6 0x399a90dc6d307c948661a79182926310c44985217852a20228f9c6f123e548561a883eb079d106e2fb841aa42310a416083e6a3cb13c428e4bc18f2e46a220dc41b1782479460688e7222e4844659916307d62e5a5e0c1c7242232cc5e089dd24270d5c21491e8a3fb0a0c1d54bc18bc62f043fe894123ba47f463f52118c223242907c10d028548361d7834f071547a616091e8a4170af41fc83de883717dc20d520986ae1df220dcc450bee106a615c7250f4a12f433f465584b61e0c32a441b9856106c8f252078d8e0f528f2c58d0bc617242e3817109e247925e0cc910c1e447463f441b838e17045e0841b06ae178c1fa83e102de46e28fec60f1921477e3ac87da9857239c88b81c70b822f04615862b23be30346599069a2c60fa483451df838e17045e0919986ae106c8cc4c2ba3fa477c3088c2aa3bf0dec0e385c10bee477a902c3bb2099480e15c82fca4030ae419051ff85721b9a8fec1c713ba47ee3d184350e561f8a8fcc0db015547de0b883d2a3eb096c1b951eb885a0d5c3d191eb0fc516ee39585baa3e7126432d51f1895216e2498c2c121aa24c43b881a507cd46e62c685c8a2ef0d5420991b8978332843de8b1f23be178c4ee917719662f045cb51efa1b61b9a8f6c33308f90b1e16383e4a3b315cc27b872523b11b0636085c6a3d71b6c8f4c3e7034a0f7a8f3c08f004d47962fa8bdea3bf477c64851e38e2a460c49e9066a3bf477c65051e1866611e28efc60f20e6178c4ee8b1f196631fc8ee893b219244728eec71920cd475e0b08140a373239c3fe9117128224ac35f906691cb05c44a385c90d7e23925e0c58d0f220d3c3c291af0b8e1af43608bc120cd46be3c888e10ffa248c4a086b920cd460e31f8793124545ee059870922070ae419982fc8437440c10d51618dca0bf2880c8790ebd24c639582c1126142861fc91ae978f058c0a04bbd856a0d441e94bb787da0ad41e84bb387ae10e25d7c2c107c92eae0b5808093bb45ec4ee4ba58bd64402571c4fb22c127764ee91830e462f1c5718ba50c02180c5db8baf23ae2eca5d2cbc522d62eac4ee91830e462f1c5718799237242845db85e90f9e1f2c37f8bbd094e126483683fb174a10e4208900ca1431e648b58bab11f6238c89590a10f5d476e2f58634a39f1e648e751d9897a15723cfc7670ec21e7a8ebc7a523ad428634d90a10de22ef28ebc58f0f3f12f42d947238f3e1c8c3f051d5883a465a8e9c709016614d28e8c785124546d61fa90cca30746d48c150a18d0e1a6c8508bbca39f1a6c8e650c78316431a8e6c7270cfd460e8c186071765472e0c583f5218d472634d87aea38f22c44655183a3062eca8e2c2350c7546e635187aea30745ec5d78bb713ba1e943d7869b0d0e2f145de85fb15c6460c471912b237244828e1c169078946e63c091b8a38308dc31c4b9f8bee18c24eecbb313ba2e7c03f807d0f36432c27084e30c721ed411b83c4a37f12cc86551bd8dfe1e2c3e551bb89c61eba8dcc6e90e0a194c24c8baa973f2e7c8dac60f17651276380849d20a52e7e5cf8bb2a2fb1eec20b83510fb62f06490893a973f27748be8bc1178e1c543c78baf0f7617ec31f8ae30c0e1e6c5db858d178a1e1c8c187af11c21ff43568941177a1f6c3c08405082e10444918b9f174a0d341fb9196a2fb18445d95071893243f2826c7870f6527764ee8bb320e245f4571879b236a1ca45e38601176e163c82685b7232b04344efc165028127765d9907122fa2f044ef89dd15c61e6c8da8729178e1c548ca8ba520d646cc8dbc57b0c7146d63cd90d302ca05048658023098146ce11d906aa3630abc35a51af857a0f92838d17d15c641c45d951ad87f61f3a8d5c2ab078946a63c387aea34f201442e826ea34b0c8419182bf050941c62fd860f0c22181c5d78bc720e22eda8cbc2c107bd41c65e087170f3646548388ba4a32b2f043c78411178a1f6c3c3893b0f5e432415791950d6941c61e08bc50f0e41c43d786ff0d69225e20b889722c541c63e690712236465a8d1c80510de0cba84ec6f1213943f62f290fd11f546862b985f30c6d467e49d919da19223ea8cbc3e907ee465a8cdc5f50c75466616083f507bd465e8b18b9ea32b1e2c37f9070a32717dc3e751918e0a1f2a8c1c4f30b1a23ec2e78bab02e2460c44f518f812e443a8c6c097019d462e36887caa3131cac8c3c7970fc146161ff889ea2fb45f45d9518387f62e7a8c0c33d067202028bfc6870f6945f63cd87b322f71e1c5e251798e56435a8bbc4270e561f9a8bac3ff0f9d45ce32991718b4a45be46688f6a0ef140483b516d8e0a1f32394c72921ad45ae38285f90f9545a627885c6a2c3179c2ec515f8e52457a8aec7870f61450615686b4a2471bfc3c591218bee1f2a88ec58d222b13cc2e350fd8b4a232447050f980460502878c10d0281432e2da85b30b26050285dc6070b1e1762857c2ad0f121ad2850c781213b1264329508f8e521f8283dc72922c1157e36c855ea0ef17a42ec50718f9617cc2f48bab176e23ee27888fa8f6f13fc3db4dbd8f7636f282dc04122b9412e3df9122a0831ef4857503b8bea41da81cc7c720e13eae32291409993019c88a49478826447249ccf59224124d601b908e92671f1487849318f8643f2497c049208124b63e3903892571efc82549298c7e) (ReplayFast.packedGroup 6 0xbe2294c86d1085149e26484831e6e127c2938f3b0a563bfc2948e9b0b3e3ce2295c4c900ba3cdc241849f0a5637c4043850b014e203c6a38d17214a19b4409885926963c7c02f8f3909ba3cfc33e8f23047e09c268bc53b0a9e154c79e934f1c7119ee15690648aa3027404d86e68a5313242418f371a2a345c79c84dd1e7e14a42a88107009200e429086e701360afc01345518cf615442604f37a69a3cda9a5c4830cc24d2a9a7c1e301794d3626c8f38a6973ce426e8f3e9b07058c6c153498e5610dc3f15347a14242249a2c187030642f29a1c4ef0a2d4d063c3916a98e31e6c49285b2961b192432387770eda16cc3a9c4e109810c8e5868c710bfe321218dc3230db60c6a364c7550ea61b2299fc63f0e1e434299ec69b24654cee3c387cea6731d9c3e9529b8dfe4a6a996c79d26594cde1ab9196a4af1bac92b533581d24632999c11103fa177a998c58f0c3a1762997c76907494cb61dd83a4a1df43bc774532b8ede1d9c3d7532982ca0e540a04113822a044a993c085264d20d6094883511b616fa993c0d3014d4c9611f826e9aa3354405352b9840e4ae2991c80911ae16fa990c8091086087298fc087261d0c0615c82f885ef0bdc3698300a63b08cc0b6531b8f561df298cc565095d4c5e14290ab0cfd4c5627384a2a627138c26153118906137c24f530f81be1444053530d810e029a6c7c14f0392363c094488b855e0202419c88b10654c2e15083c4a6131a9c37b8748872f043c0a1438d872e0e343be5307855241f24c1c98313020202982c00d002a0202005c00b00260202981c03d0392086a95bc7250d0124d604980950dcd19862738660853b0a7449a520f8dfa4ada394c72d0ab9188631087289aef121c25243139aee3292183c30706261b9a0fec1fd241d148e0798523012a02d2170c10106da047a16cc2d90d6e0b82980c0250042128c03e8122a5ff009413352fd829e040c0e48d8f024d04462d58111028515662ac809891430abc15386668957156c8c640039142202400184aaa5f7038410d506581f2419297cc08d01754bde3c58266a5eb1c1c3b292e388021f326cac8ed11f9358e04b90bc99f31b7c971436986d2358c6ca836f19f14bce06a8ce2a5c70bfc97182fca5e333b40ac8d4ea5df053407f8126a5db045c85e522186de4882975c15d02aa340a974c03700660bfa973c0db25cb021c05252e38c8a192c9204369a5c633ec1b48cf0a5c70dac1b68d64a5c300c40178d6ca5bf036c0718ccea5bb00b40188cfea5b71d148d852d181b6021c96852d9920e4b5e44983d29a0f168468352d599fa16846d452d381b6021c0e492d1814a35466a8821ca59f1cdc6b052cd899a200a965c6450c964aa2964d05d10e14b1e3288d48a58b053c0944d1b808200f468d52c38eda1ddc32386490b7216dc2a784c0a5831b1c2e652bf8c8a192c1548266a2e71bc424c9172a57b352495dc5a11a9d4ae62aa9242a56f0d1c3a54905920a201295ac0f30e954ace1a182af0e914a8601a92a0a5631914323806b00d21ad2957d0a306394ab63b68765255713a43d751bb8eda1d948dd52a9854e099a953c7830ca20dca952c3370e914a8e15783c4a543041c04890bc80f71914323807d00f61ad294fc8e7222e0f3a94ec40125371e2c3e952998312061401352978d961b4c19052958906128a949c2a1050942a60b090a8a5230d7416283dea51f19ac1549052a51b1c2417f528b8e861cf437352898e9a11c43da5287a0d6020435987b4a50b12643295283854e09a2940c02104cd49fe38d869d0e8d1d3e3ce83a48e9b1d3c365874c8aeb1bec2ba527d8f0e442a93dc163028549e60b28146a4ef163c2d95275897a1e942d94d5b9b66356a904c79d0f8e4822939c60721352b8e3038ae2a4e30cac16d526f86ae0f7a936c6990e361d1a935c71d21ad49a648388a4a4cf08bc8db5101a47a0d3c8805265a256238a329c6530a2e498e45988f6a4c3182c3f0525f89ce129a7decfbf0b3e3ef292ec87f024a0e2a92dc1712429496615a83cca20f15cc88352578d12194a6e2c6491b89495635980630101371626486451b8a128c2658dbea4a70db412e410f8222043c3be524789ee1cb492345398e4e0c72298c5390da214c2928c35d058a0f9232ec85504dd14a632e85290941493e39f873b0dcd493622a82248acb22ac41a455f8abe1592925c4e309891f9e39584370fcd492636586d90a69491e38491fea48b1e8c3f252338f4e1c9c14186808a5b1b4437282f88753148c29686e687430ea43b883a08257056407f812a90a7039c91946618cc2128a089c1130ef90e6e1cd83910ef9213e4278813014920e62a785af097d05e62e18178904f214c4134179820605e4094882f1071490e04780e7019d49061528266a47f0a9c132523d869e0ebc1b9523b8f3a0e8a91cc81d105e04a2882c039220948de5ba8b3d07de2f5a592cb6907da2c9291ac3f107d62cba919c08f016948c62fa91d2a45f033421c522d8b1e16da762cec51d720b4c6f5522b8b321df2914c39707263ad27c1c0d701aa3e0a913c0e301b239826e9cdc31afe19c46e95225872a051a34bc805120a1a5a911c117004d488611f825c85d70bac1324d099a120dbc6b9441b8bd6106a908c3572421487e142831ea43b058c0a3441b883617dc6504e6783b6)) (q (ReplayFast.packedGroup 6 0xd649df541da4860c7a485c1811215426e37285050a0e4ba4013490b8c3e426a3adc88f0eb6242aa0dc5d9034a1782998c5f10f9e1d9c3b4941a8c3b4cc436c861ca837062c2f883e50dca177a9bcd05d24b13ca60b093789cfb3e0479481d11cf94f3620493cca81717f488e46c1a1921b0288ac7bf111e502a75ac7a71d691fee3fd9114a8330ae420150ed8e4243b2054c08501a602a29b3c72126cd505e27185b4a82b16dc2da85910981504e3e1872b21d942063e1872b210150463b287cca81f062c81b461d8c3a435a1ecc3d90dcd503644787bf07d60d44204940b8eb6248292dc40924b5502620483cca80f3a3c7a181d11f39439e15c90e6a80b1394253540382e2412a9a1c3fb266d47fe38392f523fd41868309342886f1e8439584368c4b0ad41f68409207910de3128436a73b16349ce5401807200dc3354437886e1fa29ffc1df071541c62c69070a4030ae4900938724864ff612282faa7f713ec918536987f24da29fcc63f0e2e13cc483413d827a164c08b53b3a76614da9fbc4dd26454fd6392867ea7e71a6c615475b8d861d6c1e6522d8f3648b29f8c7890b294fbe3b385dea7db12649a1465f8cbe1c2a0c6c18d08554fae96a8daea7d3135499153e7885e0f8a9f2c7990cfd4f8e217928ea79312649e453e190b209ca9efc5ff22394f761fc904326d227729edd3290b6d4f661fc928ca7af412c0e788fa8a3f00c4015851e9aa3021c06d8d50a7ab040408f53d3805a00c42d348c18c0a23a446053d182e24e8a128c35904a14f3e28086090bb94f360b8904b2236485243bc8cd10ed4f2e2b59342a2df45bc32d53c98b4e479408c80a103754f1e24c87810c7a13c42f286ed225622c4483909d0e62145a7f2c4331fc903ee2d08fa4818b031407d5263a4c647929e2c63f0e2e241a9e1c60724ed4f0638b90d0a3cb17948f253bf86b6009a9dec16f07a50f462e686c707a14eee2518530a7730a0c1d1534fa69e412a9ced39d20954ede0838122a73b1efc47088e71246445c36183d4a09717949ce4fe382e2412a766c15926453b267f18ec91d994e7e27b939ea76b490c0e05383a70606429abc03700660bda819c191020e071221ac72b086a40ca81ec58d02e21794278935720794ec624393b0a76715fc25153b189ce127a9d7c02303214eb613f93aca73317949cc53ad8f4a3ad29d5c0f101694ea637a89069f2f399478881e91f2d4e9e0869328890b12142844fe39d9a167c2d18fe29f4f39bc78d81e91f4d3b2e7658f3d03b238e2765c1d503a23a2a764cec90b3a3b2a9d2c5f5016607129d1c58d0bfe13cc2e753a18bfe23ea9cfc5730ac53b962d18ee4a7331e0424c9399273b16349ce5167a25622c48b3539d89e217329cdc8a311dd4e66932865aa72f1a6c9cac7990d014e4e0e280f122a54cde2149336a723121424f538f83923e129c6c7890d36473c333866909be120c380849ea717012425d8026a3fb1a246584539850614e27f3c2ad06953f963d391fc9d9b3f9c76685a11fc94e2607c834a891b12342cc5387863a443c192538584fa0c6a16ec6ef05b94e0e00f8598a7031ef42c68920a6ff03ac1a5528f8c2e033410945958cd64a3c131418f86ae48442c7818f0b2a24e413e80269fb73f7c76385a11fb510ae1ab842b07cd43ae39690eaa6fb0b0421783e6a6f71bf43a55379820a050a8bcc61122f1094615f827d04a14dd62f59374a6ef04941075375a6e64a642ed85dd0b2e141c01353738b2a14142ec50758b0641d29b8c71f0c12158a9b7c6fd057a0be296cc7bf25b14dae1f586eb26d6200492c536d8f2e1f8a9b5c25b056a49c29b4c2bd24dd4d9e15c86fd0dcd4d9681a923326c7138c25f53618ae613dc918528d8bd6431a571c58f15c54906384928d24820bf29afc7d10f9e1b2c3b087e292671f443688932a273161489c53598462109423c525986a20fbc92c5303829e4c0a92ac6b124a90b1e3e382c68f6f12343db4dbd8c7e36f2001c041000546be3dd91aea3c71eec8f1515b8092456a820c4f12081363e0818d8e91cb180447248978c02225a87ec58d21f941c63c090709f571b347d5509f805a427a969c35526b1360e37c935285c301146c1415782ae0b82959c153025148861449220a4cf053c96952538dfa4aca8bbc29324a5202e30b9266883717ec20d46438c0245da121c64304851906321880a89031904240480d8c82203294ec701253933e63668cf889570804255535d82d2048a936c6f724d920e6270883885d70a941754f8381b23e0a913c0e5244d48960b29224a2f70ff48bd50778c1241da8eec60323b924a63c789288ed705343b5491f8f1e247a478c2ab11e14a5626f9294a2a313848a843cb8d9e0f2a852c4df2149423601b908ca6b71cb40668324a6b30ad420a83cca23f10b493750c5a18a447c0c183e4a6af22543fe85cca53b17e494e5355866e480a9a9c4010fa108a63cb90f6844f08a41138080a6a341741e6534fa2360f4a9a6c2a504c54d2e490887d07111316270854f09894be63969242a0cb00f40a98db29e7f01fc03c872106953cde3c486669e6b03b42aa8f3384024632791c72d0ac137c636d86e50acd149e2938f3309aa3ce26a3c72f0b11345e00c84a290db1174112480f83964be2293c5271e6a133c79c467d88b60892295c6cb0db6) (ReplayFast.packedGroup 6 0x53be3cd87b2a9db179c2b98530a12f1ea41ac877c8a93138484b85890a921b9aa75c37f04e5475e08291d6a1633fcc76c85a11ffd0b6e49d888f127a21cc49f886322561bcc15a835107de49643c1825b0caa42c416d837329a20de4205865b09ae0a6444654e98c1e15cc318544b885e512aa5cc42129711f9630887e4a9cf533c49f54e589c2130a8e8c78f0fb5140e2c691d08197140c0658566a9c717fc2e546c98d92462aa23c63d0f7e0ad4a234f2f8c7a1bc4277884885530aa413242c586ba0b141f345c58c7e460c2e289069d073a0c0e88f2ea9c3439449b85cb0b921af43ab87daa9bf05fc8da4679920219e2a6ec4170c061f6a922c42324893fc676b85a31fe1536e73681e71e31536627184c0a6ab1bf49aa54d78a5e06e429945ef89f617baa6ac6130ece1d8409a85b6a66b17ac85d41f183e24cd2a69c71f0ab9534616f80dd05b5533e895909ca6e314049b854cd834614ba7ebc2d31fad4a5627b871f0b021bec94a54cb8e420cdca4d45e18bc218ac2ef54c9867e1d32166c6c70599531e37285570649418624c9060a98b446c9e854c38b02466a94ac55d252a17d429754bf8f221f6aa50c58d093217942d345ef8bde14baa45c5eb0c35477e3dd871909de241c449893f23be0f329e4c4f10bca163437884990f7618f45f288fb20e2238c470912b1162241c464909d0a3a145c38a85a7052a136c06f81591209498e24c926323e5201e3dd8355100e42c29dcc7910ff54986344901ea49303e42c450498bd64122605c58d279130263b48761277116a601680310b51301e11b847697ff17d4059870924912fde3b387610c1652849304ae995d230225f6c79b228d2f7638e8bd38f2e4982595c6a70e992ba683685f717a62ba4a568c0695d317dc8de8bff15d21fac3758c0b24a64d043c38bf717ba1f2c3de88fb09e2179424c8be50e0e238c59588b1278e0b36166851c920b241434a4be591f649948f94ae9a9162ba4a5f8c0b0c0618045f68be528922fdaa5fd48b15d2494ca5f8bf6a98303d41a5488b89d2222aa5fc5ff17da18845f254bd8a025242a45d48b17d952ee1dd879d0f6552e609983b90749522e604948b296f1be4a5ac7872241093e127836092430d3c3c28920a91710dc6058c070fd641b45e9508f8f42423ca4554b38df21bec5f054b1810a02eaa57c14702821e6c08754ad8df252ae3c387caa9530fe49f354a786be0f9aa07d09d0932498a496c92d0be2503a9f3c2c102fe4f9aa52c18b279d51be37e946e83f307e4973549b8df6526aa47c4f1120d14ae1a1852aa1db1f1c87653718af24dc229cc41f0a7147ce3c091f28cf31e3c33c522d8c0e48b28ffc7c123fd42763c0909c8cab1bcc32a52058f3a4812954c249255124b62f883fb03160f943b4948f125947b61fe91ec86030ccc18048dd8de6195412d88dca4a7182c2f494a30f96494c3b086d924c1528e30586cb0da249843b785d8a1af184486b50f7a306211a30cc61921ed47861fe91e0a4030cdc90054a18bd61b642ec41818bee060430685dca6bf17dc1ff842726bd527e1fe945ea6a71c1c9a952498b0214d4298924909f24c542ba549d8e4215d2a4dc5810e95526630887a121091f9e30c87e6a92f0fbc5b250858fc242143f2548d80fa52328e3d1c70a3908862fb8220a92b1bfca00549390020f32a48c0cd20bd41862779060a91f1b443e9548d80ea1622935c61124d5522e31c87a10b6a1384a0a548987d60dca241c4830941481e44790c9240d4a9637e87212549521e38f8560a90b1bb45a153a98e324ea28f7c71f23dd481e90385cea9070d1437e85d6a9031b6429b547f8f7e0ad43778906a8ab1f04a2a547d8af2185c31b547b8a9a449a8cfd19f0fb51fee8c585fd0ff54b06921831f21464b0483c54798af218e2a3bc60f0c6124ce2f48932a51f08c49475475867e3eee2128fbaa8e70ae43908337063951c605b831ea1f7160487d546f866e175aa36c721063d51a62f59468a4db31049368c3ca3171c642fe87da8bbb176c2ee8767231551ae0728802a8d3182431b50efa1de405aa33c2b9063d519636886d90e91518e11b847ca1f71bec87d54618f4a12dc2d942e385c60bb43734ba58c0e2e92a2fc33326b119fe34f87a50e3612dc33f545d867e4d62485c5eb1215516e2548544a3b3183c8ec545982fa03241095457815e13f429a528f884a4a3a0a2c1610289515639691fea4a7494c3e5544d802a5132a29c6fd0e914b0638d92c0a8a31d9ca27c6d10bbd51360338122a86f0aac84854338c0246bc2e451cda0a64c448e652538ece1762295c2a70a56494a110c3ff286d087e10f80590441242637b8908a34b0c6c15191a4a5831bdca1943d5a5820f52a25c2c107f605fc1f153a989de4ea2a24c5f10c35511e3798848a88b20648a253f58f4e4fd2a21c0e11ab54b261a882b504b60f4c9648378a883105c92c50fb867e43ea998c3fb266142ce21090b2a87f1c1c3e8543d924650ee47085c6a8731eec31f871524d150de37c87d0a86b417447754338d321d22a18c0cd042950be38190a2a85b1b6c17e542b8dee414aa14c6fd05f506260c485070bc1509e37e82fca78318fc9e046798e2a19e229cc2b9066614e2a12c4a509d5508e0df81c501220642a10c0e9019d507e3d184232261360e2f88d82a77f)))) (q (q (q (ReplayFast.packedGroup 6 0xf12684cd4b1a7a19c46ae4cab89ae13746dc4c438c8e192c9494c0f85564e220ffd2c71ab907d622984551a7d04f636b813d055e07d403d81ff07890d26a848d8883ff191c09e864b055e0a1436a86df03fe0d24250c46106390d260ff92bf0c8a191c0fa91b109d21b7c36687650f9a0be41a443819956303c5cc43498c8a310c6b78d610e6e32ca154c6df0ef254320ffd2bf08ce11ac3b286cd0f9a1de436f83df0c8a2e6c6088333253107d6366876503fe4b6c15481f507860d24684934685531db43bb8045009216e453e41f58c8e04f432582af050a07d46bf91c30c8a192467993150b4235e20fac13d055e35946aa86450c9607fc19b82a903ea191c09e82af050a36046858687075a1db43b284a108962ea461f8a27167e0e0c1c0878129ea429c5bb8d0f19d20dbc46e4d818c8a19246d7931525a907d609e81f5055e35960b583c483eb0abc09e81f500de0f120fac6451aaa07fc96d863b061e192c19b82a90c8e04f415782851a161db4366876529ea429c6c0843903ea06e43e68d649b031db43bb87790ee61d946c0934522b1360636f8779034606e41f24d5583fe1ac415783412121128695e8cec83ff1b54366874b0b0e191c09e864b055e0a1436f87651aaa0c740ff83c308c24d1a0ffc2af027a0f1432286490d621b54a4d84a10eee0abc366874b0b0e1b7c6aa90910c8e04f43258285063a0c7c2eb94930e5e1db43bc876500de052c853816b12364afc68d94ff1b02364421c81ff0192488a6c8c6df0ef210bc8c683e49b031b7c36a831f10a64b7436a86df063a4484201842f07ae06f42f58629064635cc6ac8d811b22371406d845d0516468aa7fc6df0daa3554366950f05f1342e36a86df0d9a0d04685831ea5b7191432384e925b54d1e3e69254a59f0abc3b686450c8e1d948d88d932a154ad632a8da5a86a49626b9cccb1a4b33442d08cb699271b343b287cd03721f2a289c6450c96324a24bcccb0a2636da168cd3f05a2350209ed121256a53fc5138a2b092e53f409e86d50d9a0efca7a83411a49342636a86cd08d61d2a24bd2b529fa125c09e8d731892544c6848da49ae74ad4a7e8497027a191496792cb1ae6544c61f8b7704b64d1c59f55138daa1b342358748a68f53f496792cb256a04f436f86cd145606cc9a382faa59f4ad4a7e8497027a19149658d7318864b3c6244c4398862e6a967c6df0d9a0d1417c4d09a59634245cd52b5959e4b3ca7e813d0daa1b34a89951101e24ad2a89d4fd17364b2c967843b092e04f436a86cd2a2a3424a898da4aa2b2e6c56792cf092e4a840d986df0ef236941f283eb1821544e3a482ef034248442015135998a366c2888d9e83eb1db43bb87790ee61d9489a915903ea080c31c52cfaa2610eca7e92cb2a2a04f4a7e92cb0dbe1b349678b64a68f1b340319346aa2b0b242018d64aa271db43bc84291eb248445659344aa230efc92a4d0b81da1d2a66dcd0b19b60744691550f8eee1b7c3bc86cd0c96192417d81b3015a06849114d658c8a31245b28b9b18220fb46218d64aa1b4d141f2550b8daa1b343a554e389e6538a198c29701c20cc2a81d34507cd50468f48402a68f1b543668747255a03e482352c7a58e34ea967c33705f547f68fe8caca533310c5b283ef1ac948c6082808f21793b363669410988732b412d8b64827b53fc09e456f805e0a4c6ad44e78c96192494c413d827a53f462186470c8a1b5c15794d92362132427484e7259e01cc96592b10d0e0eb436e9121173615bc7668db924621264635456f8daa1b743bc86cd17361e0476693472462304463583eb06a2126484e88f910f236dc1ba81190add3b36a818b648adf2b3497086dd246231ac24c856f1ada33fc12c8ecca59f191465691218d9a1d948904c43827a53f462192f51891310e5bb92cb1886191461f8647167e096c6b991b1055e5364274834b259e35baa84ccf50b423612a83c6cd0eca06b40d787d2aa0b27fc4d489d107da0cac590550386960cac12d8d60aa0306bc29741f58eda1ddc3bc87730eca07d40f99158a9b31914323807900ee1ad2a49c6470c92536294cd2992219310e3228647187e1a2462142e98c8a192c1748c93854a099209ec13d1731303e12d8b62827b53f4561813d181e2b1c36a86dd0ef219143668647077a1b5c35a8079268e53f4965813d181e53fc623864519562d8c1a5825b1ac211242148d6888870ad41a884570886524c8a2413da9fa2e643228cab29fe311ca8183ad027a0c9ca808b2186a21e0c15a825b228a389c1b944978d0e1b5a0fccd49199634c406d815503f104f624b83ad29fe311ca81864519562b1c56186d50eee1b7c3bc864b0c924b2c5cc878306a204f45b182b504b635841b9887120ba49641e984050812111c0b7831d06422c8469d8399019206a4911413d958e2b0c36f87790d9a192c32482fb034202b40d98027027a324a24bd4ff092e311aa81c3ed2a01125e3228cab0dbe1b349658b9905f20fac24b8b62aa032d8c97a8cb2a9ff0eeca7e4d63821a358aa7ec76d0eca1ecaa7dc76d0eca1ec295ec6450c92357498a92bca9f31b4c36d8748982713c42798c12a9ef1e3c3fd442b82fe10aaa7ac6b10d660202884c71f0092010c27b9108a3231e1c8c854e5a1d65394a4854f38d3a4f92983c037260d53c63c8840f1021) (ReplayFast.packedGroup 6 0x3844364079818236140948d4901c2055403c845d108901e6060812900f202ec063412b810a029205dc0bb0c524b82063cd491b0a11740638ccb034618d2063c0e1018e4b2c6b68291065904a698380788183525c05d4079817601e46b58d310182332c09480dd018e4b92060cd3103f202ec09592cb1ada086c0608291052a361496d8dc0843702ec07980331b7232ac13284cf1b8205946da82af20f907e601f9255188635e2095d3472446040403c8823023e0dbc09540c181760304094d4971b0903066a481551a6200b40708db3103a03044078ce0818300b46a4815501c234c401980bb02321ddc3bc864b0c92010c0478027022e4ae46df81cf08ba086a05dc079109a00b40608d79007e0adc05d8d85051607e46a481551b6e1cdc0948db310d6117419741f98176030436a86df063a11a405d8d8500f221340608d79056e36dc6b586d50d9a07e46659507035a366c3a584530e6e31120fcc0a1018e4b940558d31092e06646dd40c78c8a192c16482d3247e35b205dc079109a03046bc82b71ad6031c67080bb199602140fc8d49014a0b2428984ab1ad907e60638ce10176332c0428079109a03046bc82b7007e04a46b5802d02aa37146b682891b66210410e81d71b52071c94c81cb1a324e9c69840bb818e338403c884d018235e415b803f025200b4322864b05d635b414481f9034234c404681ad1a9205540e58db3103a02ea0fcc64b0c8a0bac6b680c7055603046bc8079109a208c36a86df1b360dbc91082c903f202446988101023e05540a68d491a3211c448a832483f31b7436693ab0a5e068c0d78d311a9204047f340c780f2208c02192cb1ada031c6a4815503f200cc04790bd01fa15546cd881b86de047a2aac6dd0d9a0bbc0dc852f10a507e601680c11af201e442682b7259635b41448129007e031c6a481551b6621046b58ccb0aaa366c235881b059207e48fc8497034a36ea40dcd6d051203ac155830f069636a48d38ec1027a10642079098818f01e442680c11af235b40638ccb095712ac6cd855585ae4882255cccb00f221340608d79056e35ac0cb81b11a6236ec24b930c818f06b48ad80c71b350ade6db86450c96039406c80df01c636146708ccb1a9206b4175915b1b3635b4063c2c9244103060948db70182039406c8d8506163382060c0c118860e6468c814d072636a492a802d1b662024435883125ba51ac6c240c198860e4c6d483991a32191432580c71062207c15b8d85061633840f394b10182332c29d853f05d636d46b69493052a370215bc29102574b2c6b64079905a01e4063cc4307320dec68c812b1b7101e60638ccb006635e403c8d19029a2614016803f105a0adc40180ff02321ddc3bc8db902564acc1c18da92532361407080d71a923384021808f032a4bb215bc12904cb13243b687790ee6191c3b282b71b71031e6bc80791a3205344c2803f005a1db43bc87730c8e1d9413280c700fa05ac6dc8d4901b6200c09482b7899e4b0c6c8426590360344401812901da03dc6708d4903a252c2094d4fd1b6d031e6bc80791a3205344c280ff007e00b40638d85105a04a406e8869095636fc0ef81d51a6235240cb8d9b05aa114c19640c780f2346440d80c719c2034ca5881e7253236a2063c2b71af201e468c814d130a00fc42b882d005a0e0c13792ef047e07740f58d6d1a6236fc1328f3525aa200a03cc8391b5201e46c282ab02ca4af423383c480f320e46d48165257a35e401f802d0daa1b7c3238649064e0a2c18f8205028e050400d855529fe01e406380e901da13046a48db71b6a055496654ff82ca4af441c8da90dbe1b54193831f040a050400d80cf028e15546bc828b007e00b43b6860f1b72432c0ac8553100613646db45558eda034407280cf1b6e15542a990caa9fb13646dc546b81ca112439b832e907320e436a86df080a0c7241cc4050eda1b5441c87e3027920e62028d7910ae20fc36f87790c8e19243ec8dbf29fa11c42358d491b360f7c0aa898529fe4b6c41c946b1b8153fe6db80e3249953f61558165257a0f12a4bd2db0dad51ae6da867104ea105457452bd9af24af49a3c1591b714af695e89858c8a192c02d828905160a3c6b68d851b820ba4175898519954af61bd885725964c946b644ab89564d1c67081d11a9112ae9a38d4901c207244018d311e6a36dc25592bca68f18b46dc8db709b251aa94cd29903a2076c6a48d31260f0664970cdbb0b3e36e296ec2ab0c8e192c142830907320c2c1bd8da91a3233840f392eea4ab00fc01e8d79073234624c2cd9b055620fc05086cd0eca1f349268d4902d611c407a92cb19f235b41a582d706de261492a42658c96191415382650daa191c2648cab1b824b6c8d8920f1b6e4c1c95e52d581be36da8d3c03f1ada4b8411f91a6a58f0eb4a7e52bd899a36d294cc30f19c1488e0d68d9aa2b71b74366950110a53f9e0aa811e9b8b144c16480a49b23456c6da4d65851a0dfc137429f864a0a7c190417d82fa42f266fc0d501c2337a689c3bb188533666b281c90396336267acd13020a33d26c0c043008e0c92203c40d080e2bba14fc6470c960a7c1424d659a1a076c66e4d61806a192c3248097020e009a6aed4d91fcd3556323864b05460a126a5cc11292e2e6a09ec13d29f9128636a86df08d61282685c07d00fe)) (q (ReplayFast.packedGroup 6 0x283453287eb14ee29bc10fc6f90bd252aa102c96b0c0629420ffc049008e01142fd87a90b7a1dec2c783ab086607fc300860314a907fe4b385fd12dd07de0248047008601142fd872d20be14046f88325086616d40fb41f9809201142da41f792d61804532417981da05e20bec4df090505e627085530b11055e8bb882702ad040e0de81bf05ea02d2046c4230fc9016637892848097002403c804b00b234340d781a71a42168c67440838eda1b543f0813d00f212449f587d91a0e374202cc04b001201e424886dd0dbe1de436687650106069c0cd81b50366348c6a987d31a820f9408180591a9a14bc06c850f19ba2f841e4830f1a890166004804b0106069c325864502060bac0cd8d2303661b343b281b50fa6354c03c849105aa07fc0be8cdd19b2023402c8d2319b219143238b19194e08341848d0880b3002402c88890a9e05e46ac417d8c96191417580790922069c16a81ff03661b343b281b50fa6191c18589851a12329a081c04b010600240d381b3036a34fc06b8cdd02064b2c95f94fa8207350436687650fa601e424886df05f234ec42982d1220e490c9ac81f51679020e0258103035e01e40418d030b463732041c079010616746824103801203466a7808319d9023e019864b0c920cba041c5a100f1012e3b687770c8e192402585b90b6e183c8dd84c08097012c06e80d3001201e404780d1020605f40418d0d0c5e1674690417d80f2191c6a78ce51b1218bc16a830b1b9a374c28a8c50820701e424886dd0d9a14dc3178c431a7d020e06e80d3001201e432286470106337469f82d5061634246288499190d020e03c876d0daa18b431787e1027a16746ea87d91b62339c0fb8079010616840fc8d04810701e4041859d1a6d0346047804b01a6037c004807909221b5436e86cd0a66353468e8ce3045a040c3158dcb0aba0342081cdc700f216746e440d181a2020c8c68d32811f191c32493130dad020e03c864503be2c2424c8afc8097012c69280788097002465e81ab00f2334c2ce8cd08013017403c80db01aa216c04792df196a0b541858cd719822614666847f0ce2002465c804b1976040c0e484af0aca4b12025c079130a333423f81f91e6a32dc66a81d526321daa004c0db011e216c96f82d519ae035465a830b1982261466686710096010c6b18008809701e43228647006e012c54d4009811e036c42d80d5196a0c2c66092df05aa335c4c28ccd0ce21b7c3bc86471976002466283e515d20f241878cc68097194465f4009801200d415b808f01b6216c06a8cb50616330496f82d519ae2614666867100f2191432382e9197e1944025820508c62c5410c8c38809732ec3228647198e07340648b148013036c0478cbb10b6035465a830b19824b7c16a8cd7130a3334338804300f21db436a86df0ef21914323821f05d232fc328800915360c3c85e8cc707ce07345748b15040e04e43f4817d1775002604780db10b6035465a830b198232fc11f807925be0b5466b8cb702022614666867108fe012c02e80310106002445584ae843f085c0dd408f90b6038c068807909221914325803305d632ac41c85551ade010c047830b1b3e35f432e881b1a66087c15b830f1a0236ac1b7843d039a427a40dc64b0c8a0bac6b7807909221b7436692a11a02488416494cd0169087e0718cab1a3a216c03c8839092215546cf8d330392206c415883d061e087c6d5481b81c632ac42d8839008600cc04790bd01fa0c2c6be8059024e0e0c422465d81c632ac03c864b10b619141758d6f10720c2c6be823f008600cc04790bd01fa12442aa805910962144412881b1a3a1974422481b9b3e00cc15b881b1a01197602d83830cb932ae42d8c4385aa1b5a4c2c5531113191c324875285ab13a416a421f887a087a42dc0e10eee1de466f885b0086023c01990bd111204944c28d8d034606d408b498581c201e42ce8d889113010c019808f217a33d408c807910db12441a44845861e36aa132c84504ca346a434c2af22090ade02282b690b7038406d8cc290af05740a78d1e908b010401f8d7a9073038c979482d811e025c0e14823855e42420bec415027905ee0bd817c8b871b7c19044978eda191432387650b0246c43d942d58c8a191c3a2914084cb0e64621407980f21b5c32286492629031e828876a80f336e424b8d4902ba170c0638d3110460b5403c8d1904ca040c41a407980f242a467f482380f233fc24b8d491996036c41190a91a31208e0638d31092e363c6a440c79b72125c6a4815d00f233fc0fc819d033633846cd8ccb01aa031c04280a51ad620fc926480f8bca2c4216ac07919fe00d416a45c3892e203c31d4497901e36ec03c8cff0dba1ddc36f87790d9a069c0c981a9046e08b42f085371a623b341f285c3092e207e62d8be102e22bfa2e1cccb1b36031c4078dbb0eda1b543168dbf0fc2170c09e8c3516a61fac9aa8ca085ab0b540e58d1919c20114918480f80f233fc0d58d49101e05746dc480f80f233fc0d58d49036a332c0cf8d31036e366c06392e71ad620fc06d924c8a271db43bb84ab808a01242dc432f8086479a16ac07919fe07240e88d3103f2338215bc1052179086e0a8837f1aca0ed442d888883f3010c6b041299ad64b92063c2c905ae0b546b685131b0901e603c92c71b2d030637886528177) (ReplayFast.packedGroup 6 0x52dc51f82eb154212643c385f70f9e27141f483fb208a27e44778351056a102c9a847d38f024f223b5c41d07ea11e232ec039154a199455f46498f3217b634e87ae8a6f0b444c440338e0a00cc01c84fb0bda14da312c5f70c490fde019803700723ecc7f48e1308ce3f5a1e4c41d07ee465c3b483c88c4b00d4019823707fe07122f9c035006e00e47de8ebc8bcf102c92c45ad864242ac18d456587f60fd4510455d858248441ab90e305061e9c9ad89388aaf4a9c82245558c7a350a063c3f3018d078e0f181db1e3914ce73881df1c6112be7ab8e671e250cbe257832e8a031cac5e944af8e562f4c25744c3a53e1722257c00d1cee47ec3cb87c3002245e42cc8a73001a003c3c391211d7d03ee7d080fb1d650cbe565878705a226a419785f7235a27fa197c3c705d62aac4e882c9296e2b0c2fb8483144e0cbc222936a89071e1c8ba447f87fa031a10acf751f5107de12d85e509323efa0c6c63d21a2217c8a240c38186063410a85fb03ed10f63c09172879317dc8ba42158186063409f84330bf6033410a432f95562b0ca828a2683ef1ea409f85b7282a1dec7f2418d818607dc040818d065e10cc00885fb086a28bc53383c924660a0c9b2868726b6033415882b905820c6c4db899113e20c9c211c65507de51121e4c0110bf60f2427b94e4879300cc01c83c914c613ec2f385370e0a29ca197c18d03ee02045178701065d06360fb8081031a0bac53943c9879229e2197c7892801063606181f7010200442fd832f0986063421180cd292213b42fd855f0ad2298c5338a6b0bca126437887810ca61a247028a6c884706342fd843503ee020453c8a63079317f4527418d8bf610d40fb808101860cbc53c87bb0022130ca5e8a4f14ce29ac27784990de20f246b38991031a4f044779045136d063615882b5031a27c21e4ca6b14ce293c28580390b121ad4536856b24c10cbe21980110bf61e9c9198727206a0a0c9b294c7019a4d6c875831b05721d141a58fc107763972061c1f70102030c19789690b1e17ec4be85e90bb21b44a55432f818607dc04085fb086a0cbc1e48a4f0c0629e21e4c3c90c064cd42f586d12956296a1e4c5fb086a4cd42f586d129562b2a197c0c30a024cd419780c303ee02041e485fb086a29e2197c1f70102030c211832f145d108e019803929d90f26280872d0bd652944f884170792264453982eb14ce12644db8da520890f268ff8a72865f522c06142e9893241120a1c3bb08f5031e1999356818707dc04080c70186050c30085fb086a2b2a0a1c0c303ee25f404040c38bf610d40fb8081018e050c17489830bfa030c4b242e98bf610d40fb8081018e050c30085ff0186297a0a1c9690c0229e2061c1f701020bac982800b2686064406180c7006a00e42fd8435028618044ff8aab02e2481451384091ece3a942d184991ed217cc5244143a1c61ef421a898312ea25642c681430c7e1e3c4aa835112462244174840b240a2572175c78b29290ba692c905712a5031e2fd8435152a298c54880c7268627d2063c96d082e0b444dd80c7240a2842063c9970f52003c01c82eb018e4fc454042d188020ba2097c5792381030e0fb80810bf64c14061812f14c62a443d482d0818f031c95a42eb8dfe1be45408a8d26d626ea097c0c303ee02042fd9305025e18044b487a905a225f2174c2b90e0e4ba2168c78727b61eca097c5fb086a26042ff8a5f086a10a44ff841f144e00cc01c89d1279a29242b985f50a61030e214841f03ee02042fd8435260a1d9c09780c3144e27fc4e88981279a29248b58aca81874c140fb8081025e1ef4061858b0852101430085fd12b225a44b290e312ea18fc3c7814312aa0d44491889112fa4964a2a895282871e144aa412f8ece10a420f8037007217ec21a89f5152a25b43018a6314a6438c543812f150219ac37f8a90825f25b4492932914221e3c3c0876f0b1626ec2da940d095223f448f8a91018f1a1c8d440c38b161d9c214841f03ee02042fd843500164c1436884ed0dca1b64a0080c3073a050c2d69035025e0c7c0638a9514220b4419b87eb1519031e2c582e90c02031c4ae83370fd625da174c5fb1302289c4ff89d10bfe4f3452f939f149104be37284ed0da200cc01b830f019e0bec27b82d1018e04bc4c040c78c0225c44ac895312ea031c4aa42d193ea2a545408997150e26ec063c6f3056a1e3c1a887852871030e0fb80810da21b64214841f0bf610d400580c3061e033c2a68557018e2a5450887eb0e962a32063c4f700661b94368803705f6031c300812f944e27fc4d486251491031e2fd85b512d1030e3b381f701021b44a0086d9260a002c21481910bf610d417480c70c02030c4ac40c78ece1b44a008039150225b43018a5309ee28cc24c82d103c6077c71e40c3a60a002c214819103ee020401c85fb06f618042fe897112ca4e7c4b085e50932031c0ba817301860bac74840c38072030c40e882f025e3d14175c5f712f9031e01a80330072394c6fc8f031d4e034c06394b085d31d9c36894010db200e42fd8aab13022a544ff81710bfe297c9cf8a4909320b4672981e91e0507de2fd8435008a01240fb85b514f908561168214856f011c02186e50db20c920ffc45f1a5248520fbc047008601142fd81f703fe0814219831b074208542388a510bfa))) (q (q (ReplayFast.packedGroup 6 0x14724e4c58d27a521461bc8e2705bd11a637b86a7156d05ee2348914823f48841b78851104a047a006c00d02f5271600693448553003415449bf801a4b3a273c00d09cd26ee00694f4844f003411349b7801a431a496c00d125926d600691ee936300349df49a9801a4f624d2c00d26e92686006938a831f00340c7499f801a4e4a4cdc00d20e9265e006928c9323003489c42e1801a0b824c7c00d2189262600691ca8cf7003433d4985801a4a1a163c00d058d260e0068fce930300348c0497d801a46ca4bbc00d1f5525d6006915292e300348ac409f801a027a4b6c00d208d25a60068d92923b003448e4967801a40da4b2c00d21b5258600690bc92bb00348434959801a41f24aac00d2075009e0068026810300340404953801a41aa04ec09d0a1120be37e882e92a3183ca3c45038f7a140a49cc0d70659086e146821a88870fb4221491b8de24fb233ec15b0cf90b3635b82cc8c47184484740cb8c46032a23fc56b08fd02363d0808c88470ad421148dd87de2c82198c4570661101e2078406892f13a424b48ab8c96425a445c71929b9216e3c094a090971bc4a0748458de2498a403c3ef100d20e63789398823f053408f455381da154a2aec4290ab920ce1449324905f1c8490048278f1e50e240ec3512911206e3c188dc900f1e0c96447e58da2426a3ecc6ef24e11f5e3de93c68f4b1bb49e5411f81fe047a288c39913bd024e07993ab0a460d2c049928a89fb144427e46e1801a1b7ca8146c38d8e1b0c3de858d0a0650ea367c1cb1c8919a60eb81e71e2d19763b087670b71189602480450b1e246a05cc4ef0ada02e42a345b191f6499484e439ba0f21e6434e92a5228e42320abc23f02ad043e0b28111073605040a385b1021d13de006888a81d703ac06784f7060d17ce07f92b28b8b00ac06f88048b7b0a9c940935c8aa7154c067459b957a1c1c4cf4565801a1dbc3d78925055e2eaa09dc00d0cf61d1481840cb801a1cb43d284bd0d0a5244065827f21b63f3c09d85bc8a6f180c58344fd81b64c3223fc4ef0e261512096c28d06fe0ed4419812c87ef1e0c1f782b50846237422092b486eb0ad41f6940886d305941e2436183f64e9a197c02f242d0bae160831c85b7003483a91d2853b1c9c9cb829d27190b4637b86a71e6d063600680451b4d050e00f84fd2766515a063c6cb0fc5030e343873880e7075c0f38f0c80e31e0c8fa406f8bf601b647d87af11c61a1ca6740638de6063201cc40124f900de3c39192806b1e1c3e640338b463eba014c71b29e500461a78554801f0cfc20f8142801b0b44006911306d22a442c682d1001a031c1b489a51392003c552825b0f0a107421d832f006a00dc01c856527ce46d499b91d512fa05bc4f1834d2866106475d85a31f71003e168800d06d227243c2843b065e00dc01c87890cd21a6c559800f152216342b293e7266e47544be89e3069a18048f1400f85a2444c006c00d06d227ea006c00d06d2278c168847f134a27241dd841f00e201bc0368073018625441978029001e1da43c48c09154a2acc16d878f0e2a1f6c20b897d216629ca007d4bb05a1003629b800d001e00444d2927d1341004600887810c7a0cbc3c88035006e0ad401989c907de096c40385f30b363ae2019c03700721e1c3e6910b0e0a271451f83ef04b612647d940118cba0bac3c3910b1541003e006853705a2003c1ff865c801f0fa419787d9157e018c37d8a43093217ca006c537001a00cc37586ef0fad003629b837b05a200340078361002241b44d24011865e0d5420a82d10f7600dc01c8011075a0da44e4878507de49641fb88931122218c43987e506ea2a942cd87890cd21a6c8c18ab286d318941684011856a0cbc388872f082a1e443dd836905d61e1c3e687cf0e0a00443ed893f1276223c92c89bf136a4f1c2f889ba80231e1c175807100e617eca7780110f321ad43da40118f0e1f3436687c1001a00443be89330b310da61978355082a1eec01a8037007227243c283ef24b20da4449889110c61f9455287890cd219ac34d86cf1566460c2c586e10ef900ce1f4832f0e22105429b83550f221eec01b803900661f5c15a92d31126224488b89430fb617ec3ec8aa513921e24334866b0d361e143688ab3230617142c5941b15211f661ff82d08faf2694175899a80670fa419787d70fb200cc9a089a480671e0431e832f082a1e4415a92d3100e224c2c688630fca272401989ba8fcb0ad495a873522891f6620a89b5131e0ad496992b50e6a224c43191448faf0fa419782d109320ffc2f9c9a513924b4ca1a90448a6f11fc168c2d10fae14dc16887d70be64d0450145f385a21f5c1758a150932206c3ec89d70fca26c42f185f290371f5c3f4c78707d2464a3f2c2d10fae0bac50a849900de01b401b803900e201cc06189b104b63efc5f285f114211f6616887d913da0ad43eb82eb142a1e0431e832f0f761e449698807112616349d48a0b1422512450347d985a21f5c1758a15093200dc01c89b104b60fec7d947d794420b4619787eb05a22afc32e8d6700c6269437d8a4309321f5c54885eb139217ce12d85f28faf0cbc3f58abf00c61bec5218d67134a19743c0863d0f7601bc036807100e616344e4825b07e22f9406187d72202278a168d341065e1faca5b87d905a226823ecc32f0fd6) (ReplayFast.packedGroup 6 0x83a38bc921127511d620e879923aa1da43d8847708ea1a9435189688dff1e6434d87890f6117b63c385ec879f1d741e7422b884a08ac23b46a18e2a474233ac63d06de0d949cd865a82fb05f46bb85b28cb31be43a34447926a02d213dc27b0d423ad2221c78304b6110c46e881d088e4de443845f98f7a523a2f8c6a70e8d166e07985888afb13942c44483a91a18ca16cc2a7078901462c391c48003000424182d900a110de01580310bca13c437691c713910b6616c843720ae261a21bd341005600bca5a87070df21bfc2cd898d133221144ca92530fd6269a16cd4b7268219642be8a3d06561fa49a0802b005e00c416c886111d610dc8918a368afb00ac01780310dea15f42f291e5115e22d4464886713921e1401b83e905b20cac4e1457d806e00ac01783e90be215f48f988f910ce0b641958a8b129a24b44fb457d8bee52ac8de8a7f153e528c2be45f187d21bd4015802f056a0b7c430885f10ca23ac82e88b323e6448c53f8a9f0bd217c42fc4659a96e4d043c3802b005e252450d8a010dde196450785e9237a1f3c50983e923e623e4433892d05be0ad44f546598dde00ac01885e523ca22bc46489c90f0a26ba2ddc40f0ff515f63f58aa886e31bf42be89bb156d0146000848300a20dc228fcd95123d014683d8ac9143e196402887eb28de2af2028d07b159216ec5518781006200bc4d186f30cb623dc46688b311de2314538860f20f62b2438a853b0af218c494a85e31482014428f4659943e41ec56487eb08d22af22ddc7eb157910de3c0925686e3287c21b837114e10dde3cb860b0b750dc61b8848314b21c5c01780310f36196455e926b228e1ed44878ac915460eb43b3877f0f1e271c1bb89e1124e25ec20886030fb624fc89591f3208a29045ff89a286ef00bc016840f069e0ddc43a8871225624dc8f9918b14822b8c547465986e2120c3448aa30f12243a2f8c02b0062146627786ed0ad6146221bc483143e29641b8843715461e244878a70886f17c44778937118a29c448786750ece25ec493843713c117c601780310cb10dc62418a590d0e0dc455185f112f629c433ac78b13c219d449f91dd22f22b2233ac02f006219d23c5c717006200bc8fd8ac90f1e104430187db127e19d689586598f1619622f8c37115461a1c52c84830cea23bc49b88c514e21e6c309843713c204fca0b85f0886f29c438b87930ce612a421b805315922a3c207918a8ceb1a1c01780310f0219621b8c6a706e22af22f8c613027e50521b8c3710fd62b221b8d17914e10006836800120e62b22000c48320da0004551837114e116a61188617101616a431c43718e2a1e244a7879b121e451c3d989c70d5a1abc55e83ad07760f0c4a9897d13c20dc44bd85f1127a47748338a590bf602322f8c34f005e00b4439878506ed0dc61a7894f005e00c40168613101618d431c8a590bc6266c33d8a410f4a22bc439837107d24d622d4c57712a502363c4879b0f5e1ecc35686af07760f0c2d48049011a25622d4c79b0b6a432c405818c811b25f48db40578f3a0eec3d987690f6a08c473a94b90cf618e202ac6a71211014e3cd93c2800317c4000848280a30144029805700aa00c401685a90b4e16fc3ab88d71152000c2b886890ce5000683680010f1e1e4c5648a71011a2782000d06d0002278433a878b8f06271a33ac6f1006200bc32d88ef126e00ac4228a8f20e62b2438a86750bf61834833897a8ceb23bc46288f910f219d43da8687123e12a44424675805e00b41d6878b138d0006836802b005e21148f98a8f11de23e4462887900022b24305924480031c541dd906d083e00048bf86748be3120c8368a4120e643ec5648abd0f1e1bac2f888ef11f2231443c90c110ee233c4f0841f0001233e8398ac921f62af434486eb0be223bc462891f11f221e44e384a9005e00b43c1834f06ee0eb4442cc7114e121de83690fb157a41cc564878f0dd617c447788c5218223e443c89370e2a17ec3ed84050002278420c897b0c2629c2000c26b087600040298055005e00b41bd83bb04de48ec4e38855069a1e0c44283b506ed1e2e1a783768caf0f0c1e0897d133618ea2fcc9bd14ae0d449de93ce8be300bc01886890cad120e55885f9150a17c43c5848314311e2e4e088cf15721e2c4a585f9150a2ac44968ae90be20fac43b943f1339233e4e088cf156217e454285f10f164a6c54c894b125a2ba40178031005a0d441f5837110ea44ac82289d7133a1bac6c18aae8f17252c2fc8a85156224b457485f1005e00c401683e9080227044ce835110ee2ae4467837110ea44ac822878a919f0ebc8fd89da90ef0d44015802f005a179c449889110c621cc16c845906e117e655885f90bca4d0451c478ba37a2a622fcc9c110ee2a643c18ab10f1628e42fc870513a22ba41a8802f005a16349e988cf10f20de41f487d090ef2ac43c58a390bf2274457489c106a200bc016929b07d216343c293d310ee0de23c5c9c1005600c4278878b0a3a22bc464858d0f0a4f4a4ebc02f00621e0c32d478b95621ba437886f5153226743c592e293a32ac44e882bd07f600ac018802d13ae28e405985f9253a37bc70d93012481275e55883fb005600bc422906f1531274655883fb005600c44ce89c10b1a1e149e988cb225622c48228a990f1645b451c84f10dea)) (q (ReplayFast.packedGroup 6 0x3cc1d441e183c2079c7844aab89a2135c80c4aa98e4246943a44aa59dfa39340e88f5295472a8c0e981d11d1d2a8e7a181d71c89157e61d849918350d1e02180490abd0a061408026868313b42e3433b86760d04040434386860d1c0404aa1933a116422e8dfa953f446ca714a9b9f263f5422d8f8695331c543c7919e952b53148b14a91882e2f5a2ddc7910b752a3e34d89ec94430d4428149658e321bd415a925923be445c3aa9164929b1a9c68b89ba8a6b303420a8bc489f313e429a47298ed2504227cc4f9277514ce18283110dcd07667d381d91e9a074474944c392ca1ca20eac1d51caa074478241d58396072471f41cf839e14cc4a681d51441050e0b884c2815f02bc0a1482f803a20ba546cecb1f2d29562088a54839f05bc0e749f78f7a4fe2176c74105d925f62f2897c8a6f17f429b4939851624e214fc6d5053d05560aa89f684c70a9c13146e18ef21b82545c79b23512a1e3788c0a831f10a40c741ff87d607fa4c7c6e5131d01ce73e80731c6a074c73041d983aa07647224a41808229023d8c7890d5e1ec2542c0d501c23a02500c6cb14012a0606a80db1bbd2236016888c94ff309c229cbe707d62e02228c45308a129e66f88a5294370f5c0de44c38b1a130a06ec0dd14351f762f5800a88a311447bf43db8fba0f6a539c4551d0516662e99382890f121c2cc49718eca1de43bb897094db336466d40dd81c20372535c1bf037a02cc20144af8d965202072c4af01c9114622a84511ef91f7e3ef86e694cf1cac9b64a39983a179461a4a0385a6499a39bce691472072c0e48e3c8d9f267439b86cf14ce280a407c80f15fd1cde39b899c94cf072c0e487371c811b3e39b86ce933b267453381cb039238d2533ce6103b63c324c6cf2d271e3d82367cf171cd6076c7ad42f185e226343678f5c94c71a94040444b8896116c7e84a5f9e36079c7374091812202d2520c03d1e9114be36686dd0a5d0a7e36f829e828b1de43bb8a40820b04140a249ff807a27fa178c98d1e11055e7638faf1ec23f4c0ab8fc885cb0bc417242ff8d9a1b7c17f4a5b8da2458252cc6cb2859295e15a92d894ab105c5ce400ba60a002c0c84a538e560c7a177c1bd05de06fa528c6ef2909290e020803f007639ea2e1c01d14850e3e1c785c30ef9293e0e981d11d1927fe02089fe9493007c9d743db87b61df24e4ce991d56079c71241e39392078a521c0210321290608b8960947f07747aa4a37807a28da51cce5303a23c0a510c1d91c5d19a672086691e81282e01e8a38895f038451041e3895e078c72481e71df1039651080e5141528f60c380269473010401f8f24946f00fc01d8e328cbf00f432f4a3380763912507ca33141d197e01d8e3085db0bb432f4a339466072c0e48e2094673a640ed8e249393078c4e481d703a638ba517c0df01a638b250dca1b1cc2034c6fe4a279cd619a47cd40e78086039c0404a219f06489c73f49f595ce105457d49f193ea27c47104a1b81b603546ee4a19959e28563f58a24942708cc11a8080942325ec30b80130321114e2298f7e93f305544fc4a0f9c463a8c0e88e969417035c7354a078092137c0404a039cae07447834a018da60c724ffc03b1c7d037606b80dd1bb127ee0de801b016927e60ac814d1e3127de0a7815d1d3d27d60e881d71d3927c60e98e2a83f707ec86f49ed8e061e2482943a9875202d22b7c15b0add27ae0e981d11c320c3c6f249e3855a199a2cac0250b29276e2788fe293a339947aa81db1e2127267808f5703a239420f1c1e303c207340ee8e3083c712bc0e581c91c75073e29981e30392073c72345339392078c29949c99c923be40f48f5e825b054409649c38d961b4c18f49c18f0e1e5c3d987af055e05ac83691fb0789200640087d8937b41dc2f493388bdb1e642f649b58c6a18c407bc16b01ee13da4d7c2b90c8a1c0c373429b89ba0a6c9914247848e098a2b0c6dd0daa15824d1c153008200ac06f93228cd700f40e8845d25f503e607c874509d216220f1c1cb03c50926322866b27e20084124922a933b392c7a881d11df5206612d9145103247ca2eec5e90bb926661a886c4849b0934142499589321b124c6c1251eba07240e88e5881c726346f680e31bcd263606f80db1d5d0236307808c930f12a48e742a3808e0a8c040497d8f024164825497b8af615dc04045678da21b2c02180490acd25a63c087851725155e1f7855692cf3fd476d85a120011b1603886c52089253e36986cb1b010e263c883888aaf0d4495a92590d0e224c44887b5225621cc1d685568ca71e0c1a886f1213a1264477865320ba1b1c1e6494d9e16074472d494b8ca2135c34b421b847e086a18bc3170a9a1b9a4a4c5eb0316259c1f3490396b2240c8368b38925b08ec11c89851376161494449098b0e16144a987b50e8a11ea481c90316b61fac5ac94b716ad240e8c486111691233e13590d8916b01d41e243f786a20fda2aec6890ca909ce0b785f704e512b624c917123e509ce3e787d10ed2486a04bc727058210a414192110aba4e1c04b8324800f19c434a8903114e2154256800704e52216202920b167921de1a8855490cf1a64a1548658bbe042c091483582a620d240ec3e524a21de41af89b48d7b15a45cf46b98d7a1ae4a1e45c98c0217223c5c6450f121df23aec211245e) (ReplayFast.packedGroup 6 0x1db41d5800501a200d422a923683eb01e42488d41226a33146a88d2a800b0a44025807900620a7c536830f000a34f46ba81f51ab50a7e03c8031009620244189321024e34320dac009036a18ea0a2c04b10ae29b441940d19a760a2469e407b80f200c41128d5b107e07546b58cc31b0e13f469340359a564bf468a40098dae01bc03d80d10012038c31c863b037617ac95f80e508aa1b3401a84d300f200c417f8145246e344c20d803f1ab60a246b885a119e1051636a86df0ef21b340bf82a907be010c02480670a264ac42b0874b0c4e119c88f91aa80f71b5c31d81a30c7601ec0a283bb08ce17d48f08853053d051603780e50ef201ec36f83e50d9a00d44b080ad147e04e615786d5028a04e448a936d027925864b8923682730abc3b68765028a25848538915235633f409c8595152310445484a3f944a25c622a80d081cb01e46d085a119f501ee95f82af0daa1b343a5807b29b22564132863b00de134c36f82f912e210ec689886d12ee03942fa885292ef038c03c80311ab60342436c86d00f125c636a86cd0e9601ec157806f078a1b7c17c863b0eee1db43b987650bea214c1c7897090db0754436438f87260e3a4b8c6d50dbe0c7a42bc857147d20ce03c80312642353c2ce8d5289a701e426984d51b8d20164e2806900ce0f122afc76d0ef227141eb8f5881c74bac978400980f2002495d80e2800b00fc03c8031100620146b5885d04de20cc0028d6f261e32fa20dc0791afe1684679406f8c7606dc31d81b90c72157c2fb807909221b7436694d7034a1d943b687b3083611ac36f877900de25dc0e3846b00f212443b686df0ee60824105815512e2019c8d5842b08060b246b980d125a234d42d08cea8abf18ec0dc85f700f2124436e86cd29ae06943b2876d0f66106c23586390f5e1b7c3bc806f0abe25de1f38d388abf0abc48a830f0eda1dcc536897f12e101be2fb85eb00f21db43b287af0f660abc3bc864500f6357495891ab214247ec09e84a119fa01bc2af840b181912863b68773122a0c3c4b8441b8eca1db43d987af0daa1b343a5863b055e18e403c84910dba535c0dc89770836344c2504cfd80f236bc2d08cfc883717dc2f5876d0eca1ebc3d9807b0dbe4a8c201842b23d604f4037841b163d01be3b686450eca1fac61e8c3500de3072554c7af136a1eca552c7650eda1ecc2308082947f353c0a98d0c852300fc01e8d1083ab0a441458d5e82a307544ce81cb0e6e0a5c0a8803123451f7e1048f2889974a5c55441d58e6e135426581d51f4505460ad8150873f10e41cf946687bb1f14841415f8f8e0f743ef415182a2057c78c41cb954a072c73181db1e1d072e0e581c91c6d073668181cd147e3c42684ce831f11341e9f787ca9a0b3bfc0e88e4e839b074c0e68efe9a073e5479881c91ec534063b0876f289e1f2a67fc4cb09aa370a67ac247217209a2676d38900fe4922674c79b209924e621782c1224921ae2bc863084e30a2c49c827110b221aa292c79b124a16e2125c24b27f91216292848499cf3dcc86942c78b6e338c3bd82c693f31dec2dc43d98f8e0f620aac15513f10bd617382f50dcd33962c9835f022d338e3b087670b6d338677b902f0b42409a66ec0791a0a16846e644cf8996133c8104c1b827e04d41e249f993f2306c0a98e9889b7136c66e902b09ae407226dc4d909a6136c8114cdf94c64e5266ec4d509ba407a01dc03d007638e2531c6a314c522d64ac85b88fe713642df47a780ee22d2349c25b0de60b7a12ac061100622643f982550d2517c637b85f0893b1e24356849c89731fac5a842818f4e4fd495b84b90501336e3f58c1c99b3307466bc7eb18cd09263c4824899ab26ec3a64cd38e4e0c825efc7eb17bd33463f58bf881871ed42b480c2999f18f48304ccb8fd630323bad1290ee91c9651287eb158112d639284b50d464f9213cc2790d4a4e5265bcca5199630d234fc69f196d33363f58c2c99971fac6504cc78fd62f5a660c4ef0dda430a1e8c48901390f3e1e783d09977342c3da46c1927a24ec360850299731e0402c4cb7896a4fd265ac785157d32ae390833726f5321e1098915041d314622c913a98870d5c3a74c3b8da21b643a34c398a7e416a60dc15513f23ac22ccc34528a5001e147800685cb0b94155937e822b04542cc4ab9805a00ac6f541e183c23a3c7a181db1ed107860f08e5903ba39122cacab915f109262ca8248935f26bc15c92ae8d571aac3548080981713949c84bff8a9a1d0c1834b5996b22b725ddc79d0f661da41d341d783ae536a5d5c41708222f2a5cec7ad26352d6e0e581c91c712d6656a83ef15d92c5619f876a88e71f1c20e833323aa11cc17b8a5b14b226bc9544aa3962a42c252fcaa314be501a5abc7b50f661e2492f4b498a7e3fe259cc9250786048a590c95308f92c567f8859d0b3e3b42584c4a7094a01fc97f4b079dca4022565c4dd09a240a2564c9ed04cd022e0458089120d0d661ac83a683af074c0eb8e42812303cc0484ac387761ed21dcc41708322e821dbc3b9076e02023dfc63d0f7e0d449cd9044957f0d441f5911490ef1efc43b4abd824625d255ccaed07d62b7255bc9bb0f5d252e14a894a95671f1486e4ab181e6111a46fc4f311be462a4a6c79d228d1456358894c8a1f01e428a850f199d2abe38e937a8753))))) (q (q (q (ReplayFast.packedGroup 6 0x18e42b48cb3192a2c8c2ff8c8118922f2420686ed0bf613c42c68b9b0f0a0ebc1a784b527ae412c0b781df058e0fa41fc8b650656117c44e887f24320e1c4678cb0896b1e1447188e11162486428b8cb1093230ac34d8cac858f1e6c3e382c7175e1da48538472854716342f585f72286178c47d88e311c222c405f8cb317922e6c3c29219192a32c43cd84ff19021ee43078c2b21b212f425a879f0af60a8c85385b489ff15ac48d847f130e32b219ed213067a13fa322c7b90c1e191219ec79b07ea43348ea876b03061da43bd81bb06720cf44ef87af078622d2322c57b0aee12f44a98c7089ff17ac1fa90cd23aa1dac0c181870ed21dc43bd81bb06ba0ce419e80270f5e0f0c33d886912b2470424784ff0c4d172e2bc90be8a1f1e4428745658f0a103c1a7858d0106467a2b0c34f235d157e343856b0e261ce2154c0f9055115462088c3c8a3f147c84e44c18d3a4a921a4c58f0af216143d492770b6e130409b83488a930b041f245338a6e31b218cc319062d14be1cd94668a430e9c0b682a28a2703b48c6450f882a1fea27ec60107bb17f45824005800a0f720afc00502bd139e002924e89a7001467a43d9800a0f6217ac00505e913360028b9c898700145ff42e5800a0b92256c005156112860028ab2892f001429943a9800a0ea21cbc005072d0c5e0028316888f0014223410f800a043a075c00501d5024e002809285c700141714485800a1522239c005295d11be00290ec88db00142a84455800a504a225c005210110b60029246883700149b343f3800a24d2183c005060d044e0028112871b00141c643e5800a4a2a1efc00524110426002810887b7001484443cf800a1b9a1c7c0050ef90e0e20886a0869309ec4c84347a8162f9a17fd40b184d0beea058b0484f31c443f5827885b71fac61a42d58e221c5465742ad8d82419a154c4670f690a7e460857085231b4c36d874685132c8c0dac1b5163d07d60fa8c9484f3419c5d34265800a1f0c1ed420fa25624044948b95194e19545ae420d8b960f3c2788be083eb180464141d5873a519a0e4c41108322e9a0ddc7691bd106d63f58af8835f00143d6810e83433364635419f8f061efa085c10b1671063e1a384c2828f24b4484406f8ede01ba0a2c3f308e504f622e844a8273025424241278e4e09e208bc521181503f63c08a8681cb182450840e3899a268a068c14f0cd5027e3c18674812300bc4a5408f8f8e2072041c6bb0d7101ee3b3856480f317d416d406f8b2e063a025c7810959001e2688006800b1d943b687af000a144c025849700dd012e025807909220014289852f00dd012e00285130bea01ba002c04b000a1db43b2807b0f5d012e3b687650f661db43b287af000a26fc35882af0106012c36687d1046e023ca60809125960bfa048c005046e012c15481a7032a02b409c80e4811f001411b808300960aa436687d10dbe023c17e8079039a36842ce8da2811f001411b804b01061db43b287af055e4b2c03c84910a5e1dcc0b5876d0daa1ddc36f86cd0eca0be41e28853071e0c7a041c76d0eca1ebc1578005010611c44df86b12982012c0d78cf881071d9402586cd0f9a001436f81ab055206bc11b80e505fa0732025c6d7000a012c3b6876500f703dc3d9404b8dae1db43b287b3000a06a4041800508de1d9407a876d02d62adc47882ad011e012c03c84910a5e1b540cb84e709421f8c03d40838dae1db43b280830f65023e0d8800481070014a85846d02d601e424886dd0dbe1b3496592a3032e06a40d694d70362443417d94ab08061b84216807b827a33742878cd71471012e97a94ad069500d62d78146801b082491240058eda1d943d98005006a00260b493b6800b001403c84910eda191436686470eca1ebc95682d5055e46c42eb858711120634132800900964afc006843b1a2625dc0ea8348801b1b7c002876d0eca1ebc16a86cd00f600340e292bf05f6448401a84030abe201203dc0050eda1d943d792ad0c8a191c8d882d50d9a160401a86df0122068495f82f8801b00d4002876d0c8a1b3432387650c5217d42fb87af255a0b548d885d70b0e2c340378953001901be03c864514621264534400d8eda1d943d786d5230e1b344e29511001a10e404140358eda1d943d98005006a05a43b686450c8e1d943d792ad055e46c4a268990806b1db43b287b301c61ddc03c800500621db43bc86450d9a191c3258765259600d40dd81bd0c5217dc3d792ad05aa0abc8d885d70b0e2224586818d04ca00240258117154a01bc0219511252621b44bb93e91a9e11746c4406f813e321c536896a806b001407992cb0eee1db436f87790c8a1b3432387650f5e4ab416a82af236206342eb8581022e2224047826514da324c00480350c5206e410783e501ca0be45ac403594da3374886880f041a051443683931aa9002667f8078800b1db43b287b3001200140cf863a800b01bc0da8ecd00121db43b287af259605a426986470c9642a4091804b10ae03f4002929325460a4421d803501a2089403d883d08ce20ac0fa812703a607246964127824e0a7c14483831ad10a7e9598d7e83eb343c1448d10806b01e401888031ab635ac6a68d23263e32f2002c6df0ef20f9417f83bb000a0e4c01a81cda46e48d45924035839a07d2002c37b00961b7c3bc83e505fe) (q (ReplayFast.packedGroup 6 0x1ed40128262826b0f2c3cd9415067a05943da8c7122a2139a076c1470af2161c2c282a91641023604687e70181032e31f90f6818302342f585f702f203046528ca117f6032c16d85eb0bee10843ce83bb0f662b0c73a91e1171a1e24343832716a6108c64d40cb8bd617dc6528bfb22860b6c2fb85eb177210542fa8c5b0dda2e34212827923c231dc5a984ef056a49642ab889319364f1414e8c9e818302342fb80c10196172464840cb8bee03042c685f518ce05e46068cb3011a178c5e285350f221fec63f8617019631145cb83550b1a0d1a065c5f70182178c65981790a6a16345e287910ff631fc115808c818302342fb820f0182032c2e48ccc819703042fb808d0b923252060c5f7041e05e42f185f5011a17ac8a180c119b616342f185f70bea02342f5914302f2083c060912906821fac1ea85e30bee333406586ed225217ac8a18ba718821e4431f8ba706aa185c278858d219e15a45ba87851242140c9ce887d115e05bc28b875d093204d461e878901d90f562fb8cc6818330446248c6b17921dd42c684f106aa143c640856b192a1e6c867948d0b76224c47183d51bb605bc5b286230ea233dc65887270b5232b424c80c10d0e1ed498586808c472204076877f0f12229431e8cac81db433c3cd8613121e1ecc1d684f7071603b49bb45bb8f3615ac458891b195a1e2448792a30f65143e30b850f19ee32c40658c948a1f30445e4835518d616343ba8c4917360d1e3c28cb5075e4e7443e838b02de04943ae43418fd60c365d393b9184d084e5eb8be70b762e82107c5f7011a17d42f18213068e108402b83bb15861e7473a91e10bf606ec3d986871f82452c3b18789181209ac186870b041e0f3c2c688e306810d1e10981790bd617dc8a1808d0c46163430984250876071c2fa85f70bc609e486791e10ad22944287858d09e20d1c5b38ba117622ca43c2835128160ad441388e30fae19121a3c4f10b1a1c443c8866b082a2f9c5b48347165e17f43c2834f0d86238c82092691162028c6e78d571b321e92335c7910b1a1fec5c08be7168e1e141a782b50aae209c63d829d18f9192e1f789648c4716342f585f50bee178c13c8d9d0c46143e5d68be10a1e3132311c623176919165df829d1785188e3888791233e10545f8421382f2023433585f50bee31ac37684f10b1a30442f591430bc62f24212822b23c232045b28b9b0e2615ac15a8785199e32b414e8cb10c7e486442341798bd617dc04694df196e0234a6f85f70bc605e4909858d188a32cc0bf8bc50b764f8c63f4179a4260234a6f817f0bee17d42f18623085e4df46668613212a084c0bc86388c4705fc6248c6b09e24df4a5493e30ee22d94640832b0e2615ac0dd86230f4e342c87285891b5a23ea311c6ed115a245c28b873909321a1c8998cac8b93184c493877b0f5204fc2199459130609f41d545a98f121a6c38191cc871305649fb40cd819a05bc20282128457109430b880b251e50c431c81a50aee08ac9ac8339031909e62d4928f034a08aa046c08d071247ec2fb85eb0bea09e46414389811a47ec2fa85f7071209e458543898bea09e42fa85f720e6315473b83891859146e5d093cd16cd0e265f893cd17090cf686584e10ea643e4a0a4279a0f61e5c30887230c72188ca4681412196008c3a9408d8bee17ac13c8ca1194a0b6c2fb85eb04f232942fa8c5b1622178c19e8bfb011a24fc89583890f3a0eec56187b30d0e1e2484e8c9a87132c4462d8ca517f6023449d888f127a21fc49f88b1082e32845dc879106aa146c31c8b8d28822d4c641879b23da0ccc1d683c107860e241c590cb12f609ac09284e102f241fc869451b911e2c443768c830c1e2e3463b94410ad613bc5a9891b0a360ff464d80a10e06440a046c41719421bb43888c830f362e340468bb907762b0c3d986870f12326c24c8557213a2d4c47b88eb07fa22cc48c847d0f4a0c9c63b87390ad21ee2046c41719062e348ee8c77011a1ee42bb857b1936254c2ab91ed16a512d60c18a3c854706ec8ea42798bd617d42fb85e3054612d42e48cd905122a4413c8c0d188a4f345cb42798c0223ec3fe89410d4209e43f58c41267a48cc61e86870b6117263228be1103e2bfc2c688e50b9219d45d64645a286191435c879d07762b0c56e87b30d0e1e143c4864b16311ae630088fb11ce445c834879d07762b0c5b487b30d0e1e143c4864b180519d6473911720d119163228c0d13ba2c7c32194028c8b163433a8ae515da1e4420a87fb160a2c2c322808d163a2c643c086890c9519d6376871109e20ee430088fb233e238c3fe87550f221e3c458884917422ed45e182b50c8a2ca45d8856b0f4a246c2488a8f177d191e1dd91ec896b0a8c2fa85f7096a2c8c6358647182112d625a866b8bee17d42f18c6b0f3a0eec5cd87b50f661e143438789195a192e27884990b6203042fd8569238112d62fa85f718d60a8c2f585f72286178c5918cb3182212d4323cc49279a2e6a27fc79900d912d65e4940311c602fc45888e10b1a2e6c3c29219196232543228c810bfe13fa151d21305460cf42fa85f719b20a8c19e85f7096a180414444b585460cf42fb85e311f61ff44a084b5188a27743c88565172d12d613c82888547484c15142c78b6232b2151c5f70bea31ac19e85eb0bee450c2f182a30bf6) (ReplayFast.packedGroup 6 0x31dc64d8c9f09de1c64378909d11de231445b90d11252151c158826b28e106b63438bed01de07e431285fb035a18a424f41ad81de2fb4343862503f217ec30984ed24d606b4022879b009216e43bd858b0c1e1a74260863b0bc613e45168a3b146a1e3c3fd840508323d644ec44f9898218ec2f180ef24d62fb4343862503f217ec0d680450f3601242dc858b0d3a13e4202850f22d2238c3fe912b12821a8484e8a9c8a1f2a0c54494e70d4113e6260863b01de2fb4343862503f217ec30984ed008a1e6c02485b90ef6019c03280430d621acc0f191e9001513b64b1896f0b6225ca260c0ef17da1a1c31281f90bf618ac24fd4ad154e2a4c2d88a44835b293454b85b1155903be077822d298503be0d6949d0d621acc07794c3046e284c119804500924a8c29240ef8bea130424f949d0d621acc2c086fb0c7618c40778a130466442431385150bdd13062c0919b24d6527435886b3268229dc50941ad835a127ea4e86b10d4e160437d85f509f112068fd862688b3118c20141ada986527435886b30d4e4d04a6590fb032a284c2fa81a7035a48440e68019262a2a8a224c9f50832104c5ec44238e5a1c9c8524421811e18d218bc54f0ea50a16a1185d5037d092e19b82b90f86106c3cb93491d8208a438e874b062e152c5298285004a007412580b30a110e5e853839687ab2fec5a983ef17190ab610585588107020c156434da23a0d1e856891a868305c42c68601240d0a069fa804905010c8e1fd8036861b1faca5b8b7a85b70fec93e42c598aa0b14a5b8c52858b315483682c518ae1fac60a42c598aa0b6c1628bda85b72de43f38afd05b630542048c5524a6313c0b89215112a1ff483d93d118950b6e8368c54858b0fec01b8c548553105c3008a98827b04f4154844508923df2154c13d1f1611647c042798e3e158a12ac797210908362c3858512da1ed20d1c33b0e9905e63b483a2825f0c8c29983230a6e180458140c595fe01b458c408f811a01541148ec10c52023c34e8f7306121d32047c2290c521e5c30c926b0bd617d42fb907319063b0420282290bf6178c498808f025e03145728bad0a362e9a097c89111c2083447d881e818b16343de8b850f0a4864647408f9956073202ac5f700aa2e6c2fb8055018a2c8c5e485f518d617ac652808d0bc604bc04788fb27be17eca3c8c80811f17dc2fa8c6b0bd632945918c49279a3044471912b192a2fb465682e9011e2d92097cca50b1a31ac8a1817911f64f7c2fd812f190105e63c288e311c244ac90c8cb10e361a743cc8599228e2d941748cac818b17dc02a8b9b0f0a17ac652858d0bea31ac8a1808d0bc6172c64080c502f222bc47088fb0bf6325431c8bed0ad2246c656417997362f2490c8cb10d3a3dcc32487b52616535464a405580aa023439785eb0bea17dc2f1817903462b944f08bb913ca2eb430081c90b1a13c447d88e311c21ff445888c912821a845e1869d00523dcc3cc87b509520a848a383c5177e2d9c0a586f109321f4c2d88be520e2216c8f285170902022426e82590236037c12a41a38bee01540bc808d0bea178c10881a28427467c35f8715194e2ad43e9421184261cbc108857908d21ee431c85fb04563154126c791233e159435f89cb138e1f4c5c8422b8b1a30745ba8af911f61e142b04211842613f41084213881e106457c42118b1a1e4418687fb189a15945c041a38bd617dc5c685f70bd602340d185790f72320a0d1c5f70bd6023402a8179034617d462d8b1118ee4774047893f16a644ac1748c9b17da320a0d1cb11079610e45fd81a304562d4a0bcc055011a17ac2fa85f70bc608445dc85cb176217f4a0588e311ce1ff4895911712822eb45b38213049a10148218b2902f20ba45df424d8d422ed413c8bc284272e9c8948ba10d42179c5e184c1165108462f185f70bea17ac0468055049a172c109817f079616343c891430e4210bc9f394a90e520b049be82c502f219241a6877103764a4c89f87af0f4e0c9418e82110e820c1c2fd84ed0b8e238449185030f022e4213cc6490d3a3dcca6a930b0f69084e2c687912252084c18687fb189a2e042c687910f0a159455f85fb1b3a21f431c920d10221614092826b19cd093602a808d0bd617d42fb85e3171a316c1268c35075e0d3c9f394a907d22d4c0bc89951935093661a840f17f62e341f58c83219e2fb42b48c9b0ca6155c343819fa54a2d4a02ac0c5011a17ac2fa85f700aa2b945dc8bad0c0223ec4739117033e2c545d0419f96ce510413c8b2880ab031404685f70bea178c1268b150b1a067c13c858d05b60154154419f95fe23945f0405580aa067a16dcb6911ca2b720cfc58d0f221e141a7819f0c0246bc47d419f96322bb424c819e85532b544728b2e849b031404685eb0bee2e3458a8b1117f6068c13c8b5283471064a208557222e326c4a1846923ba31da062c0c50119023e1fc82bd0dfa1f1c19b841b26aa4dbc0d190a1011e1da49aa83370e421bf4921813928ce428c84588670499063e2c9827f031d09e637e83450bae0ff4a2e872105724d5496082f88373405480685a11dd10316a2e9475084a0cfc0dc83c3028e031466a41798cca09e42728178842305fc21793e726fa08443948771214e2ada13cc5f116563cfc0bc422b9956083ea3d841a82f3199416886a7093e))) (q (q (ReplayFast.packedGroup 6 0x67a0a0c00f0f6a1e6c4878767095616142c3896d12a603b403a86130bf603145458bed01de1cbc0a381c9031a05040b18bbe831b08ac5d3414181da184c2c38951001e03bc3cd8bed15161ed44878767018a17ec03a8569280a18a4255858512da4a940a041638bca09320a0d2830282058a0a3c00f0f6a1e6c4878767095616142c3896d12a603b403a86130c0e2a2c077880f04222b920a0c147028247c20b1c163168d05060b290a9028246544fd416383ee2e020a3c4f10e3215148ce88b881db1e6c007890f0ece12ac31c820d084101d63cd800f121e1d9c255814701da01d42c381a2828f184c30385fb018a003c487876915162fb493585850c761d3419f8ca518922e6c5918cad279a2f94608825304b62d9437e83f9207103b630385fb12a203143cd800f121e1d9c25587b515162fb4935896d011e18ec2b48ca5195a32042f2834c818b003c545926b01de31ac3cd800f121e1d9c25587b515162fb493580ef018a2544076874d29f216142c3940512a625b404784210c26051c2dc8aff12da254ca7c874d0e42058c848818d275a06b49218513037906b689281b7035e06b20dbc2f1141e168c39b41af830e10e20d6c4391342060c672418d862e007c01280cf243d058e1508127063e0c5c00f8552828f05940a0930b0036033ca3640ed818a25443cd800f121e1d9c255877f0f6a2a2c5f680ef05560cfc0a38c1b02ca0da41cc89911ee618ec2f5921301d9051e007890f0ece1e6c2db86130b7248b419380c512a22a2c07783cb02c63dcc0a38309031a130c18183e507a2078c57f418d801e1ed41d68a8b17da03bc93f86fd2966317c5be88dd1685051e007890f0ece1e6c2dc922d12a212ac3b4926b01de0f2c0a3854905820f4418483e682c7003c48787670f3616dc30985b9245a03144a8877f15162fb407783cb01da058c8a8854882c7003c48787670f3612ac93581478c76484c02a40c58f36003c487876709561ed45458bed01de031423880f50ece05ac8d5892705561dfc3b48991010230ec33f9335009e03b409ac2c1085204c61f3819724dd03b689f8c5b18c62bfc27e8b7d17c216343c7871522f9031600787b502d61d34a7c85850af2161c316895d03f23dcc4b6822d0269013e30784b329a5003e34e86b102c6003c077804f296e316a027d4b7001e089c0778aff0d6606b43588a13009e003c34e926b01de16340988c630f1e031431d85e300aa1fec20b921317c103160078bed01de317c3c0869d18c61e3c89f87190b1a180435981ad0d62284c2b487450e7603145be80ed22fa0fd45f041318d6606b43588a1312a2003c0778c4c818b163430087bd0e3213cc60e8411227e318c62f8b7d0f1e1a843c0917d117e24f45f080b7243245245d6404f801e49ac07794b718d5003ea5b818d009e06b434e80010d621acc3438bed24d61cbc50980c502620b8431d85fb028e101400783908263031435981ad0d62284c935800f00a9031635981ad0d62284c34e868724d604c406286390b0e06da062c6b3035a1ac4509926b02620154113869d0bc6063402780010d0e2fb43cd80ef07961cbc2fd860f058e08bc3c780c5035e06ec1098405074609ac49488fd21920bec20882fe818b1a1c3cd80c50ece1da43d68dbd080a1d3a117c5b1194d03163cd87150f1e16c40628551233d06de50980550f3602044b68137124a06ec0b68bbb0e9e06dc202830908a231046de8c4882631acc0d686b1142606341138bed24d603bc11782e100a218ec04087450e7611cc14290a9026206fc4ba94231e6a4dbc8519466850b1cec39f86b30d62020434e83cb050a111c4ba81c12122048423685250322453c23742858e761cfc3a2879b07960a1415e83db284e1edc1f9428585721a741e584e722a2455c142935d0a4911ce39d873f0d621e6c35980810d3a0f2c24a84032832139c8a8849f0f6e11cc1f9c3f30a11127e1e581370872083a24ac73b0e7e1d1435886b301021a741e583f9088e11bc2a6915108e642a409b81bd17664692239c79b0a4a1edc411809d03790e462d88cad194e33dc10942e1845e1ac4359869d0c6218d417090d2844f184c113422f8af251da0c6c6b10d3a058e0298163229e4cd20b1d22d035a15e43dc937102c603a44dd404f8d6206b43598a13031a184c30781ad0d3a1a1c5f6926b009e18ec02a85f7194a31dc64d8c9f162242743c788ef126e222c9098bfa809f0634309860f0bf6127c0d686b10d3a1a1c5f6926b01de0f2c2b485870e8a18a4a569143009e08bc29284a9229e139c1588ca5072231cc28f8c74872313bc38c85451176446447f8f2f123e325a117c4a70d0e25b4411895301f63f6c22e8af5174630c46118c3729ce4772027c1ad0d6626440b0818d0b5e184c1e581af0c52052c3a2849f01de2fb435884a70d3a000407d8fdb1d9211740708225052e210411788d50082013c2df9028845f03ec7ed845d01c2356c2678495203106360d686b10d6606346718a130c72108409b8990831b1ac40d686b30f360f2c3d989b5031a164450981ad0d661a7431c84210af226443a9912e844f06b435886b30d3a089c2e58639199226420c6c79b071e16dc0b28391031a11cc117808e893f49ac2f194ad228606b435886b30d3a1a1c5f68a130c7618d42b485790e8a1cec2fd913f194a) (ReplayFast.packedGroup 6 0x186c61683eb170901760d6805f033e017421c8167036e16540e68a7f0c061fac60e8c2d16ea17ac3e2858f0c0e49cc4d288ab04a2097c61e8053245a40fc85483611d9212641b58eec82cf07341f4844b02ce01720dbc9cd07d628920d7cb9707d631120d6c1ad1735017e02f85eb0c3a2fc202fcbd716d2017c02e41898e2613bc2b585468133181c616405d813217ac0c483eb173601745c0861b170901760e6819f0bd60fa429d805d224e06ba0c4c1cd033e0ae42ca85eb07d228946248a91036e017461391270c063114616858f15c64cd43038189183a1b644d293870ad609fc808915100a506de2f5861b185906be3f58b96834718b49fd409998222f5c0cf81cd13fa2da404c89a5034620bc66541a38bd6068a02fc1ad07d617ac02f84530347186c5f8405f87d207340cf82b9087217ac4fe87c50a761fac60686fd08360cdc9aa8721031a068c17c85070a0a17542e887e50162490c1cf94672126181c851826113624d9426381bf02424c141c786ab1322017a0b3c7c509f61c2424b90e681330fac3048be70c1606b40d78cca80bb1f14921805d066a443c8c78099105a07040b38864835f14ec0cf81cd07d20ae419b9355248644920d6cc1107d631220d1c9fd0a7626940c6c2bb26aa1c84921818c833f17ac306822d0c6905f60be890b170905f60e6817d016202b429d89cd07d2033c0cf89a5057606320cfc53b039a1f540be80b1015a033c2ca87c50dfa2dd420d82b9066e4494a3385d5212610e41c9839d039611344ce418d8dfa0cdca33824505f105f61f49355039905ee7ce81951c31052e1c687b2828f1e5c2f5860b17ee2aa20a0c08d0c6504b60f281df1e61047e5d58c1f08122f8a075ca27149e19a206dc4092429031e06387ca81ab0ad420b83ef13b5020e3c2858d0f220d3c04140ab9592098a054c10d178d01f616b811e80f3057426e932080bf198c275405d85ee296452d89ae80b701e400e82bd07f249440bf81350e1243a43e380eb1226091412f823d054a02cc28582c90bea05049d290a9024605a4980807d029614c42c087b50d6a19b406a805b01b602ac6b5883f044a087433e8a7280b7016c7c88f8d0b3a3e3a02dc05b00ba39b478c8f7b264e0dfc14693e1102501762df805f00ba13540558f791e2a204c1bf93e080b72364469885d1ad602ac054805b1cbe53ac71840d581aa051c0968e02828f051c2278e131c2e167470a41479c1a05ec70840d58296051c06a812d9bfe167470040d5946e04b406a8e0d02f71674707412d9c12167470340d5851a04b406a81d11bc216746f140d59bea37cc6eb803101aa4fa2096c12d1bea16746f941479bee382c7088e0313d604b20a0c3f9057a244c03c85f521d2009415280b30466284c4cd85310cc20fe411b9337197501e61fc80b3057a01e4920413586be060c850407987f2263c85a82bd122643a415280b300f217d411984af0382126c25a40ed96ea17dc11686350c262db2040c23b04720202062c587241d01d60b7921080833214007c79b24d6003c545890f0f6a1d9c3b484ab018a0154496804f008201d467181410e9a30ec31882ab122a4cd40cc81b107c2022a03ad26b0c0e18b43a68075011732946248b9b16464f34608407582d604d48d5404f845a0152020c055045a003c48787670f3603bc5f68a8b0f6a031402a84ab125a01042d984a902fa1dfc3b4872f011605043a68c3b0c62136c48e804f0bc619fc99a80ed09fa00040d1807481db30ec3a69335123a19fc07681a31869050600787b500aa05ac3cd890f0ece12ac2c285790b0e25b44ae8f73067903b63a68c3b123a013c99a8c770c062c42045c00f121e03bc3cd8bed15161ed406280550ece12ac496804119c642a40be85b30e5e2c6461e84110116326c07681b90c06412463d40ed82f60d8403f8127125d022e20885e50c0209340dc8395177d01063b384ab0c0e183c309862d0e9a247433f800100822c6463d8c9b187a329c2f2858d082253da020c76709561d3448e867f0bf6010461a8147033d01063a687670956247433f85fb0ed21cbc03a85e50ece12ac3a6891d0cfe13242fd877f0932068c020818c80eb2dd457c8c4117ca0aa43c7825b17ae22141094055818a003c5458bed12a203b42fd86070c2601d40a0863b0e9a178c19f8055184e288c61a8c3d15f20bfc50f87190b6241c45f288e311c20a5405f88c901720e2442d4055801e1ed43cd890f0ece12ac93581410c7601541df874d067e03b43098a8b0bc601d430385fb12a203143bf8bed01de022c19d84db0e5e19fc27580010952068c58c8c9b194e10443c78212834712640a3819f11f60634471803f0cf22ad20cfcb110706327a0a3c93f127644ac86488fb028e2e32045d26b22861dfc24884a7094a137c264867f003e008c32e8001227e443c9ae85112652290c0c68b11193631dc5c68c9f08221bc427787191dc204743508f99127e0864895808b213a204c3468db2831b13c42c688fb21fa238c47087fd116223244a085a702b216fc46b818d0de216c45f285170a3a037c197418d96320e0c653408b9162145c28e89070ada022c15880a50592058e79f83248283003c3da879b121e1d9c25585850b0e25b407680750c26181c4a880c515162fb40a08b1119362ee463b8b8d23ba24fc895814785d2)) (q (ReplayFast.packedGroup 6 0x4394466904b10b60b84043810127aa208441288371152205440480a5050e0b2412b8269059a15c40bbd3a10a8205dc15a90d0859b0b24143872f0652002c11b94c11f62497c7d6424196fe0904471904b1196216c326896905c24f5441488db093216342f285a509ba16fa120c6870de2179424c84f1225622c48f9851723ca0a5406f82f901120b34427824085f3126437888b109e2179428b85690c7a17e43eb870d173219645cd42e18b1a179424c885b02b2169212ec6f10bca126427889cf13a623ec2d8907117ca238c470829509ba22c4464851723ca216c06f815910060184426889904821f5c69789f70d29090612082cd04b90b5e15a835109320ba440c86c511de11049bc42c78b1a0ad41a8880707a6224c44a912b0ffa41142d185cc8577342c15d40838c02020a07ac0f5271218ea15dc7a72546162415bc16b0c750a369da82f084ff1cac8bc827f17e10a16315808e84ff461c5e985fb0bee2fa43c391bd0f2e01b45f542638ec24cba130c78122de169212fc6ed0dd63162065c34f0f0a163427886ed0f7a18fc38787932306032c3af88e10d86220c9ff904a84a340cc0e041298252234a126c7990b510916a46863a80fb18443d0807d0fc108f60c592108477072c31d4239827e3f92117c6fd254a1acc34e824a828304249ae400b80160502115c00b08410206005808080b7002c02d422780160d22046c00b0119023e005808e8183002c06040f7801603da10ec00b19bd08660058a628427002ca1b421180162ada106c00b076d0816005834283f3002c50941f7801626d20f9c00b12910766005897a8397002c49641b7801611d20d7c00b06e1015e005805682fb002c32b407b801601ea09dc00b027505ee00584f682cf002c41140ff801626ea075c00b136d039600589b0810b002c4d4406f80162692035c00b00dd01a6005899a80cf002c4cb40658016264202ac00b13110126005867a808f002c4c2404580162602021c00b12d9009e005891c8033002c4aa40158016009a009c9530017004c53b81f70015004e02480450b6a002c11b80190016005400986130c0e059c0c8803387ea475200cc0eb0c2600643148043008a078c0058067009200540228525024611840df40198016084c4bf400b803203ac005817d0e49002e2fb94b50e0a1be4005862d00c9002e00580eb00ce00540099353024602640de4017a95a06c493e400b8016005c0fc8a0c802f002c00b80eb0c5a011c0198a1c808f01545064033942a006200bc00b002e178c0b7801901d6019c00a8069006618b49a991bd010a26cc4c58a1701ca27bc1f7863d0de628241a8871914ae13bc9a08a048067005c2f180328017005c2f1800b0066011a032c06500d606da023c1af0017002c3098a770016080c4a794b48017005c2f18019008e1044005818b0c0e29dc9a991bd13e626e44c9855714d101f636594b48017019c032806900d6002c00b85e301d618b404280190fd601f2042c06700ca00541fd935321c22af2023c17b0031005e00c8017008e03fc042860d02f71fac4bc94b712fd0216023806700ca01a4035808500160c8c4bf408581fe03ac00b862d0c26021400c40ff808e005c4af86131419011e00b80eb0c5a006402380170c0e2834042c7eb14de52dc03e4047838e005c0338065002a010c022806900d6002c0238a5f07ae021407f889f042103fe00c87d501d6286450e8579017b003c313408580321fac01b807d94ee015456040478c5203aa00bc085002e011402485b5008a010c0ec85f714ed005e04281c7003201240228197032a064c0cc85b5002e18041028a650ace26f453b4017808e005c02280691f9a3d348028e1f1dea01f47e38a7725ee1f3a042c049008a072c10b81930332086404281f3041902160248043008a05ec77390171e86403c747808501a603fc0a68543247202f210cc1cb032e0064116895f081e102c4ab933712b508362da896a839718d42fb81af809201142da8a768067072c0754019803206bc8fd90730fce526453b803303ef08dc1094033a96e17dc9a980eb00ca01a4035834b00664d042c440338092011c021861514f100660338015003201ac0fb8acf0bee46f49a9821313aa048c2518aad1dc626b412d94b7145626b40328069158e0d2c1958fad00663ada0fbc0eb0c5a07e453e41cb80ca01aca5694ab036f4d042b38588831b06f423281c281d706340db80eb0396286403280690bee4d4c1a58a19008e010c4e194b483970194023804300d22b0401b94b508021b2c369834b063d03ae075818d046e084c56040eb836e0864113823704261c440218045039603ac106821c839708dc1098405083a107c0fb89fd039617ec1aa906712760d04549860714ed089e11b8213159d087652e856b2336291210cc237042625fc8678a768427019c032801507fe17dc8c28211a6a62af2106c04900860adc79141cba0da279a0dbc1cb036d07de0e3806700ca010c022806900d618dc3ee81ce8397012402286110b6906de53b85f7138218ea0d7c431056e253c22a418da96e05f60078a7682cf0124022877113f1051e3cb904c81e7180c2ff8ca4813303cc05a405f981a2e5c1f78b6080bb017c0db814700be06dc0cf81cd07d206b415c805d035e1c842508a7f031a05f44d283eb0131017602f85eb00ba) (ReplayFast.packedGroup 6 0x192a030cc05237a3042027c01901de000a025c337057250a200cc0032682012c6088061058202240018cb31902006402d8b65085648440b78b23012e4e8c65888e32256157200ccbc90e2613cc32689690006021c6588727024e016c5b2825b009e31241f888f5247a1a1c43a93e5192a02fc25484b7013e00642fd8544813f15a42fa81f90c75021e5e4834f0b1a19344b4863d0f7a33dc34488a311de195402d8b6480c31f1c044858d0c9a25a4001863d0f7a10b40308cb316ca2f241a780871962157467b939a810f476464a406180064cdc90885730bea065c31d404f8bea10741fa823708f211dc19c83c300d218ea025c003009e012c5bb91851735012e0258cb30096013c62391850005012e027804b00064d0400183c70c9a25a46a58b650bea0d4428582b500c241748fb8c491646325411b86130c69018615a825b0dd60d44477885f10e2275c32a94d106f22b343478691023a028a027c04b0006013c030832b010d0186030808997364d0400140618006012c0308087a6822d92030c003009e4dac02cc44511b9013e9a08cb28097013c82b80031736016459181710812485444a87fd27a2012a02cd05700b2184c64a4059800608b42fa8634809f000c82b917b1891012e9b08c80805f0fd4151402b87ea418c8ea4003805600bc02585e5000613c482b82bd07f2013c9ef88fb0bf6412c0b790a106ae415c591822d0455013e24c88e31162459c3d28060800700ac017813507f20af482b804b0bca13c400186870c9a013c1ab90a102de061c82588e322ce320437e828123fa32ca027c04f000600ac82b868700b232046158c9480b300ac82b8cb0809f163402585e50482000c015802f07f20af482b84f10f7a1a24027805922ce018637e8cb280b31e0c31e88a5069e2f22027c02b20ae33da017c02b20ae00bc608404b80c200aa017c02b00c2013c46388ad0006012c328824104b2193c017835100560b243c184f10b1a17948f2885b05c2169428b80df06de137402c88031ad64b940528089269d016682b8acc809f00ac03090e511f601642fd940316463254116804f018218d202cd0570055012e015806100961b1c35b824100560b243c1858d0932179441c91f3108a098447b88b3119a145c17080df02521fca025c58d009600ac47791f300c1012e015806121ca000c31e87bd09e21bc486884990bca47cc4228be52806012c47b84dd1166145c06f87310a820a7a015c00304821e0c31e87bd00b216340158a4b148e2d145f186f304b60d441f782b5013e03f48a294d105be0a640518087014e04744098379100e216443a887102e644ac82e88a30cb6496424987f50c820e1408c40fd87de0d4412d858d0d0e1e0c430887310ee0dcc3c683ad22ba31aa051c2b507de0d4412d86f30b1a1e0c6d987f910262154051811b01fa0b7c430885f11d621cc43b905d06e60f4c92c817506fa046432d824309261fc208cc66f04e903f604380a681470ad41f7835104b61bcc3c1880710a205d4053409f8d161a3c6328c690bda31aa043c3ef010e13d4163402b80b2163400182410f0613c437884990bca027c12d82e9108a2f9402588f70056028c2fd88b3119a145c17086bd1a963044566835105361b1204fcb6500b22cc4120800320da1e1c59f93cd0bee52dc56b8b63045a1a2431a8b5f0bf613fa02cc059013e0f245b28059013e08dc1fa824104b61794174883911ee05bc45988cd01f9027e04f83231891027e0018241013e2d941fd82731356269c2f284990de213c43c1864d209620e44be88e311c2096426e88b11192147428b82e101be200c6b580a501120b6c3eb8380813f09043c1825b05d20fc441c884511ee23e40b780a1119a21e442d923d0232027c9088bc8813f0fec2fb81c280c3415c63540398aee004a001c003048200e45f18059864631aa01ccc6b20ae41b40bb8b44800709040018038807f09bc42e85c480071ef42c6884b0b62179421e878309e2016406f84d9213a23bc872904b11ee233442d82e10932046c043856b0ad217ec21b863d0b7e236446888d311b6244445388e91ad6181405293d703ca077c01f800311460d3c1a9836300c212c440687f114c229ec55d90e313d1018684e88f90ffe23bc375933f0596117c3f74003a13a16fc46c891110ba235c47788c50dd61cbc3ac881b00c21e54387933f05661fbc1d9800304de19da030c8f507624c8c5148237001500fe453887b0dd60b3c04f836506d64cfc3ca84b1070e203401f87f104da0182110c1bf21520a32026c60f24e900e6026824118d631a437c8039044241545a28be302ef0fdc60f404d8482427447b88cd10b6046c42588ef21ca412c04384990bca16343c182e10b6210f427880590ad213642fd80df00561bc431e87bd009a09745cf8acd04ae34bc41d817684bb427447b88cd109623bc872904b0bca16343c182e1087a13c402c84d901be00ac97288131b662b144d58039159901363de863d0b1a13c424c86f1109616c412087830bca016484e88ef11ee10f426c88cd21ca412c043885b0236013412b89450fd905de872904b09e21ef40bb425781be00ac45488150ae202942a0853d21a2203415987f68483193431e87bd16fe274c4e784f10932179437889690b1a09742fd82411096427421e805901be23bc47b84d90ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x9c45e8d0a81b300a47b983cb001e16142bc84bf060612241f240b5830a062c127800480f74cac2ef40558c7613ac0fc4007800e072c2f1863b0af20cfc025847d07fa001c839800f0bc6072c19f804b00f618d431385fb08f61014a5680ef00aa0b146378c95169a2fc43258b8480f7001c19f85e31f76012e1e0823a800f03bc2f194ad009604841de83bf00ca0984116837b022e003c397805101fe4cac3a68c3b01c648941c99229000201ec0f485e1061e06540cb818b00ba03645519311161204f476e8ed51c523b4c761853f000d01ee090804b077e178c02880ff01c60ef40328c3b0e9a52b41e5807b0852116437e849680f7012c99b85e3295a012c09083bd077e019413080ef046228e402880ff01c648a43a68327187601ec10b83ad0bf60f2c8fd8497016a1bf40e640e3809604841de83bf00ca178c02880ff0e9a0c9c3ce82110ed20a4407794ad00f609841168217075a17ec00791310262038c51c82310c4e06bc12e81cd0169038e0258121077a0efc03285e300a203fc148879d04221da413080ef295a01ec116813118764cac08b800f0e5e41240f493330bc201741d581f1032a065c8518ab915464c4406c813d1dba3b5474d8ed31d7237ac76b829501c504f62cf8f391d0e3ed47fb90031ff6053414a8c3881b303642cf8a2f1bd5036674380d91ff504a67f5859f1d9d048603d804b0f3a178ca5683cb01de003c3da81bb16ae1acc137863b0af201940909131074a406c794862703e60174551820f080504862f1826f0c7615e403d804b001e0484219848082431ed435985e304de18ec032807b01de15e407c873f0e76161c025879d0d6206eca5683cb0c1a0c6409490a902420e9c13e831509ce141c2828014825314840ea84ad12ea286c201407b8096178c31886350b0e161402182468097178c02586310c6a161c2c2807b0252176412386310b0a18d40fb802728c904a607785e3295a003c09e404b8bc6012c2bc82610466014407f87b501d746ac3a640b58626104422f889b126e1a840948c628097045c2f194ad01de003c02580b501d6182c09ec2c50bca320a075c00f0c4e52b40778d0b094e04f41f480eb00b904f668580510e4252b41e580ef027a1acc0b381f9154618ec093873f080612b40c581bc827b52b499592a502062a8c201818b0bbe519461d8523004e06f2081c16904264edc13640b58f6a1ac435981f9001e03bc02585e30c761ed439f80f9016a2f741e58103024f083c04284388207003c077804b0bc618ec2c387b50e7e03e405a8bdd0d3a492c08b925f03761c84a5683cb0e5e12b408181f303160c640de80dd2152049c5508b0a824f27fc0a88af8820710e420184cb1e66070205ac7b50d661a742f194ad0c4e28e43cb90d50496100c228404b8e42178ca5680ef001e18341168a390c7601442c280ad0f6a03e407f8451027a0824217820b02da06cc201852f009502b639094ad079602d404982af05560a84a7c831f041643ca049d1c3024e06fc0de8103015a024c2018853127102b620d80ad0a11040e0df81bd02361c8400f80252526040c04c83cf066e51cc156831e824f05fc10082030996449c201899e816b52b409380290d3a470c25f92a512ea007c05a840302fe06f2139c7bb0f221c5c8334247848e1ed2137c7b50d62091e35981f8822f1a9c3da8721022d08ee1e180650475045e16882a70cca0f2c98485f1022e0f94171824684db51942ef42698e424a9406280fe840b0814a2942618c7618e40478fc50179097634f827b03f107a631d8c3b0326178206ac22d0c2605ca05ec28523f602f4315808d0bd617dc142894d03c902f605e82850c5618a42f585f7186a17d462d808d242632ac5fd8b5307da25345c682d7193502f6142862b011a17dc05e860f01aa22f489b40d5817a183c315808d0b9603542fb85fb03d22c2c208919f0d7e1c5406a84110c5218ac0468cab050a484c2fb88bd039a40f457441e9817a183c2fa82c4817b1f54315808d0bd602f4315808d0bee17d414285fb0c260b142f18a7518de29c447d879d11c623848a388b11192322c2d88be520e2246c0f482950ada4fda06ac5f501aa0974609862b011a17dc31482850bc617ec2c685c71826307461387190ffa238c9098cab17ae2cf415a94470dea27dc936425d8c5602342fb85cb15f10356315808d0bee17d431482850bf6163460e921319562f5c59e80d516e90966839871d230e1ed415591fb050a0adc1e2425796322b7446e8ad484871a149b1868084831bf42eb8aaf0c4d08c6116880e83df497ca02874c83db0fd460340a38f8a028a0f5c4170681046e369811a813f10cc04f41e98f020b820f2ccad009e32920efc04f163507765948ba107de2d9a0e1c0490f6905e656d8aeb15a6237458b41778ec205e2096c12d1e7a3d940ee8fee825b04b47b181eb1dfd05d60f581ed1c71044683288c2821f0a2c1964035821e1da43b0811107320a842888035099a008498b4173811a18d209ac721060e1d22094c5e5193d0476397857c82371b6c1738446815307bc0544119880e112207ecfef1e6207a474240e58e221c4c64040c98fd62d02060c3310a52362a053c231045502962f283472815028e2c792770b72187c087409f8e4e0a0c81a8239064a12ec06480e48113023431d4087882e) (ReplayFast.packedGroup 6 0x17ac3038ae30c3649cc054848321e101ae0f5893a80ab04e417a405180a241e410686a92145014634c90a2808f1e64341403f90c644ac31e82b507de411432a91450d261ccc286947e807b023c31d40318c7602f431c402d8a960272014c09f047240d415f82c306b62682013c06b07bd008e57c912315e6008c5788af70932415c5688ad919d20c8c01b83ad15ce0fa44cc4023804e2bec011802715f600a421a8ae080530dec87f8254804f4d0407781b4804b00043da40238c222bca00fd1110871006e18d92f90639005e0fa8b0a8007000c6304001804600043ce802c8003008c00f802902d608d407f822d002e0eb43d791470ed200b41de80650e9a0c9c000819903622ebc134825715d90006014816b046a03fc011802d077a019461d874d008613248a38027045a005c0e5801b000e03bc007872f0c6200040718627007a01ec0c59333004a463c0ca819700ba099c5518ffd01be3a249888b48804700a40b5823501fe08a431682590e99007e01688bd005205ac11a80ff005a0ef403282910e9a1e743d78769129a010c013822d002e072c00380ef001e00f400f8023284249ec0188309195601440988403007e02f40cc812c807f3fb479d81e71d1100c601683bd129a003c077802902d608d407f80270086019401e802504ce08b4011927b003e508461d84c906f6005c0e5801b000e28dc01885eb00f6062c0ca819700ba401c76c8ffd1ffe3f2c70b8fb702b20a3c11f803e806300a40b5823501fe0ef40328c3b0e9a009c11680170396003c313812f0c6206640d88030807b131ca124031879600c418784970dfa014479e8e8b03b63d92016c027005205ac11a80ff265608b40e5801b000e03bc00791ab05b21d34a3282d10c5e18b4a0285d9025e409477a85a12059009e014816b046a03fc11681cb01de003c2bc84690e9a30ec013802d290e13ac185830f094a008c93d8046805b00a41168017001e2c2c01481cb02d608d407f85790e9a0a440d7822d001e00f4912921d073200b42ad801700a249ec1ad813108064cac1558a07209241ec00d81f512cd011e0188d0a807b00f4014816b046a03fc2bc874d0556281c023803d005205ac11a80ff0af21d341558a07035e005c0e5801b000e02f42ad80551546065c0f08459085246aa02ac01702d601461f491ab266e0732023c047005215e40b5823501fe0a4461d874d20f608b40e5801b10d609e40cc81b106160c3c096803107c606e452a8119087e2ea2023c02902d608d407f932b209241ec00b800f03e900f6014822d002e003c58540318f3a1ebc3b483aa805b058c013402984c2161c2c28043011e03bc00d80290d661cec39f869d295a08ac0098579079600b40de84ad007a15e40078031045e189a018c3cb17ba049a016c2610b0e161402180ef00521eb439d873f0f5608ac2bc83cb001e11b4089802d0062064408a80b5099900c60c586272262057c8aa8264805b098407785870b0a010c04780290d661a742bc94ad0456004c1e5803c805309842c38585008608ac04794ad002615e400d83cb01de00a415580d9005a00c401ec60d012500c61308743011e03bc39e800f295a08ac2c392a512ea100c0c583d91cee4532016c01b04c2161c2c28043011e00a439e8743079603bc17784ad037900a613085870b0a010c115808f0036003c0148f35005a081c93c402d800e519400083cb01de055401680311f4a16847d081ef0dee04d2018c00701de00c47a5902f1fbe3db422e829901c24c0c02880908063001c07780311e123dbc7b0845d007a137414c9442806304042d080311e9e3f840708d8e806313740188f2d131a20d2018c29901c201447a2845d260500b67788eb31dee3b1c7508ea909ba117414c80e1260500a6a7c801b04c2161c2c28043011e000402a80468003001c077802d0062000477593110051015613085870b0a010c115800f02ca00344ae90f2808f023c0038155008e40bc7a78fa91dee3a547f081d1150a1174111883d105617ca023c08f000e011c14c8295051e3ebc1cd8fc8808f001c047807902aa08ac13080ef001e1cbc0238a8500a20154262866d120a1374048c4d7204101e601e8a3280ab023c542815514822aac404884301763f6a028c72f262207bc520864d15961a5a023c1551f4a197c7c28e6f09ba035c991401b800e0f2c077800f02d2014413085870b0a15e40bd80650086084c4ae932b050e0a9c047822b020a53e47b982d1295a1314000810302464edc0f7801b008e015431382f101221c7410283a901ba01e410a8b18808f05a402882610b0e1614077817b2656010c0478103001e08ac0238579015902468178f4f204e3ea474a8fe109aa0342028c19301de069c85481cb02d2001c39780170356014411681a901fe03ac3d7914726ba1da42de80230036129402a8baf04d2073479d803d1f6e401c7ff8e171fe63a240a980d30121015602880cf0af221ac2ad874d05560152075c1690356014407f932b035208b400b81cb0f3a045c07540df9f6e3ff48038fff1e76385c06f8571052a044208bc7710326072c3cb8baf02d203fc003800f0b0a15e43168065020604bc29581cd200901e6505811700f238747a38fc31fba280c7b5411789a24c840a7815d1e4e37d47908e431e5619c4169823f08ba09c2071c0d90c76)) (q (ReplayFast.packedGroup 6 0x32ca098c003188904be0018b64825b000c6064129800631da093c003194904860018ca0823f000c61a4119800632ba08bc003080504560018b9a8227000c56e411180062e12084c003171904160018b748207000c62641018006319a07dc00315fd03ce0018c5a81db000c5d640eb80062df2071c00317c103860018b4281bf000c5a940dd80062d3206cc003168d035e0018ad4819b000c59740c980062d82063c003193502d60018b18815b000c63d40918006322a043c003180501fe03f80872016167c76f40878b421674773407f960e404a03ec003164501ce0948fec80e300240e2406d9e6a07c431d4063877652ec20f8262809b013486c84bd0c1e063a030c27d06b1016630385eb00f24dcc2c790490f522b8c2d98631044e138403b81f902e500de95a825b0de61e0c15a83ef06a2224c448912b10c621cc822914529a201c41bc84d7052e223200fc4910125000e2fb94ab0d96000c3c38797018e52b403e907b13824d04891935f0f8200c40a38bc109d20aec8d880b50726090c245868480331c640564003a682007c8918019000600dc0308059296e1fac62e4061a6820c3202cc323006e007c9a080192246000c9a09057296e0b14545868701920fdc5ef4037a2464d0400f8019000641b45b58c1920ae52dc19182c516662f2c06a8557082e008a00cd123003e41b400c805916e2415c01b94b70646240c1f48bd1056a0d449a78171004603546144059803e448c836801900b20c8c24c86f1003e1794278878720da018401180ed00c617ec03688af0a2e15a4116863880db16343de88eb119242748f9885b0d0e0d9c2aa878d0f5d018e2c687870f7a23ec0368be511c21e343ce825b002221dc06c40618f0218f42c687bd0c0223ec0368be511c21ff43c687990f3a23244a0890d14aa216c350836716e501660278c3e8033007c891801900b2013c5c985f706464f3403040598032007c89184110c0223ec47387fd222e25043f586a1064601643f4916280b31e1c57487990bda01b4600403f82e200fa00cc5f700b2007c89194ad00c601cc00c8c8c80e71fac891944b26760fa4a558707295a01cc5c14063a6760fa4a558707295a007c89181df06461fac03f8ada80b3007c891800f151633a42fb868703ee17ec30985b103be1fac58b403f8c02458c88d91b8803f415c83685f7295a007c02c9123064600fc043806316262e3c5aa8bfd013a328a043cb0f01ae2e22031c5f7007e0c8c82b94ad003e448c3f58b5101be2fe201fc32320ae17dca56801f00b2448c61b8c3116de008c5e78b37186651044499341007e305a00fc21f00c6016400f80910c0e021a048c5dd032e24ca043c5e9010e065c99d4087819a0b14998912320ae038483685e9279e177406e85fb07d202443f5802318422f340438b34812303ec039cc8917de0b5c5a5401fa0da007c039803080ff2b4c58b82d715d501ce2f493cf01c606f406e8d01019a415c291859b1a0e13a43e487ae803f41b4018912300b217a403180cd20ae0384836933101c603ac30486070ba6040407981fd0f82501479a8ced00ee1fac3c394ab00461b2c369807f00e61cd400f407f816a10e200fc09109d21ad400f8cd280ef01fc03b858882030b142fd8031280a024c07d845d08b605e40808b2d18021264764825b2506303c7d641019696021c2218c7881f7008c59d8bd5010e3092079d48d011103ae2f4863481c7038c2ee819d1265038e2f480cd0f82182412293b7024634043c3810881c341b407085e929561b4485d8b6c81c317a4a5694ab0da242ec3f58b82819b17a48c84063a0da17a402c80cd24e630bc2f480cd01ba0fa493980632246415c9988c8d169e49cc5f982d7170d03763e794510fa103362f4933b07d203340b7806320ae17a4998906d295a038406e8ad715de0b5c56f40e196ee2f6459f8c4706a20ad401f92d681bb17a4a5586d121760fa49988bf30bd252b4066816f00c6102407082d7056a2edc06e8801173103862f494ab0da242ec82b8b4e81bb17a4a5586d12176096c5c340cd8bd2448ca5586d121763232031d12300c64d04630406380c64d045bf4063a0da018c9a08c1e80c74cc483685e900c652b49a08c691602047c9b58be280c7415c9a08b4480b30604031944b17fa41b461b9123193a415c5aa8b8f296e328c9b5832b00b1018ea2580dd00c641b4076406381ba060411685f720ae448c070835100c641b46188b3718460ad41f7947d0c2e30cc8d08c17007e224c1e680cd07a503868368bce80c741b438c80dd030217dc82b87bb224630c459b82b507de52b49a08c33182e13bc03140dd81ba52dc891818120ae12e406fc40b0fd632642ab8b8a81bb52dc0c08cd081b3415c5934093812603ec7cf859f1d59035e06b8bf501b20cac06e40d981b20376a5b8c9881b310249a08c5904be035c92c87eb11263274479907b1782157c63940d7a0ae240a069c2371f8a023a068c0d101e631dc27e8c8081a32c441ee8b22819f18ac04640bb817a507c14240b58f3a052a056c2b509e61eec92c875b222e24ec36440a9846e05ca04fc5690079018e31e86ef00c6211c39a88eb0ca90276204936a812703ec2ce85a31d61024667080912046168c77940918b3e024203cc90b245a003c03c407b80f648b2048c59d1ddd01ee397890b00f3) (ReplayFast.packedGroup 6 0x24f445f912b017e21fc2a284a901460eb41c580c3824a076c2dc858b11bd028e0a881850f361ed43d991ed0d0e1e2406486550299020602f812102a202040a585fd22f204d2040c05f0242020409a860102be03540a840818c42054202fc05902a1011611f808880770f0c0028237232e011431d87690ee24aaa002c4250102118c11b8005038a0cfc046400581020cfc2318237000a02340e04005a152017c00d8463046e0c3c546803b01460a942338333083a0c44182934d0b861f142ea800509a6082c3da403b846e119c02f801b08c642a41878d09052600ec040843b01862a040ad82250ade2104293888703a20ed41bf83091cf1030e11b846700be006c23190a9061e34247888463046e10ec184821b1eed028e7b88e7303a23c7a040c30f00be0cfc00d846308ce08dc20e8089011a070c040816d0336090a040c463046e05840df810d28462e9420f81fa80bf0ccc040833f083a017c388801b08ce08dc05182230bd60c44182841f011218d40ee81c3124a17ec3049067291a24fc82788f3000a1ba419f8467046e0c9c06180888147020419f841d00be1c4400d8601014606ac20f8227040201ac83340b58c1e05ca051c33f00be028c20f81dc81471804388833f08ce101411b8327069e419c49f893b011223cc44785690f6a1a1c39c86b70dde24ac06640918dfe0242040c427083a082203ed32d07761da4a77407b82aa48440bc40798f3a05dc1d094ef072d01ce3c481e4808f06bc06e83ef0221010607f8024806700cc1084035832e064c0394033801e0752015cc511f2211747e9401b848a01f401581670c7e1e3c01a840503aa1e6c089801b0f6a06ec3d986870efe1e2405a803302d60d4420a81b11f8a48ec0af826b218223f44769381213a03ec0d44033803600d420281ec803700d4202802b048a01f41dd81b1082a05ac160801b006643d200dc3bb006a091403e81b1082a05ac11d81d5080a00ac00d8033a5260fd4948401b80660b041e183c107761e6c3b4877b06ba1ebc2dc84e312b246c402285ad1402006c17580e9028a108c9f8403580822b0c0d887b502260d3c1d6824500fa00ac0b3878f046e08ac2fd86a1127a21fc1c5812503aa01043cd87af0f1202d499580350056059c122807d0cba36f427086892992057a020c0350d6213a40204035805600d40d88fc523320eeca5d8ac302d6044c3c480b52282155c06b83fd28c500d601a81d50f6a1a1c1bd824500fa00ac0b387150f1e18fc3cd87b302261dfc1a780790fb617ec63884a9123e23f49c0804680f3091403e878f0c7e24f42818046806b0dec122807d0056059c38a878f0c7e044c1a780350d0e1eac3d681d500f224fc49e89010ce612a40518503035101e61e0824500fa00ac0b3878f010200040af4035806a1e243d7879b03a900d60ea80b52656044c1a783c1075a00ac0b3824500fa1e6c01a802502bd00d61bd878f01021a2449e925d1b7900ae122807d0f3201ec3d7932b0f6a2b0c3b183c3036200ac0b58415006a091c2c681d5008f01e40d44035836e49e4a3084b7006a011a11dc405058208ea015c07b0f3200aa123c79900f61ebc3c480b50c7a044c56181b1069e091403e87910f6a0f041d6877f0f7600449a5893d04d602047b9815e836f1e640ea80e7896e16e203dc113048a01f434e86a50d461a6c0af80b50c7a091c8cc81b10f220d3c0738081127a140c03d40e78226091c8cc81b1069e1a6c05a86a30d4a1a1c2028727036e0eb41e18013008a42dc07380e9028a11e406b83e9103506de12383f5036d091e34d80b5022605ac12383bb2976092c06b8557080a3022125c539048d03ee57180fa848f044c0b583510d3602d434e815f0d461a94122807d0f7606c43c88415010224f42aa858d00f7075403d81a881031c443ed85fb010208aa122c72b21ae0752121c9d116b634120ecc6af03f1002e0ec879b0c1e002c11691bf03f102be0578250818b48440e440a7a8b640d202bc057014d014637e83450bae0ae439092a528be0c049aa80c500a2507211fc47b0f6a1ecc27490ae84774654a5389de83a73e1479681d31fb1010611b8088800701040014239846e00f207bc7b301ee1eba118c00f01a9000e0018cb681a3000c06840178006005a0d0c003034108be001831281cb000c07241e5800607920eec00303b9089e0018b66835b000c0d6405d8006017202fc00300bd088e00183d48117000c04541c98006072210fc0031521085600182d48427000c1dc421180060a220e6c0030399083e0018a38841b000c535420b80060bb2104c0031a95081e001881e840b000c89b42038006450a100c00319dd07f60018d9c83ef000c67b41f5800630f20f9c003195907c60018b3c83df000c60e41eb80062e9a0f4c003174107860018bb883bf000c5da41d580062c2a0e5c00314e906e60018be6836b000c63741b380062e020d8c00315c906be0018bf08357000c5b441a980062c420d3c00317f506660018c82831f000c64f418580062e5a0c0c003188105fe0018bb082f3000c5e4416b80062bb20b3c003163905960018bd682c7000c613415f80062c7a0aec003192905660018c2c82ab000c6084153800632c20a8c0031921053e0018bc4829b000c654414b800631fa0a3c003189104f60018c808273000c63541358006))) (q (q (ReplayFast.packedGroup 6 0xccc0d6404d803605e4209835500b2049c0b8800b009a054c0fb939d0f0a0452026c00b00b2049c278804d18564fcc2b4868703e608bc65c40178bf6007400b406f805a0572033c8e7222e055408a8067025e08245de4067846e4782016d1790a02066428091790fce00b40058a67080a006c13f842702b2019c4739117242a0442033d4030017002c09c91790589012e11b80d3009647b2030c0cb0471002e00582c4807708dc323400b801e1f540058167046e05aa005c00f001603b43ea861302ce08dc1dd913d0081002e1bd82c5001e1fac07681ef007608dc030871101d6019ca5f893b2192223c01780e324b203841fe91ed28be0f041e1801b058a002c02c810327a203ca033c1ef046e17ec1154061801e0b1201dc03b082a038a02ec11507e204ba02ac00503c500be20e802e80771014017c23707ea11e402a9199050a0fd401d802e80ab08dc8cc822a80a704fc09d87b4803b476c11b822d0bd600741bb82550f462fdc02a401da3b608b403780210bd608d43e2801d24f62b8c00790bb00a61b4437281350c610076049806723b608dc02e809300ce476c04a822d00de0074a10801b004208dc11a85eb00f210e43ce80610c624d7402184e51545024e8ed85eb032e024c2ed4095812a182404c816b01950266a3480958c1217ac82480938ece1dbc02a407f882210340bc405581ee18c2014d1fb22f2077a006c7e71cee003411a8028805b006c0b8827f040d00368398101017600b404d81bd037e035c3e1800d0226041c07881850186025407f8030801b040405d802d013606fc30a81bd2486299c00d811b028a035c3e180f50262048416482f505e601548ab8099001a05241ce814b02ae01fc049414b841e024c22d8ec8813302ec04c4121820202ec016809b022e06fa07ac1bd05de03d407880ef088d026e01681010176006c08d8a670fbe026404d90730202299c08d802d0c2a02ec0a287c324860c3c01981c1029e045a04dd073005a299c08086150176035c04d9243061e0704083c14b022d026e0808a6702361f7c01680bb0036026600382f0805b009408087c3028a02ec31d8121149200b40a6809b020e046404c410794ce04043e18145017618ec0908a49005a053404d8191020e07142138119022d06160de82ef275500a6119802882ef05dc52f859f03ad05de4f889c882eb058c2b581ee80ff01fc76440118fd600440fa410d837e0434a1141738036490c0cd81e282db006c8eb819b039d03f690182f7285e270a03cc0fd02ea3cf40f38e8a806703a418c4023846e010200dc0330036008a019c245087600ca022c72f00f10106397804480530104014400b8e5e002a028c051005101de397807682d71cbc0b940d381a600a2003c0070051012e025802882cf1cbc0d04001800200a20b0d12d0051057e1308028804b0094014415ba90600a20a8cfc50051035639780d4829f090401440a38e5e028a044c72f011103be0778028801f003c014414d89ce00a203ec72f00f9052ea298028828b2f74014413f8e5e303a09ac72f090904c6a4d8028825b51d40144121a98600a208dd26b0051046620d8028822715d4014406580ca00a2080c229005103fe1f2802881f70f2c01440f58e8200a2074c73f0051039e39d802881af1c7401440cf8d6600a2066c6b10051032e2bc8028819317f446f407f88ae01fa05ac00f016900b62ea802c811b003c04640c38dc6046a05dc0bb019d03060e38220814f179406540a381ea0d2a040c1c7051901fe0ad80c080fb11ac17240578c26015a03cc7c5046e01161dd879d083e01e4141804480bf002401ac47d000a301a014c0a30102017c090815122f204d40c28029023218fc3c7807d0d4224f401a9199144204b201ac035026205448bc8135005204643c782150146061402f812101aa057c03f8429025900d6098815122f204d401481190f1e08540c2805f024203540af8035025a01fe1f58896806b05448bc8135010200a408c807d0d4224fc895878f042a028c0c287a906f6017c09087c706ae4f74064919f07e204042fa807f18860ef41df80690c7600d4908407f830a02040a890a900fe43bc24885ab208a1e2c0a6407d82a245e409a80a300fa04c420880d502bd01f62028151233201f4096813f082e057a014c15122f2028c053840500520eec60494ba805304d40a88131081600a406640a780be0484051815121c6052c2799179026a1c6404080a70eae03540af80a9011215a406184a90a8a22e486485cf02e2033604b812c818740d405140a98f5208cc11a821926561ed402184b701ce0e6434140a781460544871814b00be04848bc8135231624fc05f84f30e32020405480890ad2029a054c0a3046608d410c92328147017c0908151029e45e409a8791014604c420780a9030a030c0a5918b127a21fca78826b046608d406681190e4e0872066c34f0f22017c090863f0a05030e0c280a902a245e409a879b029e020402f81210c1e0354119815f219612f408c82150b1a18fc13940a982a245e409a814f014604c420787910f36020402f8121016a05cc044814b0c2615a438c84f32316057c45f893f127a02fc43f85450952030c90681848147053c0a89179026a1e443cd808100be04840c2834f0152183c309814b02be08dc11c871909e6477420c8569127e) (ReplayFast.packedGroup 6 0x15dc00980550069008600182370072002400a801b0c021c4405a817f0372419c1aa806a801314ec00a85c1000608dc004807502d500260018237002a006c3cd80210072002401a87b3227a0fa43c4801f02e22a7c8b140098072008400a801b00060eec00483e9007e06ac04181e88013000c1e1823701120f04034800b0072005400d83bb04260084046853b0c0203040b7800929c207144568060807300bc0014021800600bc001823701121e6c00a801b0bca002c2c1857f002600d43d9913d07d21e2454a801f8b1a000c11b80150036180438881ab010e18f4139804103d10066001823700ea18d200ac01500060eec7dd87b500c601b40998048802b000c017801500ae527c0ef8111036a06bc06e8047082a1bbc00c40178f22077a008c3fd00dd00161fe85e3002e08dc0e080b1000a056c8f680390111001600b83fd0bc608dc0e080b1037e00ec092949f0036014c921816d000a01d4003879b021601342dc84e11a8d001600b83fd0bc608dc0df803b0382527c00880050162014c8f6816900a2048c432863b004214b403b811d02f602aa00bc3fd28be014c00585e5046e005c01d81e1003e02d40cc401f80a6002c00385e500fa006c03f812923ba007c49f401780a6002c2f2805f00361f1404a8059003a005c03985d5082e046403d81b5003e24fc0228042803f014c005823706660ff42f188b1017e062405b81d101fa02840cd801f0a31017e0d38059035d014e05983fd0bc608dc9d2805f038100360068052802f003400b407f801a034203ec00d045d01ee00680e4809f00340274079801a07ca03ac00d0c4d01ce006815c80cf003409340618142330202dc7110085003602d800c80bb475c086405ba0e6000a02ac00307ea0fa43888897035d013600180550d9d010ea5f81de806f1c44001843b112e458c10281cb022200dc048402982a20182013c0cd004900460e081bf23ae05ca001c0110fd6009c001850100b60134014837b0f2e52648af8011009a010a02dc04d00520deca4c81ae8087006c0cc81b500860442001c027035a04540aa802d00b60174008804d003605bc06d889310c617d4001812f022e0cac04e82b503e60b743ec87010f12028412981c50cce0024018813b08a1000e0aa802d009a006c0089361027a010c03a800280bb05bc026801b0022065c0ca819300ba04bc9b0813d0086000c0d1801c80bb085c06d889310c61024195809d056a07fc0f987d906da1c043c4849d04a63b144f181f880b7009c01685f5022a05541a881ad009a006c008805b025e045c1958375013a0ad444981f30f121274431870105ba1f64050825303820764333405b804e00b42fa8155022a013400d801126c204f40218003003a4fec827862d0ece1dbc2cb820d024605a43d94043a98a496a013ce77022a013400d8011004e01fc0bc83af00b6002c03a800300e6079402180a72392054a02dce770022016c097805d004e1bbc195806700eb01640ae4067822a05e41a787850022080c001807303ca1634380849d00ce07e402191330d0e1a6c0a9870f2306246404f873880871e6c0ae4027802239dc02d805d0f3a04543c28027047a080c001807303ca1634380849d00ce07e43d980310b06010a013c37b1cee0f1c01381e5031601ea013c04d0f12009c1ab879d0f8e1e2c3c480111cee016c097832b045e01d448794ef055e1ab49d8814103f202340518fda80eb016c73b8011025e0cac99b87890f3a1f1c026801b072e48441ab879d0f8e1e2c0c18487091a092436583d7032e06943a78a5f00fa074a02dc3f9266e016c73b8085022a00440bc83af009a006c03f800b00060794053824d02a501b6116808880cf228435786ff0f623cdc0a9878d0f3a094c31f910102f1014e0fe815c809b1f9c00887eb009900460088158802b08b4033401180f2051c0088059023e180404940118126005404581f10dde01e40a3871100220164029811f02ca04140e6889700321e3c0b190e30301014e00881c7002a01e40a380530ffa250435080970301014e02c811f002223ec005806d00a6058a036c5f529d1014e03a93a2802307ac082834f00b2047c03c81470e22419c49e879101161eec2c687850022478c14e8180802b1014045879b00f2051c118801b043e072404c87c706ae060c0c391e9232e0b040ce819702d602d4018806d00a60c6c0bb93850642144413b85ab0b5e04dc00a86d90f6a1e2c034925f091d0266062821e8117022c049c2310035022e0458059023d022e0e38079028e17042c6808b01661c242fa936100b6058c0b2821f02e24f4432180c911ce07ac3c791170302458c054933d07d202ba045c079028e1804388800b11f61ff44a0906703d6022c871818105521a840b2840526d1022e03c81470c021c4400588fb0ffa250483381eb11c623cc48080bf11621bb42e0820f0b1a0b240b1817501721e9423f8189014a410424884a903ea04ac81a89ed102e0604343886f1252043c39c4079a2f20562037c33301f9019e30b816a809b03540ae402d805a0134118815c809b00b40aa800b003601bc02c812702e20134a01808b083e019a026c02d00de016400d815502f2013409e80d1001615ac016815508260d5409386ed045e1634a0181432082251c47183e901420ac415a88b1025e246c0f9870305fa)) (q (ReplayFast.packedGroup 4 0x2a6a008c003004e033c0fc80ef000e00042f5802b001703e40af40098006003c0ac4005800a000c0658027019e07e401840058052000e0028073000a0164033804f000a01cc0028039005a17d40018079093a1e243cd817d0f6500160018237002a0f1c00f801b082e00243e28059003a02542fd808900320d44009805b002e24fc49e893b116202fc43f888f288200841d683c3078201a400580dd036a077c0c4838b016e001466080a10021008600f801b002a00640048059003a17ec20b87c50026016c49d888f2882000c11b91ed01b9006600480590221002600a801f0036105c001823700121c440848019016a01fc01090670d4207840c783bb00761bfc06f8557018d00860048003046e006405a81290112007c00d808d002a04241a88417078e24fc49e893b116221fc447944101be0ff401d91ed00ba07841d683c307821e441c58069000a002c6608081014201c200fc00300ae067c00cc00903310056001802f0012017a009c02300050026001803900260eec3ce80090f6644f43c4801e8013005400d84170006004c1dd8009046e00ec00c8687004202d4a7781b301b21e2495a80ac8043005400d8003046e004c1dd803507d200ec20b837b006e037200ccac30005004e00a801b0b82000c11b808f0042006400b803d0af6) (ReplayFast.packedGroup 2 0x180250006001411b8001001e03bc07d8151019e034c0b0804b006a002407380e900ca12b40058033000e4c740fd818c800f000c00d80d3000e08dc854819d05e1002e001812c8013000c002823702bd00160018005001200040078007004e03bc06781f900220034005802b017a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28148 : (runProg 6 (evenMask 217) (s28148,get4 s28148 0) p28148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h42 h43 h62 h64 h78 h87 h90 h108 h112 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u106 := (R u42 Z2136 42)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28148 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R Z7760 u108 108),(R u1 Z6 1)⟩,⟨Z746,Z4421,Z746,Z746⟩,⟨(R u78 Z1546 78),Z5573,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2417,(R Z6788 u108 108),Z2417,Z2417⟩⟩,⟨⟨(R u68 Z174 68),Z3577,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z958,Z4626,Z958,Z958⟩,⟨Z1680,(R Z5752 u62 62),Z1680,Z1680⟩,⟨Z2661,Z6978,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),Z3789,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,Z5001,Z1128,Z1128⟩,⟨(R u117 Z1911 117),Z6146,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2785 117),Z7179,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4118,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1352,(R (R Z5371 u62 62) u90 90),Z1352,Z1352⟩,⟨(R u112 Z2070 112),Z6438,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7425,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R Z7808 u108 108),(R u65 Z31 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z4462 u62 62),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1585,(R Z5599 u43 43),Z1585,Z1585⟩,⟨Z2444,Z6884,Z2444,Z2444⟩⟩,⟨⟨Z228,Z3620,Z228,Z228⟩,⟨(R u68 Z1004 68),Z4678,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,(R Z5833 u62 62),Z1761,Z1761⟩,⟨Z2699,Z7049,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z467 78),Z3835,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u87 Z1179 87),Z5053,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1951,Z6218,Z1951,Z1951⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7210 u108 108),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4174,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1388,(R Z5429 u62 62),Z1388,Z1388⟩,⟨(R u42 Z2151 42),(R Z6550 u108 108),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3037 121),Z7464,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3471,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z817 1),(R Z4505 u62 62),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1611,(R Z5645 u62 62),Z1611,Z1611⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6911,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z306 u23 23),Z3689,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4716 u62 62),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1814,Z5978,Z1814,Z1814⟩,⟨(R u53 Z2731 53),Z7093,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z540,Z3885,Z540,Z540⟩,⟨(R u87 Z1218 87),Z5134,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1985,Z6310,Z1985,Z1985⟩,⟨Z2898,Z7259,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z702 78),(R Z4293 u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u124 Z1438 124),Z5499,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2295,Z6622,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7544,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3530,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z903,Z4551,Z903,Z903⟩,⟨Z1633,Z5697,Z1633,Z1633⟩,⟨Z2602,Z6934,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z351 4),Z3737,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1102,Z4953,Z1102,Z1102⟩,⟨(R u68 Z1851 68),Z6070,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z7138,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4074,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1282 u90 90),(R Z5188 u62 62),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2026,Z6354,Z2026,Z2026⟩,⟨(R u121 Z2930 121),Z7339,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z719,(R Z4361 u62 62),Z719,Z719⟩,⟨Z1496,(R Z5530 u62 62),Z1496,Z1496⟩,⟨Z2347,Z6723,Z2347,Z2347⟩,⟨(R Z3258 u128 128),Z7683,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R Z7771 u108 108),(R u1 Z18 1)⟩,⟨Z750,Z4428,Z750,Z750⟩,⟨Z1556,(R Z5579 u62 62),Z1556,Z1556⟩,⟨(R u112 Z2429 112),(R Z6813 u108 108),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3585,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u4 Z973 4),Z4632,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),(R Z5803 u43 43),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6997,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z3801,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1160 87),(R Z5023 u43 43),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1919,Z6162,Z1919,Z1919⟩,⟨(R u117 Z2789 117),Z7184,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4138,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1363,(R Z5391 u90 90),Z1363,Z1363⟩,⟨Z2079,(R Z6474 u108 108),Z2079,Z2079⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7434,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R Z7823 u108 108),Z35⟩,⟨(R u78 Z786 78),Z4467,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u87 Z1590 87),(R Z5619 u43 43),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u112 Z2482 112),Z6891,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z251,Z3647,Z251,Z251⟩,⟨(R u68 Z1012 68),Z4689,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,(R Z5858 u62 62),Z1765,Z1765⟩,⟨Z2704,Z7064,Z2704,Z2704⟩⟩,⟨⟨(R Z515 u43 43),Z3841,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1195,(R Z5100 u62 62),Z1195,Z1195⟩,⟨Z1962,Z6248,Z1962,Z1962⟩,⟨(R u117 Z2846 117),Z7229,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4186,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1392,Z5442,Z1392,Z1392⟩,⟨(R u42 Z2162 42),Z6570,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z3041 121),Z7484,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3481,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z845 65),Z4510,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1615 64),(R Z5652 u62 62),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6917,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u87 Z321 87),Z3710,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1076,(R Z4729 u62 62),Z1076,Z1076⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z7120,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z545,Z3922,Z545,Z545⟩,⟨Z1228,(R Z5159 u43 43),Z1228,Z1228⟩,⟨Z2004,Z6318,Z2004,Z2004⟩,⟨(R Z2907 u128 128),Z7274,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z706,(R (R Z4306 u62 62) u90 90),Z706,Z706⟩,⟨Z1450,(R Z5508 u62 62),Z1450,Z1450⟩,⟨Z2318,Z6658,Z2318,Z2318⟩,⟨Z3202,Z7574,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3546,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z916 u90 90),(R Z4600 u43 43),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1638,Z5704,Z1638,Z1638⟩,⟨Z2610,Z6938,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z365 68),Z3750,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1113,Z4974,Z1113,Z1113⟩,⟨(R u68 Z1863 68),Z6102,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z7142,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z586 68),(R Z4086 u43 43),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1299,(R (R Z5338 u62 62) u90 90),Z1299,Z1299⟩,⟨Z2030,Z6366,Z2030,Z2030⟩,⟨(R u121 Z2934 121),Z7366,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z723,Z4367,Z723,Z723⟩,⟨Z1500,(R Z5551 u43 43),Z1500,Z1500⟩,⟨(R u112 Z2377 112),Z6734,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3263,Z7733,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7784,(R u65 Z23 65)⟩,⟨Z754,Z4438,Z754,Z754⟩,⟨Z1563,(R Z5586 u62 62),Z1563,Z1563⟩,⟨(R u112 Z2433 112),Z6835,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3593,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z982 4),(R Z4642 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,(R (R Z5812 u43 43) u62 62),Z1712,Z1712⟩,⟨Z2679,Z7012,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z428 65),Z3808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1164 87),(R Z5034 u62 62),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z7192,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z651,(R Z4154 u43 43),Z651,Z651⟩,⟨Z1370,(R (R Z5406 u62 62) u90 90),Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z6482,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),Z7440,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 Z794 112),(R Z4480 u43 43),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u87 Z1594 87),Z5626,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z6902,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u78 Z268 78),Z3675,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1023,(R Z4701 u62 62),Z1023,Z1023⟩,⟨(R Z1790 u43 43),(R Z5868 u62 62),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u124 Z2709 124),(R Z7077 u108 108),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z523,Z3866,Z523,Z523⟩,⟨Z1208,Z5114,Z1208,Z1208⟩,⟨Z1972,Z6262,Z1972,Z1972⟩,⟨Z2865,Z7248,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z694 78),(R Z4262 u90 90),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1396,(R Z5462 u62 62),Z1396,Z1396⟩,⟨Z2234,Z6586,Z2234,Z2234⟩,⟨(R (R u124 Z3100 124) u128 128),Z7510,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3493,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z859,(R Z4520 u43 43),Z859,Z859⟩,⟨(R u64 Z1619 64),(R Z5675 u43 43),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2576,Z6923,Z2576,Z2576⟩⟩,⟨⟨Z334,Z3725,Z334,Z334⟩,⟨Z1087,Z4908,Z1087,Z1087⟩,⟨(R u4 Z1828 4),(R Z6010 u108 108),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z7129,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3967 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),Z5168,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2009,(R Z6332 u108 108),Z2009,Z2009⟩,⟨(R u57 Z2914 57),Z7295,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z710,(R Z4310 u90 90),Z710,Z710⟩,⟨Z1471,Z5515,Z1471,Z1471⟩,⟨Z2332,(R Z6678 u108 108),Z2332,Z2332⟩,⟨(R Z3208 u128 128),Z7634,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3563,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z940 u23 23),(R (R Z4613 u43 43) u62 62),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1649,(R Z5724 u43 43),Z1649,Z1649⟩,⟨Z2623,Z6943,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z372 68),Z3776,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1117,Z4979,Z1117,Z1117⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z7163 u108 108),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z615,Z4098,Z615,Z615⟩,⟨Z1309,(R Z5346 u90 90),Z1309,Z1309⟩,⟨(R Z2055 u48 48),(R Z6382 u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2938 121),Z7401,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,(R Z4386 u43 43),Z733,Z733⟩,⟨Z1511,(R (R Z5557 u43 43) u62 62),Z1511,Z1511⟩,⟨(R u78 Z2384 78),Z6754,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3317,(R Z7743 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z7799,(R u65 Z27 65)⟩,⟨Z766,Z4449,Z766,Z766⟩,⟨Z1572,Z5592,Z1572,Z1572⟩,⟨(R u112 Z2437 112),Z6852,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3613,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z989 4),Z4673,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u42 Z1729 42),Z5824,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2693,Z7038,Z2693,Z2693⟩⟩,⟨⟨Z440,Z3828,Z440,Z440⟩,⟨(R u87 Z1175 87),(R Z5045 u62 62),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1947,Z6202,Z1947,Z1947⟩,⟨(R u53 Z2820 53),(R Z7197 u108 108),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4165,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1375,(R Z5414 u90 90),Z1375,Z1375⟩,⟨(R Z2131 u106 106),Z6536,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7454,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3445,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u112 Z803 112),Z4493,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1602,Z5638,Z1602,Z1602⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z6907,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩⟩,⟨⟨Z290,Z3682,Z290,Z290⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4705,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1803,Z5962,Z1803,Z1803⟩,⟨(R u53 Z2726 53),Z7085,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,⟨(R u87 Z1213 87),Z5121,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1976,Z6284,Z1976,Z1976⟩,⟨Z2882,(R Z7252 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4280 u43 43) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1426,(R Z5486 u62 62),Z1426,Z1426⟩,⟨(R Z2239 u108 108),(R Z6610 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3105,Z7531,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z879,(R Z4545 u62 62),Z879,Z879⟩,⟨(R u64 Z1624 64),Z5681,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2584,Z6928,Z2584,Z2584⟩⟩,⟨⟨(R u4 Z341 4),Z3730,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1097,(R Z4939 u90 90),Z1097,Z1097⟩,⟨(R u4 Z1836 4),Z6034,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z7133,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4066,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1276 121),(R Z5181 u62 62),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2018,Z6338,Z2018,Z2018⟩,⟨(R u57 Z2922 57),Z7299,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z714,Z4324,Z714,Z714⟩,⟨Z1481,Z5520,Z1481,Z1481⟩,⟨Z2342,Z6716,Z2342,Z2342⟩,⟨(R u64 Z3221 64),Z7656,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3570,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z950 87),(R Z4618 u43 43),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1656 u128 128),Z5739,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2639,Z6961,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z379 68),Z3783,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1124,(R Z4989 u62 62),Z1124,Z1124⟩,⟨(R u117 Z1903 117),Z6126,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),Z7173,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z621 u14 14),Z4108,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1313,(R (R Z5354 u43 43) u90 90),Z1313,Z1313⟩,⟨(R u112 Z2064 112),Z6418,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2943 121),Z7415,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z742,Z4406,Z742,Z742⟩,⟨(R u78 Z1534 78),Z5562,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2394 78),Z6771,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3327,Z7750,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R Z7761 u108 108),(R u1 Z7 1)⟩,⟨Z747,Z4422,Z747,Z747⟩,⟨(R Z1548 u90 90),(R Z5575 u62 62),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2421,Z6789,Z2421,Z2421⟩⟩,⟨⟨Z175,Z3579,Z175,Z175⟩,⟨(R u87 Z961 87),Z4628,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1689 65),(R (R Z5794 u43 43) u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z6982,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z398 1),Z3793,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1156 87),(R Z5003 u43 43),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u117 Z1913 117),(R Z6150 u108 108),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z7180,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4120,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1358,(R (R Z5386 u43 43) u90 90),Z1358,Z1358⟩,⟨(R u112 Z2071 112),Z6460,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2955 57),Z7428,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R Z7810 u108 108),(R u65 Z32 65)⟩,⟨(R Z783 u48 48),(R Z4463 u62 62),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1586,Z5600,Z1586,Z1586⟩,⟨Z2445,Z6885,Z2445,Z2445⟩⟩,⟨⟨Z244,Z3627,Z244,Z244⟩,⟨(R u68 Z1006 68),(R Z4685 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1762 u106 106),Z5834,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2700 124),Z7053,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3837,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u87 Z1180 87),(R Z5056 u62 62),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1954,Z6234,Z1954,Z1954⟩,⟨(R u117 Z2843 117),Z7217,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4181 u62 62),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1389,Z5435,Z1389,Z1389⟩,⟨(R u42 Z2154 42),Z6554,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z3038 121),(R Z7469 u108 108),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3472,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z833,(R Z4506 u62 62),Z833,Z833⟩,⟨Z1612,Z5646,Z1612,Z1612⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6912 u108 108),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z307 u23 23),Z3691,(R Z307 u23 23),(R Z307 u23 23)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4718,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z7097,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z541,Z3886,Z541,Z541⟩,⟨Z1221,(R Z5136 u62 62),Z1221,Z1221⟩,⟨Z1995,Z6312,Z1995,Z1995⟩,⟨Z2901,Z7261,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z703 78),(R Z4297 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u124 Z1439 124),(R Z5501 u62 62),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2299,(R Z6634 u108 108),Z2299,Z2299⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7547 u108 108),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3531,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z911 u90 90),(R Z4590 u43 43),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1634,(R Z5700 u62 62),Z1634,Z1634⟩,⟨Z2606,Z6935,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z352 4),Z3738,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1103,Z4962,Z1103,Z1103⟩,⟨(R u68 Z1854 68),Z6078,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z7139,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4076,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1291,Z5189,Z1291,Z1291⟩,⟨Z2027,Z6358,Z2027,Z2027⟩,⟨(R u121 Z2931 121),Z7353,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z720,(R Z4362 u62 62),Z720,Z720⟩,⟨Z1497,Z5531,Z1497,Z1497⟩,⟨Z2348,(R Z6726 u108 108),Z2348,Z2348⟩,⟨(R Z3259 u128 128),(R Z7707 u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7772,(R u65 Z20 65)⟩,⟨Z751,(R Z4434 u43 43),Z751,Z751⟩,⟨Z1557,Z5580,Z1557,Z1557⟩,⟨(R u112 Z2430 112),Z6814,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u1 Z182 1),Z3586,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u4 Z976 4),Z4633,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),(R (R Z5805 u43 43) u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6998,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1161 87),(R (R Z5027 u43 43) u62 62),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1924,Z6170,Z1924,Z1924⟩,⟨Z2805,Z7185,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z635 78),Z4140,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1364,(R Z5393 u90 90),Z1364,Z1364⟩,⟨Z2083,(R Z6476 u108 108),Z2083,Z2083⟩,⟨(R u121 Z2977 121),Z7435,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,(R Z7835 u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z787 78),Z4468,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1591,(R Z5621 u43 43),Z1591,Z1591⟩,⟨(R u112 Z2484 112),Z6892,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3651,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u68 Z1013 68),Z4690,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1787 u43 43),Z5859,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2705,Z7073,Z2705,Z2705⟩⟩,⟨⟨(R Z517 u43 43),Z3854,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1197,Z5110,Z1197,Z1197⟩,⟨Z1963,Z6254,Z1963,Z1963⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7233 u108 108),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4187,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1393,Z5450,Z1393,Z1393⟩,⟨Z2228,Z6578,Z2228,Z2228⟩,⟨(R u124 Z3087 124),Z7493,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3488,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u65 Z849 65),Z4511,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1616 64),(R Z5654 u43 43),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6920,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z322,Z3712,Z322,Z322⟩,⟨Z1079,(R Z4730 u62 62),Z1079,Z1079⟩,⟨(R u4 Z1822 4),Z5998,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z7123 u108 108),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,⟨Z1234,(R Z5161 u43 43),Z1234,Z1234⟩,⟨Z2005,Z6322,Z2005,Z2005⟩,⟨(R Z2909 u128 128),(R Z7283 u108 108),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z707,(R (R Z4307 u62 62) u90 90),Z707,Z707⟩,⟨Z1464,Z5509,Z1464,Z1464⟩,⟨Z2319,Z6662,Z2319,Z2319⟩,⟨(R Z3205 u128 128),Z7593,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3547,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z917,(R Z4602 u43 43),Z917,Z917⟩,⟨Z1643,(R Z5707 u62 62),Z1643,Z1643⟩,⟨Z2611,Z6940,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z366 68),Z3756,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1114,Z4975,Z1114,Z1114⟩,⟨(R Z1865 u108 108),Z6106,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2754 53),Z7148,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4088 u43 43),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1300,(R Z5340 u90 90),Z1300,Z1300⟩,⟨Z2033,Z6368,Z2033,Z2033⟩,⟨(R u121 Z2935 121),(R Z7378 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,Z4369,Z724,Z724⟩,⟨Z1501,(R Z5553 u43 43),Z1501,Z1501⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6738,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u64 Z3273 64),(R Z7736 u108 108),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R Z7787 u108 108),(R u65 Z24 65)⟩,⟨Z755,Z4445,Z755,Z755⟩,⟨Z1565,Z5587,Z1565,Z1565⟩,⟨(R u112 Z2434 112),Z6840,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3594,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z984 4),(R Z4644 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u42 Z1720 42),(R Z5813 u43 43),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2689,Z7031,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z430 65),Z3809,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1165 87),Z5035,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1939,Z6186,Z1939,Z1939⟩,⟨(R u53 Z2809 53),Z7193,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4156 u43 43),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1372,(R Z5407 u90 90),Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z6484,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z7441,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4482,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u87 Z1596 87),Z5628,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u112 (R Z2502 u108 108) 112),Z6904,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3677,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u53 Z1030 53),(R Z4702 u62 62),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1796,(R Z5871 u62 62),Z1796,Z1796⟩,⟨(R u124 Z2710 124),Z7078,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z525,Z3868,Z525,Z525⟩,⟨(R u87 Z1210 87),Z5115,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1973,Z6270,Z1973,Z1973⟩,⟨Z2866,Z7249,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z695 78),(R Z4264 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1405,(R Z5477 u43 43),Z1405,Z1405⟩,⟨(R Z2236 u108 108),Z6588,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7523,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3495,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z864,Z4522,Z864,Z864⟩,⟨(R u64 Z1621 64),(R Z5676 u43 43),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2581,Z6924,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z335 4),Z3726,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1088,Z4917,Z1088,Z1088⟩,⟨(R u4 Z1831 4),Z6014,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z7130,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4050,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1244 57),(R Z5170 u62 62),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2010,Z6334,Z2010,Z2010⟩,⟨(R u57 Z2919 57),Z7296,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z711,(R Z4311 u90 90),Z711,Z711⟩,⟨Z1472,Z5516,Z1472,Z1472⟩,⟨Z2334,(R Z6682 u108 108),Z2334,Z2334⟩,⟨Z3209,Z7639,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3566,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z941,(R (R Z4614 u43 43) u62 62),Z941,Z941⟩,⟨Z1653,Z5726,Z1653,Z1653⟩,⟨Z2634,Z6949,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z373 68),Z3778,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1119,(R Z4982 u43 43),Z1119,Z1119⟩,⟨(R u53 Z1885 53),Z6118,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z7165 u108 108),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨Z1310,(R Z5347 u90 90),Z1310,Z1310⟩,⟨(R u112 Z2058 112),Z6394,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2939 121),Z7403,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z734,(R Z4388 u43 43),Z734,Z734⟩,⟨Z1528,(R Z5558 u43 43),Z1528,Z1528⟩,⟨(R u112 Z2388 112),Z6756,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3319,Z7744,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,Z7801,(R u65 Z28 65)⟩,⟨(R Z779 u14 14),Z4453,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1580,Z5594,Z1580,Z1580⟩,⟨Z2438,Z6859,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z218 65),Z3614,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1744,(R Z5826 u62 62),Z1744,Z1744⟩,⟨(R u124 Z2694 124),Z7043,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u42 Z450 42),Z3829,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u87 Z1176 87),Z5046,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1948,Z6206,Z1948,Z1948⟩,⟨(R u117 Z2833 117),Z7198,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4166,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1377,(R (R Z5417 u62 62) u90 90),Z1377,Z1377⟩,⟨(R u42 Z2145 42),Z6538,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7455,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3446,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u112 Z804 112),Z4496,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1606,Z5639,Z1606,Z1606⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6908,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩⟩,⟨⟨(R Z302 u23 23),Z3683,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u117 Z1056 117),Z4707,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1805,Z5966,Z1805,Z1805⟩,⟨(R u53 Z2727 53),Z7086,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z532,Z3882,Z532,Z532⟩,⟨(R u87 Z1215 87),Z5123,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨Z2891,Z7253,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z699 78),(R Z4282 u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u124 Z1427 124),Z5494,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2240 u108 108),Z6614,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7539,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3503,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z882,(R Z4546 u62 62),Z882,Z882⟩,⟨(R u64 Z1625 64),(R Z5685 u62 62),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2585,Z6929,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z345 4),Z3732,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1098,(R Z4948 u90 90),Z1098,Z1098⟩,⟨(R u4 Z1837 4),Z6038,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z7134,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4068,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1277 121),Z5182,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2021,Z6340,Z2021,Z2021⟩,⟨(R u57 Z2927 57),Z7301,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z716,Z4349,Z716,Z716⟩,⟨Z1485,(R Z5523 u43 43),Z1485,Z1485⟩,⟨Z2344,Z6717,Z2344,Z2344⟩,⟨Z3237,Z7663,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3572,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z952,(R Z4619 u43 43),Z952,Z952⟩,⟨(R Z1657 u128 128),(R Z5741 u62 62),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2645,Z6964,Z2645,Z2645⟩⟩,⟨⟨Z384,Z3784,Z384,Z384⟩,⟨Z1125,Z4990,Z1125,Z1125⟩,⟨(R u117 Z1905 117),Z6130,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),Z7176,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4113 u62 62),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1341,(R Z5359 u90 90),Z1341,Z1341⟩,⟨(R u112 Z2065 112),Z6422,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2944 121),(R Z7418 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z743,(R Z4414 u62 62),Z743,Z743⟩,⟨(R u78 Z1536 78),(R Z5564 u62 62),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2401,Z6779,Z2401,Z2401⟩,⟨Z3331,(R Z7754 u108 108),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3352,Z7763,(R u1 Z13 1)⟩,⟨Z748,Z4424,Z748,Z748⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R (R Z2426 u43 43) u48 48),Z6798,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3581,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z967,Z4629,Z967,Z967⟩,⟨(R u65 Z1692 65),(R Z5795 u43 43),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6992,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z3799,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1157 87),(R Z5010 u62 62),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1914 117),Z6154,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),Z7181,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4128 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1359,(R (R (R Z5388 u43 43) u62 62) u90 90),Z1359,Z1359⟩,⟨(R u112 Z2073 112),Z6462,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7430,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,Z7812,(R u65 Z33 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z4464 u62 62),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u87 Z1587 87),Z5604,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨Z2446,Z6886,Z2446,Z2446⟩⟩,⟨⟨(R Z249 u14 14),Z3629,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u68 Z1008 68),(R Z4686 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1763 u106 106),(R Z5837 u62 62),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2701 124),Z7059,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,⟨(R u87 Z1181 87),(R (R Z5086 u62 62) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1957,Z6236,Z1957,Z1957⟩,⟨(R u117 Z2844 117),Z7220,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4182 u62 62),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1390,Z5439,Z1390,Z1390⟩,⟨(R u42 Z2157 42),Z6562,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z3039 121),(R Z7479 u108 108),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3473,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z840 65),(R Z4508 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1613 64),(R Z5648 u62 62),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6913,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u87 Z315 87),Z3692,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u117 Z1067 117),Z4719,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,Z5990,Z1816,Z1816⟩,⟨(R u53 Z2734 53),Z7108,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z543,Z3890,Z543,Z543⟩,⟨Z1223,Z5137,Z1223,Z1223⟩,⟨Z1998,Z6314,Z1998,Z1998⟩,⟨Z2904,Z7268,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z704 78),(R Z4298 u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1441 u90 90),(R Z5504 u62 62),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2306,Z6642,Z2306,Z2306⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7559 u108 108),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3533,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z913,(R Z4592 u43 43),Z913,Z913⟩,⟨Z1635,Z5701,Z1635,Z1635⟩,⟨Z2607,Z6936,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z353 4),Z3739,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1104,(R Z4964 u62 62),Z1104,Z1104⟩,⟨(R u68 Z1857 68),(R Z6082 u108 108),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R Z7140 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4078,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1294,(R Z5192 u62 62),Z1294,Z1294⟩,⟨Z2028,Z6362,Z2028,Z2028⟩,⟨(R u121 Z2932 121),Z7359,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z721,(R Z4363 u62 62),Z721,Z721⟩,⟨Z1498,Z5537,Z1498,Z1498⟩,⟨(R u42 Z2353 42),Z6727,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3260 u128 128),Z7708,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7773,(R u65 Z21 65)⟩,⟨Z752,(R Z4436 u43 43),Z752,Z752⟩,⟨Z1559,(R Z5582 u62 62),Z1559,Z1559⟩,⟨(R u112 Z2431 112),Z6831,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3589,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z978 4),Z4634,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1703 65),(R Z5806 u43 43),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z7003,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z424 65),Z3805,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1162 87),(R Z5028 u43 43),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1931,Z6174,Z1931,Z1931⟩,⟨Z2806,Z7190,Z2806,Z2806⟩⟩,⟨⟨Z641,Z4141,Z641,Z641⟩,⟨Z1368,(R (R Z5395 u62 62) u90 90),Z1368,Z1368⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6478,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2999,Z7436,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,(R Z7843 u108 108),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4472,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1592,(R (R Z5623 u43 43) u62 62),Z1592,Z1592⟩,⟨(R u112 Z2489 112),Z6895,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3671,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1015 68),Z4692,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,(R Z5862 u62 62),Z1788,Z1788⟩,⟨(R u124 Z2706 124),Z7074,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z518 u43 43),Z3856,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1203 u23 23),Z5111,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1966,Z6258,Z1966,Z1966⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7234,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z692 78),Z4188,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1394,(R Z5452 u62 62),Z1394,Z1394⟩,⟨Z2230,Z6580,Z2230,Z2230⟩,⟨(R u124 Z3093 124),Z7504,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3489,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u65 Z851 65),Z4512,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1617,(R Z5661 u62 62),Z1617,Z1617⟩,⟨Z2560,Z6921,Z2560,Z2560⟩⟩,⟨⟨(R u87 Z327 87),Z3713,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1082,(R Z4731 u62 62),Z1082,Z1082⟩,⟨(R u4 Z1825 4),Z6002,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z7124,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3958,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1235,(R (R Z5163 u43 43) u62 62),Z1235,Z1235⟩,⟨Z2007,Z6326,Z2007,Z2007⟩,⟨(R Z2910 u128 128),Z7287,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z708,(R (R Z4308 u62 62) u90 90),Z708,Z708⟩,⟨Z1469,(R Z5512 u43 43),Z1469,Z1469⟩,⟨Z2320,(R Z6674 u108 108),Z2320,Z2320⟩,⟨(R Z3206 u128 128),Z7627,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3548,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z919,(R Z4606 u43 43),Z919,Z919⟩,⟨Z1644,(R Z5717 u43 43),Z1644,Z1644⟩,⟨Z2613,(R Z6941 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z367 68),Z3763,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1115,(R Z4977 u62 62),Z1115,Z1115⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z7149,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z595 u108 108),Z4090,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1302,(R (R Z5343 u43 43) u90 90),Z1302,Z1302⟩,⟨Z2034,Z6370,Z2034,Z2034⟩,⟨(R u121 Z2936 121),(R Z7388 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z725,Z4370,Z725,Z725⟩,⟨Z1502,(R Z5554 u43 43),Z1502,Z1502⟩,⟨Z2382,Z6742,Z2382,Z2382⟩,⟨(R u64 (R (R (R Z3285 u48 48) u60 60) u62 62) 64),Z7737,(R u64 (R (R (R Z3285 u48 48) u60 60) u62 62) 64),(R u64 (R (R (R Z3285 u48 48) u60 60) u62 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7788 u108 108),(R u65 Z25 65)⟩,⟨Z756,Z4446,Z756,Z756⟩,⟨Z1566,(R Z5589 u43 43),Z1566,Z1566⟩,⟨(R u112 Z2435 112),(R Z6843 u108 108),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3595,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z986 4),Z4646,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u42 Z1723 42),(R (R Z5816 u43 43) u62 62),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2691 u60 60),Z7032,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1166 87),Z5042,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1942,Z6194,Z1942,Z1942⟩,⟨(R u53 Z2817 53),Z7194,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4157,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1373,(R (R Z5410 u62 62) u90 90),Z1373,Z1373⟩,⟨(R u121 Z2126 121),Z6494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3024 u43 43) u60 60),Z7444,(R (R Z3024 u43 43) u60 60),(R (R Z3024 u43 43) u60 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4484,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u87 Z1597 87),(R Z5630 u62 62),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6905,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩⟩,⟨⟨Z277,Z3679,Z277,Z277⟩,⟨(R u53 Z1032 53),(R Z4703 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1797,Z5954,Z1797,Z1797⟩,⟨Z2715,Z7082,Z2715,Z2715⟩⟩,⟨⟨Z526,Z3875,Z526,Z526⟩,⟨(R u87 Z1211 87),(R Z5118 u43 43),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1974,(R Z6274 u108 108),Z1974,Z1974⟩,⟨(R u64 Z2877 64),Z7250,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4266 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1419 u60 60),(R (R Z5479 u43 43) u62 62),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2237 u108 108),Z6602,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7526 u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3498,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z873,Z4524,Z873,Z873⟩,⟨(R u64 Z1622 64),(R (R Z5678 u43 43) u62 62),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2582,Z6925,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z339 4),Z3727,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1090,(R Z4919 u62 62),Z1090,Z1090⟩,⟨(R u4 Z1833 4),Z6018,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z7131,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4058 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1248 57),Z5171,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2012,Z6336,Z2012,Z2012⟩,⟨(R u57 Z2920 57),Z7297,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z712,(R Z4312 u90 90),Z712,Z712⟩,⟨Z1473,Z5517,Z1473,Z1473⟩,⟨Z2336,Z6690,Z2336,Z2336⟩,⟨Z3211,Z7640,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3568,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z942 u23 23),(R (R Z4615 u43 43) u62 62),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1654 u128 128),Z5727,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2635,Z6950,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z377 68),Z3780,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1122,Z4983,Z1122,Z1122⟩,⟨(R u53 Z1891 53),Z6122,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),Z7167,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z619,Z4102,Z619,Z619⟩,⟨Z1311,(R (R Z5350 u62 62) u90 90),Z1311,Z1311⟩,⟨Z2059,Z6410,Z2059,Z2059⟩,⟨(R u121 Z2940 121),Z7407,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z737,Z4390,Z737,Z737⟩,⟨(R u78 Z1529 78),Z5560,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6759 u108 108),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3321,Z7745,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3385,(R Z7803 u108 108),(R u65 Z29 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4456,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u87 Z1581 87),(R Z5596 u62 62),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2439,(R Z6864 u108 108),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z219 65),Z3616,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z999 68),Z4676,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1750,Z5827,Z1750,Z1750⟩,⟨(R u124 Z2697 124),Z7044,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u42 Z456 42),Z3830,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u87 Z1177 87),(R Z5049 u62 62),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1949,Z6210,Z1949,Z1949⟩,⟨(R u117 Z2834 117),Z7199,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4169,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1384,Z5418,Z1384,Z1384⟩,⟨(R u42 Z2147 42),Z6544,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7457,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3469,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z811,Z4497,Z811,Z811⟩,⟨Z1609,(R Z5641 u62 62),Z1609,Z1609⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6909,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z303,Z3684,Z303,Z303⟩,⟨(R u117 Z1058 117),(R Z4713 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨(R u53 Z2728 53),Z7087,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z535,Z3883,Z535,Z535⟩,⟨(R u87 Z1216 87),(R Z5125 u62 62),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1982,Z6298,Z1982,Z1982⟩,⟨Z2895,Z7254,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z700 78),(R Z4289 u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u124 Z1429 124),Z5495,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7541 u108 108),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z885,(R Z4548 u62 62),Z885,Z885⟩,⟨(R u64 Z1626 64),Z5694,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2598,Z6932,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z346 4),Z3733,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1100,(R (R Z4950 u62 62) u90 90),Z1100,Z1100⟩,⟨(R u4 Z1838 4),Z6042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z7135,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4070,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1279 121),(R Z5185 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2024,Z6342,Z2024,Z2024⟩,⟨(R u57 Z2928 57),Z7303,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z717,Z4354,Z717,Z717⟩,⟨Z1487,Z5527,Z1487,Z1487⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨Z3256,(R Z7668 u108 108),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3574,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z954 87),(R Z4620 u43 43),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1658 u128 128),(R Z5745 u62 62),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2649,Z6973,Z2649,Z2649⟩⟩,⟨⟨Z387,Z3786,Z387,Z387⟩,⟨Z1126,(R Z4993 u43 43),Z1126,Z1126⟩,⟨(R u117 Z1907 117),Z6134,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2783 117),Z7177,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4114 u62 62),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1348,(R (R Z5361 u62 62) u90 90),Z1348,Z1348⟩,⟨Z2066,Z6426,Z2066,Z2066⟩,⟨(R u121 Z2945 121),Z7423,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z744,(R Z4416 u62 62),Z744,Z744⟩,⟨(R u78 Z1540 78),Z5565,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2415,Z6781,Z2415,Z2415⟩,⟨Z3337,Z7755,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3353,Z7764,(R u1 Z17 1)⟩,⟨Z749,Z4426,Z749,Z749⟩,⟨Z1554,Z5577,Z1554,Z1554⟩,⟨(R u112 Z2428 112),Z6810,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3583,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z970,Z4630,Z970,Z970⟩,⟨(R u65 Z1694 65),(R Z5802 u43 43),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z6996 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),Z3800,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1158 87),(R Z5021 u43 43),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1917 117),Z6158,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2788 117),Z7182,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4137,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1362,(R (R Z5389 u43 43) u90 90),Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6470,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7431,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z7813,(R u65 Z34 65)⟩,⟨(R u78 Z785 78),Z4466,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u87 Z1588 87),(R Z5606 u62 62),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2453,Z6887,Z2453,Z2453⟩⟩,⟨⟨(R Z250 u14 14),Z3642,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u68 Z1010 68),(R Z4688 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1764 u106 106),(R Z5855 u62 62),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2703 124),Z7060,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z514,Z3840,Z514,Z514⟩,⟨Z1182,Z5088,Z1182,Z1182⟩,⟨Z1961,Z6246,Z1961,Z1961⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7222 u108 108),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4185,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1391,(R Z5441 u62 62),Z1391,Z1391⟩,⟨(R u42 Z2161 42),Z6564,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z3040 121),Z7483,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3477,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z843 65),Z4509,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,Z5649,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6914,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u87 Z317 87),Z3707,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u117 Z1069 117),Z4720,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7114,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z544,Z3891,Z544,Z544⟩,⟨Z1224,(R Z5146 u62 62),Z1224,Z1224⟩,⟨Z2001,Z6316,Z2001,Z2001⟩,⟨(R Z2906 u128 128),(R Z7273 u108 108),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z705,(R (R Z4305 u62 62) u90 90),Z705,Z705⟩,⟨Z1447,Z5505,Z1447,Z1447⟩,⟨Z2316,(R Z6654 u108 108),Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7561,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3534,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z914 u90 90),(R Z4598 u43 43),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1637,(R Z5703 u62 62),Z1637,Z1637⟩,⟨Z2608,Z6937,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z361 68),Z3741,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1110,Z4966,Z1110,Z1110⟩,⟨(R u68 Z1860 68),Z6086,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z7141,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4080,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1296,(R (R Z5325 u62 62) u90 90),Z1296,Z1296⟩,⟨Z2029,Z6364,Z2029,Z2029⟩,⟨(R u121 Z2933 121),Z7362,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z722,(R Z4364 u62 62),Z722,Z722⟩,⟨Z1499,(R Z5540 u62 62),Z1499,Z1499⟩,⟨(R u112 Z2376 112),Z6733,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3261 u128 128),(R Z7723 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7778,(R u65 Z22 65)⟩,⟨Z753,Z4437,Z753,Z753⟩,⟨Z1560,Z5583,Z1560,Z1560⟩,⟨(R u112 Z2432 112),(R Z6834 u108 108),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3591,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z980 4),(R Z4641 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1706,(R (R Z5809 u43 43) u62 62),Z1706,Z1706⟩,⟨Z2678,Z7005,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1163 87),Z5030,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1935,Z6178,Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z7191,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z645,Z4142,Z645,Z645⟩,⟨Z1369,(R Z5396 u90 90),Z1369,Z1369⟩,⟨(R u121 Z2121 121),Z6480,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),(R Z7439 u108 108),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,(R Z7844 u108 108),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u112 Z793 112),(R Z4478 u43 43),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u87 Z1593 87),(R Z5624 u43 43),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u112 Z2495 112),Z6901,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3674,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u68 Z1016 68),Z4693,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1789 u43 43),(R Z5864 u62 62),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u124 Z2707 124),Z7076,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z519 u43 43),Z3861,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1207 u23 23),(R Z5113 u62 62),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1971,Z6260,Z1971,Z1971⟩,⟨Z2859,Z7238,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z693 78),(R Z4261 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1395,Z5460,Z1395,Z1395⟩,⟨Z2233,(R Z6582 u108 108),Z2233,Z2233⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7508,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3491,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u65 Z854 65),(R Z4518 u43 43),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1618,(R Z5672 u43 43),Z1618,Z1618⟩,⟨Z2573,Z6922,Z2573,Z2573⟩⟩,⟨⟨Z329,Z3715,Z329,Z329⟩,⟨Z1084,(R Z4732 u62 62),Z1084,Z1084⟩,⟨(R u4 Z1827 4),Z6006,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z7128,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3966 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1239 57),(R Z5164 u43 43),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2008,(R Z6330 u108 108),Z2008,Z2008⟩,⟨(R Z2911 u128 128),Z7288,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z709,(R Z4309 u90 90),Z709,Z709⟩,⟨Z1470,Z5513,Z1470,Z1470⟩,⟨Z2321,(R Z6677 u108 108),Z2321,Z2321⟩,⟨(R Z3207 u128 128),Z7633,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z938 u23 23),(R Z4608 u43 43),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1646,(R (R Z5723 u43 43) u62 62),Z1646,Z1646⟩,⟨Z2622,Z6942,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z371 68),Z3775,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1116,Z4978,Z1116,Z1116⟩,⟨(R u53 Z1874 53),Z6112,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z7150,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z599,Z4092,Z599,Z599⟩,⟨Z1305,(R Z5344 u90 90),Z1305,Z1305⟩,⟨Z2046,Z6378,Z2046,Z2046⟩,⟨(R u121 Z2937 121),Z7393,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z732,Z4372,Z732,Z732⟩,⟨Z1505,(R Z5555 u43 43),Z1505,Z1505⟩,⟨(R u78 Z2383 78),Z6744,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u64 (R (R (R Z3287 u48 48) u60 60) u62 62) 64),Z7738,(R u64 (R (R (R Z3287 u48 48) u60 60) u62 62) 64),(R u64 (R (R (R Z3287 u48 48) u60 60) u62 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,Z7791,(R u65 Z26 65)⟩,⟨Z758,Z4448,Z758,Z758⟩,⟨Z1569,Z5590,Z1569,Z1569⟩,⟨(R u112 Z2436 112),Z6844,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3596,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z987 4),Z4648,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u42 Z1726 42),Z5823,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2692 u60 60),Z7037,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z436,Z3826,Z436,Z436⟩,⟨(R u87 Z1169 87),Z5043,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1945,Z6196,Z1945,Z1945⟩,⟨(R u53 Z2818 53),Z7196,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4158,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1374,(R (R Z5413 u62 62) u90 90),Z1374,Z1374⟩,⟨(R u121 Z2128 121),Z6502,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7450,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u112 (R u78 Z800 78) 112),Z4489,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u87 Z1599 87),Z5631,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6906,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨Z281,Z3680,Z281,Z281⟩,⟨(R u53 Z1033 53),(R Z4704 u62 62),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z7083,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z529,Z3880,Z529,Z529⟩,⟨(R u87 Z1212 87),Z5119,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1975,Z6278,Z1975,Z1975⟩,⟨(R u64 Z2879 64),Z7251,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4278 u43 43) u90 90),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1425,Z5484,Z1425,Z1425⟩,⟨(R Z2238 u108 108),Z6606,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7527,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3500,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z877,Z4529,Z877,Z877⟩,⟨Z1623,(R Z5679 u43 43),Z1623,Z1623⟩,⟨Z2583,Z6926,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z340 4),Z3729,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1093,Z4920,Z1093,Z1093⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z7132 u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4064,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1274 121),Z5179,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2016,Z6337,Z2016,Z2016⟩,⟨(R u57 Z2921 57),Z7298,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z713,Z4318,Z713,Z713⟩,⟨Z1476,(R Z5519 u62 62),Z1476,Z1476⟩,⟨Z2339,Z6714,Z2339,Z2339⟩,⟨(R u64 Z3217 64),Z7644,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3569,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z948 87),(R (R Z4616 u43 43) u62 62),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1655 u128 128),(R Z5730 u62 62),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2636,Z6951,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z378 68),Z3782,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1123,Z4985,Z1123,Z1123⟩,⟨(R u117 Z1900 117),Z6124,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2780 117),Z7168,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4106,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1312,(R Z5351 u90 90),Z1312,Z1312⟩,⟨(R u112 Z2061 112),Z6412,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2942 121),Z7413,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4405,Z739,Z739⟩,⟨Z1530,Z5561,Z1530,Z1530⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6760,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3323,(R Z7749 u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3386,Z7806,(R u65 Z30 65)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4461 u62 62),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u87 Z1584 87),Z5597,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2440,Z6878,Z2440,Z2440⟩⟩,⟨⟨Z225,Z3619,Z225,Z225⟩,⟨(R u68 Z1002 68),Z4677,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1760 u106 106),(R Z5830 u62 62),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2698,(R Z7048 u108 108),Z2698,Z2698⟩⟩,⟨⟨(R Z461 u14 14),Z3833,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1178 87),(R Z5052 u62 62),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1950,(R Z6214 u108 108),Z1950,Z1950⟩,⟨(R u117 Z2835 117),Z7205,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4173,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1385,Z5427,Z1385,Z1385⟩,⟨(R u42 Z2149 42),Z6546,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z3036 121),(R Z7463 u108 108),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3470,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u1 Z814 1),Z4498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1610 64),Z5642,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6910,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z304 u23 23),Z3686,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4714 u62 62),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1813,Z5974,Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z7088,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z538,Z3884,Z538,Z538⟩,⟨(R u87 Z1217 87),Z5126,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1984,Z6302,Z1984,Z1984⟩,⟨Z2897,Z7255,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z701 78),(R Z4290 u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u124 Z1430 124),(R Z5497 u62 62),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R (R Z2267 u43 43) u48 48) u60 60),Z6618,(R (R (R Z2267 u43 43) u48 48) u60 60),(R (R (R Z2267 u43 43) u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7542,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3527,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z897,Z4550,Z897,Z897⟩,⟨Z1627,(R Z5696 u62 62),Z1627,Z1627⟩,⟨Z2599,Z6933,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z347 4),Z3735,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1101,(R Z4951 u90 90),Z1101,Z1101⟩,⟨(R u68 Z1848 68),Z6054,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z7137,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4072,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1280 121),Z5186,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2025,Z6350,Z2025,Z2025⟩,⟨(R u57 Z2929 57),Z7304,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z718,Z4356,Z718,Z718⟩,⟨Z1495,Z5528,Z1495,Z1495⟩,⟨Z2346,Z6721,Z2346,Z2346⟩,⟨Z3257,(R Z7678 u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3575,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z956 87),Z4625,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u1 Z1663 1),(R Z5748 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6976,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z3787,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,(R Z5000 u62 62),Z1127,Z1127⟩,⟨(R u117 Z1909 117),Z6138,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z7178,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4116 u62 62),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1349,(R Z5362 u90 90),Z1349,Z1349⟩,⟨(R u112 Z2067 112),(R Z6430 u108 108),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,Z7424,Z2946,Z2946⟩⟩,⟨⟨Z745,Z4418,Z745,Z745⟩,⟨(R u78 Z1542 78),Z5572,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2416,Z6785,Z2416,Z2416⟩,⟨Z3339,(R Z7759 u108 108),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28148 ok28148)
