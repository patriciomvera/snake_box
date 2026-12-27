import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s36632 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1974497) (lf 8191237178713918963774) (lf 155653)) (node (lf 2751782949) (lf 1080976068271767559) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 9371954898024021098554) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 720658413146783756) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1646737) (lf 3440961) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 1026943869403299936) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698520779) (lf 9298239990318203011150) (lf 14698520779) (lf 14698520779)) (node (lf 131407277777063) (lf 6493992582353198022670) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3424627) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 1008900880974118956) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553310987325458780586000) (lf 9372081019704308629600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 855771900197453846) (lf 15906676941) (lf 15906676941))) (node (node (lf 221197) (lf 1080959577006932014) (lf 221197) (lf 221197)) (node (lf 9224218816401005428890) (lf 9298194936729743179822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 124805711134758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056371) (lf 1044936279357980728) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 1080977169192976462) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 1035940071327039564) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 972865489838211084) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 1080990363332509798) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1026943867054456916) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257893) (lf 8191327224318187470862) (lf 15638257893) (lf 15638257893))) (node (node (lf 5838659603) (lf 3441023) (lf 5838659603) (lf 5838659603)) (node (lf 103915996881045) (lf 9371972904725949218860) (lf 103915996881045) (lf 103915996881045)) (node (lf 8265082710607389065360) (lf 1022425976460066828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449731119) (lf 7969840199041750106134) (lf 7449731119) (lf 7449731119))) (node (node (lf 6375858191) (lf 1026919680013271092) (lf 6375858191) (lf 6375858191)) (node (lf 499757) (lf 981883680853753908) (lf 499757) (lf 499757)) (node (lf 122610245001371) (lf 1022418281489170468) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549813) (lf 999913477223727184) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 131950455947348) (lf 12550758563) (lf 12550758563)) (node (lf 8486430125394151096454) (lf 9298185946023162839116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976446263456) (lf 7305793435686459179020) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 113811198713999) (lf 3539291) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719377) (lf 7895990184446622285868) (lf 3288719377) (lf 3288719377)) (node (lf 52232104501263) (lf 8855419057754612645974) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 891800697082265620) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393367) (lf 927836090298646572) (lf 12416393367) (lf 12416393367)) (node (lf 104465954128022) (lf 8264979110216524578862) (lf 104465954128022) (lf 104465954128022)) (node (lf 5704933397) (lf 1130525561790906382) (lf 5704933397) (lf 5704933397)) (node (lf 13577312605488510992432) (lf 972865490777735194) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1351717) (lf 963872583764852794) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9371981916323250487348) (lf 1564735) (lf 1564735)) (node (lf 1024091) (lf 1022431476434206768) (lf 1024091) (lf 1024091)) (node (lf 1024123) (lf 8191201136722760400934) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598033) (lf 3375413) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 1008926169741606917) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 8412679181188222074958) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132901) (lf 6493947546356924235790) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456911) (lf 3211625) (lf 11879456911) (lf 11879456911)) (node (lf 8855234388183685070992) (lf 9371783753541599313964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439694991) (lf 9298185953719744233562) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941613) (lf 7969840197942238478356) (lf 1941613) (lf 1941613))) (node (node (lf 3959644171) (lf 1135001673158066220) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665754) (lf 1008901980485746734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 1130506870629826582) (lf 119311441748167) (lf 119311441748167)) (node (lf 16174948529) (lf 792723705108496420) (lf 16174948529) (lf 16174948529))) (node (node (lf 8412490009117514285188) (lf 1144016568389681159) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228358201) (lf 1035930175722389562) (lf 4228358201) (lf 4228358201)) (node (lf 53332690001999) (lf 1022435876628267088) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902398014) (lf 7674728336952530599984) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 7674737355146901635140) (lf 548871)) (node (lf 3288670245) (lf 1144026464464650316) (lf 3288670245) (lf 3288670245)) (node (lf 55531042086981) (lf 9372026955618059157562) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862871) (lf 720660612170072076) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7379454317793767374980) (lf 3178821) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1080987064931844192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893197963) (lf 1008923970718318676) (lf 13893197963) (lf 13893197963)) (node (lf 1071984270166999206) (lf 7010555459613533536270) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 1144008871808499756) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 9372026979807314968678) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906480301) (lf 972865490509299734) (lf 15906480301) (lf 15906480301))) (node (node (lf 499733) (lf 1144009971924451374) (lf 499733) (lf 499733)) (node (lf 4094124077) (lf 9372080992216517935150) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509769) (lf 138001327063100) (lf 123709622509769) (lf 123709622509769)) (node (lf 1126034062429536434) (lf 972880884343177276) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 1597579) (lf 3162391) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144027563976278094) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 8265105227498765598796) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288977) (lf 6936714439023520940044) (lf 6510288977) (lf 6510288977))) (node (node (lf 95117487743115) (lf 3375445) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 1135039056419192944) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1144037459110920276) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 8191029990041315360788) (lf 15638241481) (lf 15638241481))) (node (node (lf 14429659287) (lf 126452763508743) (lf 14429659287) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 9372026947921477763116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609772716176) (lf 1044959917515800588) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194287) (lf 8191246163922941165590) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805772432) (lf 1135006070465789957) (lf 10805772432) (lf 10805772432)) (node (lf 68723570810925) (lf 1135006070466052148) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126021967331803290) (lf 1044959919126413348) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 7986798679) (lf 6936768495413189017636) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 139646903238740) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9371981929517390020684) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 5534689832924518449166) (lf 1876195) (lf 1876195))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 9371729710346070769708) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644899552838074382) (lf 9298167937122211463254) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 1044923084413141012) (lf 1941707) (lf 1941707))) (node (node (lf 14563877013) (lf 963864887183458348) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 7600977388355065577518) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 1022418280415428628) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194321) (lf 8191102050933888303130) (lf 16175194321) (lf 16175194321))) (node (node (lf 88253503491431971867082756) (lf 981886982408585274) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516143) (lf 918836584202731578) (lf 516143) (lf 516143)) (node (lf 8389402701) (lf 1022420481854636088) (lf 8389402701) (lf 8389402701)) (node (lf 2072827) (lf 6936804530807277813808) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605869320014184452) (lf 3178809) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 1026940570734198874) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270277) (lf 9371909873022863589454) (lf 14564270277) (lf 14564270277)) (node (lf 134705543946405) (lf 738678309348737038) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14026940557) (lf 3359083) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 131406606491791) (lf 9371981937213971415130) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194605) (lf 7674728321559367811092) (lf 7584194605) (lf 7584194605))) (node (node (lf 120409073868947) (lf 837765197128482862) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559987) (lf 1144009971320127534) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 828759099197292592) (lf 974947) (lf 974947))) (node (node (lf 10846892702916925472774) (lf 112159246417996) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1441185969646010416) (lf 8043744288718243676218) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 6510338127) (lf 1044959922616074328) (lf 6510338127) (lf 6510338127)) (node (lf 17114718399) (lf 8191210153817619808312) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 548899) (lf 3211529) (lf 7969930297422576746566) (lf 548899)) (node (lf 7046832169) (lf 963883578881130574) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115943860034904068) (lf 8412643151291691417676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202699612367) (lf 747685508469276684) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 1144037459715145824) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921869) (lf 1135024762163740756) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 8191183109130111352846) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 8265123224305089069100) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573265) (lf 1022398488668962828) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523751535) (lf 8191093041535610290198) (lf 8523751535) (lf 8523751535))) (node (node (lf 4228079639) (lf 927840488345157684) (lf 4228079639) (lf 4228079639)) (node (lf 4094124085) (lf 7600977391653600460852) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 138001998151750) (lf 14564384921) (lf 14564384921)) (node (lf 8389566517) (lf 936853186835775550) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 119855693643860) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821735768226848774) (lf 9371909871923351961676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 6936768482219049484300) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 918813498284261508) (lf 3490135) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1144052852273938437) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062963875027697804) (lf 1080990361923141716) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8855486620552901755048) (lf 8191048004439824875540) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1677910037) (lf 810742499852582956) (lf 1677910037) (lf 1677910037)) (node (lf 12416606359) (lf 8855247898978539700270) (lf 12416606359) (lf 12416606359)) (node (lf 6107619411) (lf 137999447867406) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 747685509408800794) (lf 17114718415) (lf 17114718415))) (node (node (lf 123156108083344) (lf 1144013269854748679) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 9371927873127721943092) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510305357) (lf 1022435873809694758) (lf 6510305357) (lf 6510305357)) (node (lf 16443580633) (lf 8560118002699601379364) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1368199) (lf 3457325) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 981902375571374166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 963883575726997582) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 8191020979543525720078) (lf 1876069) (lf 1876069))) (node (node (lf 1140973581) (lf 3391845) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 8264952087519248678956) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609573945543) (lf 9298239994716249522262) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958091) (lf 6936768486617095995412) (lf 1958091) (lf 1958091))) (node (node (lf 7969822190145161576596) (lf 1026915281966759980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 9298077843139431333934) (lf 12416622745) (lf 12416622745)) (node (lf 52232775721031) (lf 1022431474555158548) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856721) (lf 7010609509406131847194) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99517413499043) (lf 1008908580172857402) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705583) (lf 9298077849736501100602) (lf 69823216705583) (lf 69823216705583)) (node (lf 696397) (lf 1044959920737026108) (lf 696397) (lf 696397)) (node (lf 2072701) (lf 7231970450385677025328) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384583) (lf 3391803) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 1135026961187028997) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143177) (lf 8855419053356566134862) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 846764700405825550) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 9298077842039919706156) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297806) (lf 8486529217773582450784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501005) (lf 6493947550754970746902) (lf 8389501005) (lf 8389501005))) (node (node (lf 119859250946194) (lf 95666437783598) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399648923) (lf 8265123225404600696878) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976533143) (lf 137999447965722) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 972874287273410608) (lf 679987) (lf 679987))) (node (node (lf 127005338443943) (lf 981896878013235276) (lf 127005338443943) (lf 127005338443943)) (node (lf 175926021652528) (lf 8265123232001670463546) (lf 175926021652528) (lf 175926021652528)) (node (lf 6376087639) (lf 7010402336126691033100) (lf 6376087639) (lf 6376087639)) (node (lf 17114833137) (lf 8191291218610912624696) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 8560262136579375169606) (lf 1335429)) (node (lf 12416524455) (lf 1008919575154917454) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 963882476215369804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144037465621479638) (lf 855771899526365196) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 13624270987) (lf 3342663) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 1080989262411497479) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315529805) (lf 1035947767908483156) (lf 7315529805) (lf 7315529805)) (node (lf 13282128667113555558440) (lf 8191210130727875624974) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 98966046916740) (lf 3539325) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447573) (lf 8855446056262632734764) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 137999447851020) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927759) (lf 8191147084731138834454) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375858203) (lf 981883683873701940) (lf 6375858203) (lf 6375858203)) (node (lf 8389107771) (lf 8855355988668131672116) (lf 8389107771) (lf 8389107771)) (node (lf 6376087579) (lf 124809469231198) (lf 6376087579) (lf 6376087579)) (node (lf 2072821) (lf 936856485370658884) (lf 2072821) (lf 2072821)))) (node (node (node (lf 565253) (lf 3490079) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 125353251864660) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 8412724216084984234060) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101272273) (lf 7010609501709550452748) (lf 15101272273) (lf 15101272273))) (node (node (lf 1171471) (lf 3342681) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 6641611587432091074604) (lf 1450033) (lf 1450033)) (node (lf 52232238784583) (lf 1144052852273938516) (lf 52232238784583) (lf 52232238784583)) (node (lf 909387) (lf 828750302298963988) (lf 909387) (lf 909387))) (node (node (lf 5972893717) (lf 918828890909671468) (lf 5972893717) (lf 5972893717)) (node (lf 12819259543) (lf 7600896323561772761134) (lf 12819259543) (lf 12819259543)) (node (lf 14698569923) (lf 1130507969604599822) (lf 14698569923) (lf 14698569923)) (node (lf 1974385) (lf 855771900465889306) (lf 1974385) (lf 1974385))) (node (node (lf 11476967587) (lf 927843786745823290) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 9298167918430513791028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389353557) (lf 1130506872374657072) (lf 8389353557) (lf 8389353557)) (node (lf 1908921) (lf 6789194543922755797030) (lf 1908921) (lf 1908921)))) (node (node (node (lf 335879) (lf 3457327) (lf 335879) (lf 335879)) (node (lf 95119232770189) (lf 1135024762768031830) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 1135020364117213262) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280644) (lf 7010438366023221690382) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957261) (lf 3408231) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 7527109346167288709164) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609573945487) (lf 8486511200076538052698) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 7969786154746709934100) (lf 2056395) (lf 2056395))) (node (node (lf 483355) (lf 1080958477495304236) (lf 483355) (lf 483355)) (node (lf 12416622761) (lf 9298086850338686091310) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 124805308399638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 8191210137324945391642) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125905692598437) (lf 1080966174210916410) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 8855364999165921312826) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 1044959921273897028) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 8191201142220318539824) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384581) (lf 3522875) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 1144034161046044762) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107553867) (lf 8855446074954330406990) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798918) (lf 936836692953399310) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 8265069181109560524844) (lf 1466515) (lf 1466515)) (node (lf 53331750412365) (lf 9298194964217533874272) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980517101) (lf 747685509140365334) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111373) (lf 1008901982968873006) (lf 1812111373) (lf 1812111373)) (node (lf 102816351084699) (lf 9298167915131978907694) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917878962077846) (lf 1022424877887946778) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2007251) (lf 855785095008075832) (lf 2007251) (lf 2007251))) (node (node (lf 15503515811) (lf 1026932871938015239) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 720657313635139596) (lf 69825364418639) (lf 69825364418639)) (node (lf 17114734817) (lf 7969876248729490063420) (lf 17114734817) (lf 17114734817)))))) (node (node (node (node (node (lf 548869) (lf 139654890127584) (lf 8191246185913173721150) (lf 548869)) (node (lf 3288670247) (lf 1135019264605519877) (lf 3288670247) (lf 3288670247)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195727) (lf 6936651388628737638412) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1384601) (lf 3473729) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 1035951068523839584) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980235) (lf 9372026966613175435342) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 7674584203072756809742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 1026915279752036396) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 9371981942711529554020) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906676909) (lf 882793497961725974) (lf 15906676909) (lf 15906676909))) (node (node (lf 499739) (lf 1080959577141149742) (lf 499739) (lf 499739)) (node (lf 9224227823600260169882) (lf 9371981913024715604014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691760790363645214744) (lf 124806382223408) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1859795) (lf 855787294031331388) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 1080977169327194190) (lf 12416589993) (lf 12416589993)) (node (lf 47834058006599) (lf 1080976068271833164) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338137) (lf 999887087602483212) (lf 6510338137) (lf 6510338137))) (node (node (lf 5167521805) (lf 3260753) (lf 5167521805) (lf 5167521805)) (node (lf 105015105904783) (lf 1135033558861054054) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 1035951066443415636) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 720658413683654676) (lf 16175145191) (lf 16175145191))) (node (node (lf 10256777027746147745798) (lf 3473791) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 8855473077860397006892) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855378520966094717072) (lf 1022431474018287628) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194343) (lf 8191201127926667378710) (lf 16175194343) (lf 16175194343))) (node (node (lf 1288081174635429910) (lf 1035926879268028468) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 8389107757) (lf 1008905279020630068) (lf 8389107757) (lf 8389107757)) (node (lf 120410684874907) (lf 1022420480512458788) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443547829) (lf 999917875270238296) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 138547391594580) (lf 12550758539) (lf 12550758539)) (node (lf 8486466154191170060422) (lf 9371972922318135263308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 8191237151226128269324) (lf 1859683) (lf 1859683))) (node (node (lf 113811198697611) (lf 3318163) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703087) (lf 8043564137036567134252) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465414) (lf 9298140915524447191126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 936836693356052500) (lf 1958125) (lf 1958125))) (node (node (lf 14563877015) (lf 94563637493765) (lf 14563877015) (lf 14563877015)) (node (lf 101167016493206) (lf 8855274920576303972398) (lf 101167016493206) (lf 101167016493206)) (node (lf 5973385285) (lf 124805308383252) (lf 5973385285) (lf 5973385285)) (node (lf 13577312605488510795824) (lf 999887088542007322) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 55528894275619) (lf 963872580610506759) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 6510256205) (lf 936845487771353136) (lf 6510256205) (lf 6510256205)) (node (lf 1040507) (lf 8191210143922015158310) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335897) (lf 3391797) (lf 335897) (lf 335897)) (node (lf 130304812916909) (lf 1008926172224684122) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270279) (lf 8486466157483194499150) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 6936669404126758780942) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14026940559) (lf 3228009) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026328720) (lf 7600977387255553949740) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 131406606491847) (lf 9371972930014716657754) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194661) (lf 8191201126827155750932) (lf 7584194661) (lf 7584194661))) (node (node (lf 6107127819) (lf 1144008872278605868) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550600218) (lf 1026916379263664174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 1130507970141470742) (lf 119311441748119) (lf 119311441748119)) (node (lf 8892402629997261095088) (lf 855774099891798052) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8412526037914533249156) (lf 927853682350473292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228358193) (lf 1080966172667183162) (lf 4228358193) (lf 4228358193)) (node (lf 69825498701911) (lf 1022439175163199568) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544365527102) (lf 8191246178216592326704) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 8191246189211708604484) (lf 548875)) (node (lf 3825541157) (lf 1144026464598868044) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 9372080998813587701818) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202833862863) (lf 6936669403027247153164) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 1135030260326170720) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698504387) (lf 1026938369496236116) (lf 14698504387) (lf 14698504387)) (node (lf 1044962122311188646) (lf 7674638246268285353998) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 8043744281021662281772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085573321) (lf 9372081023002843512934) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007367613317292) (lf 999887088273571862) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 499725) (lf 837768495663366196) (lf 499725) (lf 499725)) (node (lf 499771) (lf 8264979113515059462196) (lf 499771) (lf 499771)) (node (lf 15101272279) (lf 124807321747518) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 999902482107449404) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 1144027564110495822) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 8486466156383682871372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315920) (lf 7674584201973245181964) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552835723) (lf 3424597) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458745999) (lf 1135039056553410672) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062963875027697860) (lf 1080989262411497556) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15638241449) (lf 720660612706942996) (lf 15638241449) (lf 15638241449))) (node (node (lf 14429642899) (lf 139646903238663) (lf 14429642899) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 9372080991117006307372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1022399588314824718) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 8191291199919214952470) (lf 17114718439) (lf 17114718439))) (node (node (lf 123156108083344) (lf 1135006071070359604) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 1144013269855010868) (lf 8389107765) (lf 8389107765)) (node (lf 1126020317460381850) (lf 1022413883576811558) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2007273) (lf 7231916400593078714404) (lf 2007273) (lf 2007273)))) (node (node (node (lf 581639) (lf 3326247) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 139646433132551) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 9298239989218691383372) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 720657313769357326) (lf 1892579) (lf 1892579))) (node (node (lf 927837190414786694) (lf 3490145) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703057) (lf 6862999537914772619308) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 9371954913417183887446) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 6493992585651732906004) (lf 1941675) (lf 1941675))) (node (node (lf 12416458905) (lf 981879285692973100) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 918829987132964910) (lf 3825639465) (lf 3825639465)) (node (lf 5704818709) (lf 1022420479438716948) (lf 5704818709) (lf 5704818709)) (node (lf 16175194289) (lf 6936768489915630878746) (lf 16175194289) (lf 16175194289))) (node (node (lf 88255274378863047984037892) (lf 1008908577555300357) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 7896125300132025040954) (lf 8523341871) (lf 8523341871)) (node (lf 794701) (lf 936849884207251512) (lf 794701) (lf 794701)) (node (lf 2089211) (lf 7674674293757002055728) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1026940570868416602) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 8265123242996786741326) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 747685508603494414) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879587985) (lf 3391851) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 9298239996915272777818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501029) (lf 8191246162823429537812) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073868939) (lf 918829990421299246) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559979) (lf 8265105211006091182126) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976631495) (lf 1022439171270885398) (lf 122609976631495) (lf 122609976631495)) (node (lf 974931) (lf 846773497706807344) (lf 974931) (lf 974931))) (node (node (lf 88859811084653856798556166) (lf 963882479369502796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441185969646010416) (lf 8265105217603160948794) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8523620447) (lf 1044959923018727518) (lf 8523620447) (lf 8523620447)) (node (lf 17114587327) (lf 7674728341350577111096) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 8191291226307494019142) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 963883579015348302) (lf 7046897705) (lf 7046897705)) (node (lf 125907840311491) (lf 8855365009061525962828) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579599) (lf 792721504743063564) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 1035953267547095140) (lf 105015240155303) (lf 105015240155303)) (node (lf 42336231399437) (lf 1144031961552699476) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 7010609502809062080526) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 810731505810817156) (lf 3441021) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 9298140892434703007788) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595473) (lf 1022399588180606988) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 8191102048734865047574) (lf 7584211023) (lf 7584211023))) (node (node (lf 6375563287) (lf 98964972666932) (lf 6375563287) (lf 6375563287)) (node (lf 68723570860085) (lf 918833285667848244) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272265) (lf 124808529707088) (lf 15101272265) (lf 15101272265)) (node (lf 7852564565) (lf 972881983854805054) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 106501) (lf 3375389) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 119855827861588) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497987) (lf 8265123241897275113548) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101321425) (lf 7231916387398939181068) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046280383705464964) (lf 3178841) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 1144052852743716988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062962225558880396) (lf 1144040757645852756) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909421) (lf 738678309751390228) (lf 909421) (lf 909421))) (node (node (lf 3825410071) (lf 837764097616855084) (lf 3825410071) (lf 3825410071)) (node (lf 12819308711) (lf 9297969756748374245422) (lf 12819308711) (lf 12819308711)) (node (lf 14698602707) (lf 1022408384407977998) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 792721505682587674) (lf 17114718383) (lf 17114718383))) (node (node (lf 123156108083344) (lf 1144013270459334708) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 8412724202890844700724) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389402715) (lf 1044959919260631078) (lf 8389402715) (lf 8389402715)) (node (lf 16443580601) (lf 7010609514903689986084) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1630343) (lf 3522861) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 1008923973201428566) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 981897974504915022) (lf 5436416069) (lf 5436416069)) (node (lf 64328477483045) (lf 5682272792713718054926) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 3288473615) (lf 3424613) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849709) (lf 8855247897879028072492) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405666967751) (lf 9372026971011221946454) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 7010555462912068419604) (lf 1958059) (lf 1958059))) (node (node (lf 1269787) (lf 1026915279751708679) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 9371864819434403758126) (lf 1515701) (lf 1515701)) (node (lf 52232775720983) (lf 1022439171136667668) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856689) (lf 8191201130125690634266) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 125905692565667) (lf 1026922978548154426) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341883) (lf 9371864826031473524794) (lf 8523341883) (lf 8523341883)) (node (lf 1024085) (lf 936853182742134846) (lf 1024085) (lf 1024085)) (node (lf 14020088513050675347516) (lf 7305757426680649449520) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646727) (lf 3440955) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 1135026961791287386) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 9298140911126400680014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074083391570215076) (lf 855771899660582926) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9371864818334892130348) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 9298185957018279116896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389500973) (lf 6936669408524805292054) (lf 8389500973) (lf 8389500973))) (node (node (lf 119859250946186) (lf 95666572001326) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399583387) (lf 8486484154289517969454) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878962176198) (lf 1022413882771505178) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 111830139851395718072385586) (lf 999895885037682736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15503532199) (lf 1008918475643289676) (lf 15503532199) (lf 15503532199)) (node (lf 175925887434800) (lf 8855419042361449857082) (lf 175925887434800) (lf 175925887434800)) (node (lf 69825364451407) (lf 7305550241306580729868) (lf 69825364451407) (lf 69825364451407)) (node (lf 17114833121) (lf 8191327247407931654200) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 8191327260602071187536) (lf 1597573)) (node (lf 15637749927) (lf 1008919575289135182) (lf 15637749927) (lf 15637749927)) (node (lf 1026930679425286276) (lf 981896874993287244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144037465621479630) (lf 882793497290637324) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 1135032459349426276) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436448781) (lf 1080983764853276756) (lf 5436448781) (lf 5436448781)) (node (lf 13282160193960348811304) (lf 7305793436785970806798) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 98966248267908) (lf 3359103) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716973625493) (lf 9298167914032467279916) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1022413881831981068) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927727) (lf 8191183113528157863958) (lf 7449927727) (lf 7449927727))) (node (node (lf 4228046863) (lf 1008905281503756340) (lf 4228046863) (lf 4228046863)) (node (lf 4094074925) (lf 8265069185507607035956) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825607806998102042) (lf 138003608764510) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007269) (lf 972885282389688388) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1155205) (lf 3522847) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 126452763508820) (lf 11745452195) (lf 11745452195)) (node (lf 127008023044291) (lf 8855446073854818779212) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 8191201122429109239820) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5301985295) (lf 3359067) (lf 5301985295) (lf 5301985295)) (node (lf 3288719405) (lf 6862972516317008347180) (lf 3288719405) (lf 3288719405)) (node (lf 44535523106831) (lf 8265123247394833252438) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 846764700808478740) (lf 909355) (lf 909355))) (node (node (lf 5973155865) (lf 918828887084204039) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 837765193840148526) (lf 12013854871) (lf 12013854871)) (node (lf 14698569875) (lf 936826794463068174) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 882793498230161434) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013838499) (lf 927843786880041018) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198964) (lf 9371954894725486215220) (lf 138551150198964) (lf 138551150198964)) (node (lf 745557) (lf 1022424879364341808) (lf 745557) (lf 745557)) (node (lf 1777849) (lf 6936768496512700645414) (lf 1777849) (lf 1777849)))) (node (node (node (lf 139269) (lf 3506479) (lf 139269) (lf 139269)) (node (lf 103915460059277) (lf 1135024762902249558) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047094345) (lf 1144027563506171982) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 7305586271203111387150) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 837764094328520748) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967695) (lf 8855446081551400173658) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056363) (lf 8191147083631627206676) (lf 2056363) (lf 2056363))) (node (node (lf 745499) (lf 1080958476085460999) (lf 745499) (lf 745499)) (node (lf 12416622745) (lf 9371873826633658515502) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 137999447932950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175145169) (lf 8191291202118238208026) (lf 16175145169) (lf 16175145169))) (node (node (lf 125906229469349) (lf 1135009369605242938) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866543) (lf 9371873833230728282170) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 1022431477910601798) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089087) (lf 8560136023695180660784) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646725) (lf 3350935) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 1144034160575987719) (lf 1433647) (lf 1433647)) (node (lf 6107521035) (lf 9298167932724164952142) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798886) (lf 972865489972428814) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 8855364991469339918380) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 9371981940512506298464) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 792721505414152214) (lf 16175177933) (lf 16175177933))) (node (node (lf 4093861909) (lf 1008901983103090734) (lf 4093861909) (lf 4093861909)) (node (lf 9224227824150620029098) (lf 9371954891426951331886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999917328870719638) (lf 1022431474957811738) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007219) (lf 936849888300892216) (lf 2007219) (lf 2007219))) (node (node (lf 15503581351) (lf 1035940073407561804) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 6376054863) (lf 6936642381429482881036) (lf 6376054863) (lf 6376054863)) (node (lf 2072817) (lf 7969885255928744820796) (lf 2072817) (lf 2072817)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 8191291221909447508030) (lf 90119)) (node (lf 3825541159) (lf 1135019265209892940) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 9298194943326812946490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862875) (lf 7010438364923710062604) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1646745) (lf 3522881) (lf 1646745) (lf 1646745)) (node (lf 91276186993368266130636814) (lf 1035951068658057312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893198019) (lf 9372081009808703979598) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 7674593210272011567118) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1035922479140995116) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 9372081021903331885156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 891800697216483350) (lf 16980484301) (lf 16980484301))) (node (node (lf 4093812749) (lf 1135002772535476270) (lf 4093812749) (lf 4093812749)) (node (lf 1548349) (lf 9298239972726016966702) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438467608) (lf 124806919094328) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1859763) (lf 882808891795603516) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1135020364721520718) (lf 15637815465) (lf 15637815465)) (node (lf 56630687899719) (lf 1135019264605585484) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338129) (lf 1044923083876270092) (lf 6510338129) (lf 6510338129))) (node (node (lf 5167751181) (lf 3293521) (lf 5167751181) (lf 5167751181)) (node (lf 105015105872015) (lf 1135033558995271782) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 1080987063388209236) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 6936651393026784149524) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 9371981911925203976236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609906966672) (lf 1022435872064864268) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114734831) (lf 8191210135125922136086) (lf 17114734831) (lf 17114734831))) (node (node (lf 1288081174635429902) (lf 1080962875541815348) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1024061) (lf 1026919677798547508) (lf 1024061) (lf 1024061)) (node (lf 1126021967331868874) (lf 936838889090973732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523800679) (lf 7674593222366639472676) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 122887) (lf 3162407) (lf 122887) (lf 122887)) (node (lf 6862972516324592599178) (lf 138547525812308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489772093574) (lf 8855473095452583051340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 7674737324360576057356) (lf 827491) (lf 827491))) (node (node (lf 783705509597364358) (lf 3375457) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288702993) (lf 8264925065921484406828) (lf 3288702993) (lf 3288702993)) (node (lf 100949364581849158054887438) (lf 9371927891819419615318) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941731) (lf 972865490375082004) (lf 1941731) (lf 1941731))) (node (node (lf 10805780629) (lf 94566926155820) (lf 10805780629) (lf 10805780629)) (node (lf 104465954029718) (lf 9297996778346138517550) (lf 104465954029718) (lf 104465954029718)) (node (lf 7852466261) (lf 1022407285298987028) (lf 7852466261) (lf 7852466261)) (node (lf 13577312604388730732592) (lf 1044923084815794202) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 55528894308389) (lf 981886982274367546) (lf 55528894308389) (lf 55528894308389)) (node (lf 516155) (lf 9372080995515052818484) (lf 516155) (lf 516155)) (node (lf 8389402709) (lf 1022435874480783408) (lf 8389402709) (lf 8389402709)) (node (lf 1007707) (lf 7674728331454972461094) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598041) (lf 3424565) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 1008926169741606919) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 8855401038958056620110) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 7010456380421731205134) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715085) (lf 3309929) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026295952) (lf 918828887621337132) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609439662223) (lf 8855473103149164445786) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389533805) (lf 7969849205141493235732) (lf 8389533805) (lf 8389533805))) (node (node (lf 6107389979) (lf 1144008871808172039) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 1080959575597416494) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881991) (lf 1022425977131155478) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 999889287967916068) (lf 974965) (lf 974965))) (node (node (lf 8412526040113556504708) (lf 927853682484691020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228325425) (lf 1135009369000935482) (lf 4228325425) (lf 4228325425)) (node (lf 6510338135) (lf 1044959922079203408) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 8560226095687728234544) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 8191291225207982391364) (lf 286739)) (node (lf 7046766629) (lf 113258623828046) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 927853679062138956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099727) (lf 8191048000041778364428) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9597722763) (lf 3260741) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1135030260460388448) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 1035945568885194836) (lf 14698504331) (lf 14698504331)) (node (lf 1071983720075411622) (lf 7305739393590442262542) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 8855401020266358947884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178595529) (lf 9372081028500401651824) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 1044923084547358742) (lf 1957999) (lf 1957999))) (node (node (lf 1279055281267048460) (lf 918833288956182580) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 8389107771) (lf 9297996781644673400884) (lf 8389107771) (lf 8389107771)) (node (lf 123709622509721) (lf 124807724400708) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566565) (lf 1044938478381236284) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 117656670355540) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 8855401037858544992332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179345) (lf 7674593209172499939340) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 1144046255673950320) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936861435992506508) (lf 1135032458745249876) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175145161) (lf 6936669407425293664276) (lf 16175145161) (lf 16175145161))) (node (node (lf 963853893275631750) (lf 783720902088310828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819308723) (lf 810743596075876398) (lf 12819308723) (lf 12819308723)) (node (lf 5839167571) (lf 1130488178395004942) (lf 5839167571) (lf 5839167571)) (node (lf 16040911055) (lf 8560289131788860375062) (lf 16040911055) (lf 16040911055))) (node (node (lf 15033704600) (lf 1135006071204577332) (lf 15033704600) (lf 15033704600)) (node (lf 8389107757) (lf 8265105214304626065460) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 936839988602601510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007257) (lf 7674638258362913259556) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1171591) (lf 3375405) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 139647037456468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 9372026965513663807564) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 6936642382528994508814) (lf 1859779) (lf 1859779))) (node (node (lf 927837190347636870) (lf 3514795) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91882494582086001678942224) (lf 7527082324569524437036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609573945547) (lf 8486529212276024311894) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958115) (lf 6936714443421567451156) (lf 1958115) (lf 1958115))) (node (node (lf 14563942553) (lf 1008900883457245228) (lf 14563942553) (lf 14563942553)) (node (lf 3825639449) (lf 8265060175009817395246) (lf 3825639449) (lf 3825639449)) (node (lf 102762974708232082422267924) (lf 1022424877485293588) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 8191147086930162090010) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88255274414891845003001860) (lf 1008908580038639674) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1040447) (lf 8265060181606887161914) (lf 1040447) (lf 1040447)) (node (lf 1024097) (lf 1022439173821022268) (lf 1024097) (lf 1024097)) (node (lf 2056411) (lf 8560118009296671146032) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1187975) (lf 3309881) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 1035947769988956250) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564335817) (lf 8412697195586731589710) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 792721504877281294) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027071633) (lf 3457387) (lf 14027071633) (lf 14027071633)) (node (lf 1482931) (lf 8486421102795223040044) (lf 1482931) (lf 1482931)) (node (lf 8191291231262545068174) (lf 9372026973210245202010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693645) (lf 8191291198819703324692) (lf 7315693645) (lf 7315693645))) (node (node (lf 102264984453258) (lf 918829990555516974) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 8855401021365870575662) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631447) (lf 1130525562327777302) (lf 122609976631447) (lf 122609976631447)) (node (lf 974899) (lf 855780696961564720) (lf 974899) (lf 974899))) (node (node (lf 10847144904496058220550) (lf 963882479503720524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926021685304) (lf 8855401027962940342330) (lf 175926021685304) (lf 175926021685304)) (node (lf 52232909938767) (lf 720654015100207116) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555359906676926) (lf 7674737348549831868472) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 8560226107782356140102) (lf 1138821)) (node (lf 11342766245) (lf 981897977390645326) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 9298086866831360507980) (lf 125907840344261) (lf 125907840344261)) (node (lf 9371954918371161194702) (lf 828750301762093068) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10403045515) (lf 3260743) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 1035953267681312868) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448837) (lf 1008926169741606996) (lf 5436448837) (lf 5436448837)) (node (lf 57731273498665) (lf 8191201123528620867598) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83572884127876) (lf 3473789) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995733) (lf 9371927868729675431980) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556937) (lf 1022401787203895308) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584210991) (lf 6936768487716607623190) (lf 7584210991) (lf 7584210991))) (node (node (lf 4228079631) (lf 981883683739484212) (lf 4228079631) (lf 4228079631)) (node (lf 4094124077) (lf 7896125296833490157620) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 138002669240400) (lf 15101272217) (lf 15101272217)) (node (lf 7852564533) (lf 999903581619077182) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 172037) (lf 3359007) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 123154228576340) (lf 11611234467) (lf 11611234467)) (node (lf 118211393167559) (lf 9298140910026889052236) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025113761) (lf 7674638245168773726220) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828891447050372) (lf 3227993) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1144052852273938439) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062963875027648652) (lf 1135039055815114836) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 892971) (lf 747685509006147604) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 837764097751072812) (lf 5972893719) (lf 5972893719)) (node (lf 12819308695) (lf 9371756733043346669614) (lf 12819308695) (lf 12819308695)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 828750302701617178) (lf 16040714415) (lf 16040714415))) (node (node (lf 2617548835) (lf 918836587491065914) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 8486511179185817124916) (lf 139100905971885) (lf 139100905971885)) (node (lf 794715) (lf 846773493613166640) (lf 794715) (lf 794715)) (node (lf 16443449529) (lf 8191210142822503530532) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 139271) (lf 3359023) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 1008923973335646294) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 1008919572671791182) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 720658413281001486) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957263) (lf 3457381) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849705) (lf 9297969755648862617644) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858267791) (lf 9372081014206750490710) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 7231916391796985692180) (lf 1859787) (lf 1859787))) (node (node (lf 221203) (lf 1035922481221517356) (lf 221203) (lf 221203)) (node (lf 1515689) (lf 8043708253324154880046) (lf 1515689) (lf 1515689)) (node (lf 48934106488855) (lf 1044959918052671508) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177937) (lf 7231979445490303877146) (lf 16175177937) (lf 16175177937))) (node (node (lf 125906229436579) (lf 1035930177802911802) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 1024077) (lf 1130525565012131902) (lf 1024077) (lf 1024077)) (node (lf 16980549821) (lf 7674692308155511570480) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1187973) (lf 3473723) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 1135026961925505114) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9371927887421373104206) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 882793497424855054) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 927836086876094508) (lf 1532083) (lf 1532083)) (node (lf 8781650092016033906830) (lf 9371972933313251541088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315497005) (lf 7010456384819777716246) (lf 7315497005) (lf 7315497005))) (node (node (lf 981886983751221386) (lf 981880385204600878) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 9298140893534214635566) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917878962176150) (lf 1130506870898262042) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056437) (lf 1044931881311469616) (lf 2056437) (lf 2056437))) (node (node (lf 11745419427) (lf 1008918475777507404) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 9298140900131284402234) (lf 4765294659) (lf 4765294659)) (node (lf 6376087631) (lf 7674485122781442850828) (lf 6376087631) (lf 6376087631)) (node (lf 2089201) (lf 7231979464182001549372) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 8560262142076933308496) (lf 1138823)) (node (lf 11879653541) (lf 1026933973664432206) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878448541828) (lf 1008918473160163404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1144037465621446862) (lf 891800696545394700) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 1144039658604183652) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167947789) (lf 1135026961187029076) (lf 5167947789) (lf 5167947789)) (node (lf 13282160193960214593576) (lf 7674728318260832927758) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 9371954890327439704108) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579089) (lf 1022421578413490188) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735119) (lf 7010609507207108591638) (lf 8523735119) (lf 8523735119))) (node (node (lf 6375530511) (lf 1008905281637974068) (lf 6375530511) (lf 6375530511)) (node (lf 499765) (lf 8855364995867386429492) (lf 499765) (lf 499765)) (node (lf 122610245066955) (lf 127558583844968) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007221) (lf 999907979665588294) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 126452897726548) (lf 12550791339) (lf 12550791339)) (node (lf 127008023109831) (lf 9298167931624653324364) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101272225) (lf 7674701295563557027852) (lf 15101272225) (lf 15101272225))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 7527055302971760164908) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784527) (lf 8412697199984778100822) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 855771900063236116) (lf 811051) (lf 811051))) (node (node (lf 10268893333) (lf 918828891043889196) (lf 10268893333) (lf 10268893333)) (node (lf 12819161239) (lf 7896044228741662457902) (lf 12819161239) (lf 12819161239)) (node (lf 981902380672499858) (lf 1022431474152505358) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129454063665) (lf 891800697484918810) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476983971) (lf 102263507550266) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198956) (lf 9371972909123995729972) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389353549) (lf 1022425978875985968) (lf 8389353549) (lf 8389353549)) (node (lf 15638143161) (lf 8560081975002093977638) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 204817) (lf 3211569) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 1144031962022789206) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047159881) (lf 8043744299713359953998) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076771388835266596) (lf 8191029986742780477454) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9731956877) (lf 3457383) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 8264979109117012951084) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609439695047) (lf 9298167939321234718810) (lf 122609439695047) (lf 122609439695047)) (node (lf 1663147) (lf 7231970434992514236436) (lf 1663147) (lf 1663147))) (node (node (lf 3959644179) (lf 1080958477629521964) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 963865983540953134) (lf 1531963) (lf 1531963)) (node (lf 103367511432038389123694614) (lf 1022413882503069718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175145137) (lf 8191327230915257237530) (lf 16175145137) (lf 16175145137))) (node (node (lf 125906229502117) (lf 1135009369739460666) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 981886979388637242) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 1022435875957178438) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529118) (lf 7969849220534656024624) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1253521) (lf 3375425) (lf 1253521) (lf 1253521)) (node (lf 26941189349415) (lf 1144034161180262490) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893214411) (lf 9371954909019137376334) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563297027211302) (lf 999887087736700942) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 963864884029325356) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 9298240000213807661152) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 828750302433181718) (lf 16175177901) (lf 16175177901))) (node (node (lf 221205) (lf 1026916381478387758) (lf 221205) (lf 221205)) (node (lf 9224227824150620029082) (lf 9371972905825460846638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1130525562596212762) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 972878685319921720) (lf 2056419) (lf 2056419))) (node (node (lf 8486285992611741450374) (lf 1035940073541779532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 8855446063959214129210) (lf 14161584323) (lf 14161584323)) (node (lf 8523604055) (lf 7674512144379207122956) (lf 8523604055) (lf 8523604055)) (node (lf 2072801) (lf 8191246184813662093372) (lf 2072801) (lf 2072801)))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 8191327250706466537534) (lf 286727)) (node (lf 7046766631) (lf 1135019265344110668) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 123710025162959) (lf 8191029985643268849676) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1646761) (lf 3547567) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1080987064797626464) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698537163) (lf 981902372551442516) (lf 14698537163) (lf 14698537163)) (node (lf 1071984270166999238) (lf 6936768483318561112078) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 1080958476085788716) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573325) (lf 9298240003512342544486) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 936836693490270230) (lf 16980484269) (lf 16980484269))) (node (node (lf 172045) (lf 1144009971790233646) (lf 172045) (lf 172045)) (node (lf 4094124085) (lf 9372026949020989390894) (lf 4094124085) (lf 4094124085)) (node (lf 12691792317210304249880) (lf 124807187529788) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1728691) (lf 936852087324147772) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1135020364855738446) (lf 15637881001) (lf 15637881001)) (node (lf 47834057990211) (lf 1144026463994544204) (lf 47834057990211) (lf 47834057990211)) (node (lf 53332690018385) (lf 6493992581253686394892) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 1135039055815114757) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 1135030259721961556) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145189) (lf 7010438369321756573716) (lf 16175145189) (lf 16175145189))) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 9298239971626505338924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855446076609906933904) (lf 1022439170599796748) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194319) (lf 8191237156723686408214) (lf 16175194319) (lf 16175194319))) (node (node (lf 1288081174635397134) (lf 1080962875676033076) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4094074925) (lf 1080962874132299828) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967331868826) (lf 1022435873675477028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523800663) (lf 6789194542823244169252) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 139646433132549) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 9298194953222417596492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 8191291194421656813580) (lf 843875) (lf 843875))) (node (node (lf 927820697673220230) (lf 3408225) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703085) (lf 9297942734051098345516) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 8855446079352376918102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056429) (lf 999887088139354132) (lf 2056429) (lf 2056429))) (node (node (lf 12416393365) (lf 94563637493767) (lf 12416393365) (lf 12416393365)) (node (lf 104465551376534) (lf 9371783754641110941742) (lf 104465551376534) (lf 104465551376534)) (node (lf 5973385237) (lf 1022413882368851988) (lf 5973385237) (lf 5973385237)) (node (lf 16175194345) (lf 8191093043734633545754) (lf 16175194345) (lf 16175194345))) (node (node (lf 55528894341157) (lf 981886979388424199) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 7600977394952135344186) (lf 8523341883) (lf 8523341883)) (node (lf 794709) (lf 1044959919931719728) (lf 794709) (lf 794709)) (node (lf 1007675) (lf 8191246172719034187814) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3473717) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 1008926172358901850) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399365) (lf 9298122896727891165262) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 8191048001141289992206) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3342697) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 7896125292435443646508) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 131405532684431) (lf 9298194960918998990938) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194637) (lf 8191210134026410508308) (lf 7584194637) (lf 7584194637))) (node (node (lf 6107389979) (lf 810743599364210734) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124557991190806554) (lf 1135002771931168814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881943) (lf 1022431474689376278) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 999890387479543846) (lf 958515) (lf 958515))) (node (node (lf 1368103) (lf 112159112200268) (lf 1368103) (lf 1368103)) (node (lf 4094107697) (lf 1144016568389894202) (lf 4094107697) (lf 4094107697)) (node (lf 69825498701903) (lf 1022439175700070488) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114718431) (lf 8191327243009885143088) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 8560226106682844512324) (lf 548883)) (node (lf 3825606697) (lf 113258758045774) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115941660810297348) (lf 8043708269816829296716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612375) (lf 738678309214519308) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403029131) (lf 3342661) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 1144037459580928096) (lf 105015240155307) (lf 105015240155307)) (node (lf 1679437) (lf 1080981565829988436) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7674674275065304383502) (lf 1908841) (lf 1908841))) (node (node (lf 5704687637) (lf 3391869) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593222676) (lf 9371909854331165917228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353743) (lf 1022395190134030348) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211047) (lf 7674584207470803320854) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127759) (lf 927840488210939956) (lf 1812127759) (lf 1812127759)) (node (lf 33539064504365) (lf 9371783757939645825076) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 124807858618438) (lf 14564384969) (lf 14564384969)) (node (lf 8389566549) (lf 891817190561988670) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597603) (lf 3293463) (lf 1597603) (lf 1597603)) (node (lf 3154468899) (lf 117656804573268) (lf 3154468899) (lf 3154468899)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321433) (lf 8191102043237306908684) (lf 15101321433) (lf 15101321433))) (node (node (lf 774698310208405636) (lf 3473751) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 1144046255808168048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1144039658134208596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145129) (lf 7010456383720266088468) (lf 16175145129) (lf 16175145129))) (node (node (lf 1253401) (lf 783720902222528556) (lf 1253401) (lf 1253401)) (node (lf 12416606375) (lf 8264952088618760306734) (lf 12416606375) (lf 12416606375)) (node (lf 6107603027) (lf 124805308334094) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 738678310154043418) (lf 16040911023) (lf 16040911023))) (node (node (lf 15033704592) (lf 1144013270325116980) (lf 15033704592) (lf 15033704592)) (node (lf 103916399665325) (lf 8265123228703135580212) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510305365) (lf 1022431475763118118) (lf 6510305365) (lf 6510305365)) (node (lf 2007225) (lf 8560081973902582349860) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1237127) (lf 3440941) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 981902375437156438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 9372081008709192351820) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 7010429358823966933006) (lf 1859747) (lf 1859747))) (node (node (lf 1187857) (lf 3375461) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 810742496564248620) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858300559) (lf 8855473100950141190230) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056431) (lf 8191102047635353419796) (lf 2056431) (lf 2056431))) (node (node (lf 14564139161) (lf 1008900883591462956) (lf 14564139161) (lf 14564139161)) (node (lf 1405154423310975000) (lf 8855355985369596788782) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1761367) (lf 936830092997951508) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 8191183115727181119514) (lf 16175177961) (lf 16175177961))) (node (node (lf 88255274414894044227608580) (lf 1008908577555300359) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 8855355991966666555450) (lf 4228341807) (lf 4228341807)) (node (lf 8389304397) (lf 1130525564877914172) (lf 8389304397) (lf 8389304397)) (node (lf 2056379) (lf 7010609521500759752752) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253511) (lf 3359035) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 1080983766262743130) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638077641) (lf 8486484171881704013902) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 828750301896310798) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027202705) (lf 3285391) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 8855355984270085161004) (lf 12550840499) (lf 12550840499)) (node (lf 8781587041621250719886) (lf 9372081016405773746266) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693613) (lf 720660612841160726) (lf 7315693613) (lf 7315693613))) (node (node (lf 119857170497674) (lf 927837189676056622) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399648939) (lf 9298122879135705120814) (lf 103916399648939) (lf 103916399648939)) (node (lf 118211661586583) (lf 124805308432410) (lf 118211661586583) (lf 118211661586583)) (node (lf 811059) (lf 936845490254381104) (lf 811059) (lf 811059))) (node (node (lf 11745435815) (lf 981896877879017548) (lf 11745435815) (lf 11745435815)) (node (lf 175926021685296) (lf 9371909862027747311674) (lf 175926021685296) (lf 175926021685296)) (node (lf 69825364451415) (lf 6936615359831718608908) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089213) (lf 8191246182614638837816) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 8191327255104513048646) (lf 1204357)) (node (lf 11879653543) (lf 981897977524863054) (lf 11879653543) (lf 11879653543)) (node (lf 918844288368394372) (lf 9371873843126332932172) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1008928926708973774) (lf 846764700271607820) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 1080989263820882020) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 1026940568519524436) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243913) (lf 7231979438893234110478) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 810731505810817156) (lf 3506557) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 8412724198492798189612) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 124805308317708) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735143) (lf 7010555464011580047382) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375563279) (lf 981883680853491719) (lf 6375563279) (lf 6375563279)) (node (lf 68723570860077) (lf 8265060178308352278580) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905540248) (lf 124809066578008) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 1044939577892864062) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 303109) (lf 3408159) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 123154362794068) (lf 12550774955) (lf 12550774955)) (node (lf 127007486189767) (lf 9371927886321861476428) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101321377) (lf 7674674273965792755724) (lf 15101321377) (lf 15101321377))) (node (node (lf 918828891648401540) (lf 3277145) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 1144052852877934716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1144046255204073556) (lf 1695823) (lf 1695823)) (node (lf 909411) (lf 792721505279934484) (lf 909411) (lf 909411))) (node (node (lf 3825410069) (lf 918828887084204037) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 7527109347266800336942) (lf 12416508055) (lf 12416508055)) (node (lf 14430134419) (lf 1022420479036063758) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 846764701211131930) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11208532131) (lf 918836587625283642) (lf 11208532131) (lf 11208532131)) (node (lf 103916332548268) (lf 8855446060660679245876) (lf 103916332548268) (lf 103916332548268)) (node (lf 6107603021) (lf 1022420481317765168) (lf 6107603021) (lf 6107603021)) (node (lf 1908953) (lf 7674728330355460833316) (lf 1908953) (lf 1908953)))) (node (node (node (lf 204807) (lf 3408175) (lf 204807) (lf 204807)) (node (lf 103915460059301) (lf 1035945570965700694) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028805) (lf 1080977167783460942) (lf 7047028805) (lf 7047028805)) (node (lf 59930162274341) (lf 6936651389728249266190) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3288473613) (lf 3539301) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 9371756731943835041836) (lf 132503030849681) (lf 132503030849681)) (node (lf 131406606508239) (lf 8412724223781565628506) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859755) (lf 7674638249566820237332) (lf 1859755) (lf 1859755))) (node (node (lf 221195) (lf 1035922479140667399) (lf 221195) (lf 221195)) (node (lf 1515673) (lf 8265069182209072152622) (lf 1515673) (lf 1515673)) (node (lf 52232641372183) (lf 1130488178931875862) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175177905) (lf 7305766421785276301338) (lf 16175177905) (lf 16175177905))) (node (node (lf 99517413531813) (lf 1080966174076698682) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 8265069188806141919290) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1022439174357893188) (lf 1826911) (lf 1826911)) (node (lf 16980484285) (lf 7969840213335401267248) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1253509) (lf 3506491) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 1144034160575987717) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 8412724217184495861838) (lf 5302231115) (lf 5302231115)) (node (lf 57731273252903) (lf 891800696679612430) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 7896134299634698403884) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 8855473106447699329120) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 8191048005539336503318) (lf 16175177957) (lf 16175177957))) (node (node (lf 981886983751221386) (lf 981880382318559239) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 8855446057362144362542) (lf 105015911211163) (lf 105015911211163)) (node (lf 972895731106496662) (lf 1130507970409906202) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007267) (lf 846777895753318456) (lf 2007267) (lf 2007267))) (node (node (lf 127005338427555) (lf 1026932874152804428) (lf 127005338427555) (lf 127005338427555)) (node (lf 5570601027) (lf 9371927876426256826426) (lf 5570601027) (lf 5570601027)) (node (lf 8523604059) (lf 8190993956846249820172) (lf 8523604059) (lf 8523604059)) (node (lf 2089185) (lf 8560145037491505184828) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 1035941172919189582) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878649892996) (lf 1026932871938080844) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1144036915530088654) (lf 936836692819181580) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 1144039658738401380) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082829) (lf 1144034160575987796) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404901) (lf 8191237152325639897102) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5838675991) (lf 3408255) (lf 5838675991) (lf 5838675991)) (node (lf 134702591025301) (lf 9298185928430976794668) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906966728) (lf 1022424876948422668) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735087) (lf 7305757412386998288406) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375858199) (lf 1026919677798285317) (lf 6375858199) (lf 6375858199)) (node (lf 8389107765) (lf 9371873829932193398836) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 1022408385884373028) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549861) (lf 972891879459455056) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 131950321729620) (lf 11745452171) (lf 11745452171)) (node (lf 7896134315035445444742) (lf 9371954907919625748556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101206689) (lf 8191210129628363997196) (lf 15101206689) (lf 15101206689))) (node (node (lf 96216999387275) (lf 3490139) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719401) (lf 783720898799976492) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534031) (lf 8486484176279750525014) (lf 52232104534031) (lf 52232104534031)) (node (lf 614443) (lf 882793497827508244) (lf 614443) (lf 614443))) (node (node (lf 10805780631) (lf 927836090164428844) (lf 10805780631) (lf 10805780631)) (node (lf 104465954128038) (lf 8043618181331607306286) (lf 104465954128038) (lf 104465954128038)) (node (lf 5704933445) (lf 1022435872199081998) (lf 5704933445) (lf 5704933445)) (node (lf 13577312605488510992464) (lf 936836693758705690) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8338730055520019054755) (lf 102263641767994) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150149804) (lf 8855473082258443518004) (lf 138551150149804) (lf 138551150149804)) (node (lf 745549) (lf 936845486160740400) (lf 745549) (lf 745549)) (node (lf 134155989614776) (lf 8560118003799113007142) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 335889) (lf 3309873) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 1144031962157006934) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 8265105228598277226574) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 720660612304289806) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10805715087) (lf 3506535) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328744) (lf 9297996777246626889772) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 113813078204559) (lf 9371954915616207143002) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023323630321834) (lf 7674692292762348781588) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6107127827) (lf 1135001673023848492) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665770) (lf 981880382318870574) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110882003) (lf 1022420479572934678) (lf 122610110882003) (lf 122610110882003)) (node (lf 132506789224625) (lf 8560289133987883630618) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6641602578041397330052) (lf 1144016568860000314) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044462) (lf 1008908577555513402) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338139) (lf 1022439174492110918) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544902529086) (lf 8191210149419573297200) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384593) (lf 3408193) (lf 1384593) (lf 1384593)) (node (lf 26941189349391) (lf 1026943869269082208) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980291) (lf 8855473096552094679118) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777095) (lf 1044923084010487822) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3391859) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 981879282807242796) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 9372026976508780085344) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484325) (lf 846764700942696470) (lf 16980484325) (lf 16980484325))) (node (node (lf 4093861901) (lf 1035923580733145134) (lf 4093861901) (lf 4093861901)) (node (lf 9224227824150619963546) (lf 8855473078959908634670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 124805576917028) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 999900283084193848) (lf 2056403) (lf 2056403))) (node (node (lf 1384489) (lf 1080976069681348684) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 9298167921729048674362) (lf 13624729795) (lf 13624729795)) (node (lf 8523604047) (lf 8191020978444014092300) (lf 8523604047) (lf 8523604047)) (node (lf 16980517089) (lf 8191327249606954909756) (lf 16980517089) (lf 16980517089)))))))
set_option maxRecDepth 524288 in
private def p36632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166a8b8c533080210fa8b7c347067e04040a0812ca2db1f342d486d10fd945ae8a885ab0dbe14ec29c8239046a00c28b4c2fd05f6441243cc879110e23023f1c7c50bba1f8a456c9071159227e466889ea2cf03bc0445165910e21e246ec8f911b91f8e1e387e2a2c710f4343491b923621bc3efc7c30fbe1db41af516187a60e64821515f8a4a24328aec74105720aba8adc0ef0a52021c1735159a1ea1b7a871c6e921c543f63e783db0e661b7c2d0848d091643f41c150d58c8e43528abc7a50e2e1f728aac1fb0561454e07080c6a1fb0bec87e51518daa1e0c2d5514f885219e28a6c6910e81452e2b88346a293247443e51478746451615d83eea28711f4255514188d60222885c7cf204a0e0481382fb05fa442a89fc81500d140963e786dd0482090c812486d918621b2406c80d109923b638887dc8d8323b4360513d8dfa44ee243911ca2731f043d387e0a20f1f3c3c382fb05fa441c2d651378a7200c289ac547200d243e3e785a70f0e0e0a403c807121d44ce11e86dea263441436f512f8f9e0f6c39987eca25b21f41f748bb923a22ea82dc7cf02d6123482d9128a2571f0c3f151298f9e090c0b58380a24f020404281aaa24b10f40d751238e3a1f8a890c90f122221fa465c7272129202640488caa0771f3c81d5037820205ba171c7cf206d0b7e171807f05bd447e3e783d90fd9447639386dea23712242428030a233437488bc7c30f4a1c5c3ef467d8c8e19f288ac64b0e5a10f4346511388fa43a2888c21b042a19b2887c64b0c9e07f2474c80d11d21b0245fc809117d443648888bca21712348835109813a05a4883c48b00614416241847f0061440e016816ea20302742018109006143fe1d9870704e143f617e8030a1f70a4c17250f9858e1d0287bc6910cf5436686c8920a1eb19343278030a1e71f3c17a8382a1e31e9c2fc87dca1df243c48888f2a1db40b447850eb8dd2435c3a08855123a23c2874c7092129439e38890e58f861f7a871c2c70e854386324879f0dfe19b286fc6490e06425286ed0c91235436e1a087870af543363e190cca1b3241c46d50d784560af414348eb91d61b0286ac4290cf9434e46e88f9115d434613b90cf81ce0b92866c22b07960aec3f290c7050d1f763e187dca19708c41618286a1932474486485991f22162863c85911f2248a862c0cd0196009403e812c902b23bc40a50c385f21e240828340a1830fe422050bf807e08540db81e2a17b03ac0d940af8076098405750bb8a66169a85cc0ff01fa1e2285bc2ef06f542d639480b7015e1bec049823f0dbd42ce1768340822700f417682f9022542c601e879d023542be2af8788a15b42b47b482131ee942b610782111f0142ae084859f0a7942a601e814701111a1632586850dbd429e3d18326a14b06dc0f050a38f3a0c9a850c05307fe11f421f509f80a208cc11a81fca13b085c10a8270a1371c0437d86b0a13313741ff843e853f0a7c1bb81bd048940868109097088a110c26883f90955425e22f84610955408626e9020a12b1f3c11b86dea12711f436f508184664202848c0fb0225423e2d086dea11b03ec0a38112a11708cc384908989021b7a843c56b0f1142160a581a8a10711842688526a1031cbc158507f80a61194044507d84c20b9a83dc7eb1ee541e632587cb0f1141de133906ca0eb03ec18d8112a0e741b4058870904e141c61b6816ca0df03940d4506d807602ba41fc90b107d41ae0a581b09123242444850698a2a0222438c871122220da833c3cf01760692832c46f0111418e07c811899cb1f343018ce4a0c31f0c1e98395208e1f9282fc07d0b2d15fe296857f0ab1417639a84f48a4b2474437451f8a3e0204292505b8f0e16b2811d0230b5940ae15d902aa0b31f0c1e8871f04621f8c8238362a0af0bbc19550558c9219aa829c7cd090216aa828c7c90e0a12043ec87790b550e563e183d302b20e541168362a09f0e9c0e3810f1d993116493888587de202e4058884977f2efc2e68c451a0d413617a8788a09740b44624c458f321f243ec87050b963112820c413006140fe0eb80889a131f3481f4ce5890e1692667c7cd0a66183424385ac98ff1e4437983a90fa5300e3e782f506f52efe68483cd070a34242f58bbf0f921f343e78d0719ca300c0b39042977f34242f58bbf180631fc406887d209618843cc83b3035a2c8c81582bb16fe08f41eb82f50706362c7ca87890b3e16d46724c7f923622ec6848bbf180617ac3e187e10fc60bd43b587a70d721c7438f8ccf18fe2dfc11e83d70706054c8204bbf977e412e2e68d06a0931f0c82450438f86410c406890d207221c4403891f20931f843f187650d661f4a81cc3610ece40e2823c91f208b244443850438f8621bc48d83610eda1f825dfc7c3177e21c443b88071012247c45f85eb0f861f843f1876b0f4e1ae438e8ccf18fe0564820c59b19ca40fe29984870c1a169281ec2eb06bd40ee17a823d06f52efe0ac838506c60d8411682eb16460ed45df503986c61ad43e9503785ea0df2475c91111d540d61fc845f0f36106a819c7c502ce0d8a818c2bb0e3e0f2c1f587df205f21f4816c91d123540ae1d083eea053029470b50278b561e1c1c050258b56408e29c853b006106be325872f03f61a320d6c1ad00fa06ba810c3ff088d407e03e808305cd) (ReplayFast.packedGroup 6 0x29e01980a68247011c0914111806a044205ec045017907ae02481ea83db01240f641e9809207a2208c0390821073e01b81ce885b012c216442f809610ba215c04b085510c602584308fc31f0c3f0467b8c8e19ea466c91111a120d648e8834911b23bc446484391de210a451c8ef114522564778894910f24144714847920a211a429c88710a520ee443883a916323344584839919a20e2360c8f90d81234e47c88f690cb241c43248ab920e22aa447c90711a521ee43d888e918721ec47348b990f622e2453c87b114d226643d88989117230c472485f9186217a424c8c310912116485888a802724240094819921221123b9c9030ee501a640c8068902f205c0344811902201a2407c80f00d143de387864721ed22f62fb83d302ce0d843b887c306c61afc3b686bb0fca247c48888bd0b35448e3e1912286bf1f1c1af43678f8e0d9a1b0c7c706c10d963e383648fcb1f0c3f2459b8f8a166a32dc6450cb51976322865ca403014c90044cb80a6132a8ffc04d23fd454e0269152a35b192c8d651ef8a1247ba8ebc6fb23ad45c60299170a2eb08cc8ba40af81ce02ba888c6492221430602990c0a1ff08dc87f50f18e3a43c285dc7cd217542de3e790b6a133014c84c50a5842a429214fc09b053d423601e908ca12300f48485077811e41da0fec05103f9110e0298442888f014c223444180a6110221fc053087d111602984448fdb1f2c3f641e1807e07822d4c7cd0b51169e3e685a687071f3c1c145ad8f9a16b22d2c7cd0b4916ae3e685aa816b00ec05a40b1807602c20dfc64f037d10163268404823300f408c4115807a0452064c04d0191033602680cc8d1b192c3465063807a418a096c04f0259032e02680ca818b013406240c7809a031a059c03b016502de01d80b6822f00f408b411b807a046a336c6490cd919c632486708d17192c34546898c961a22343c64b0d0d077e01f81de83c700fc0f141e5807e079220cc0410831105e0208416883b010420e441b8082106a20fc041083d0dee3e7837a86fb1f3c1be437f8f9e0dfa1c0c7cf070131fe3e08c7e8cdf192433746738c9219ca3ecc7c90fb1480e02692029e7700fc79d466b8dee19aa8dfc6fd237d45463e69150a21f01448875035808240d2402c3d50bfa47d2009c8050025484e06280972423026436f4ac7a4220b0c1638ac6a4232e1415d8b26a41f110c32684010f1148363c4810b240d482e36b824304821e24904c5350a6e00c2903c6d70daa027c87a52058e2e19ea901c0e3099e47fa265c4cb24030ffc22051ff8132031a8fec23d07ae0aca8fdc04d00a20ac28e6c64b03f647328fcc5ff0bfa319a8fbc6ef038e09328b1c7270c961a8c8b151f1a3e2014c2bc51f58e361e943f251f38c9e1b5c0f18272a3cf0d5c8f351eb825247aa8c8c029091246428f8c5790aea100422051e1829a06ca61ad1e1184a16ec61a51ef8e4e47b623e84f0a3d716442bc51e9a31e0d1c19f916f0252479e1aa80889ecb3d9476383051efd47967618e4b09763b0279dc0710042078a776ce19030e3af2775ceed1ca212ec7754f039cbe37b40bc8e4a9ceb39d4781818f1e75478e00e801f02dd47862e885bf1939477e3c691dd8462246e1e8871f10df1f0448d480d901a21ba8edc78d0dd61f4e3e087d2a3b3192c8e6485191f221428ebc03b0082146425a51d59a86345c8e9c1791add474631881b0a29300f401f879d20ad21568a48854a39f40bc1f6503d846240f28e6c6a32359432612986de9fef079c15c828692371f4c864891a9feb3fd47fb489d91f222728e5c3cb078e25a27fac6551fe947261e688d4a38f17bc3ee51c59c2e05e479b51c3807a00ec0208ebf1c3605e479d51c19232446640583ea91ab1f0488c87d28ac315843c4484f838e213a433c8d511f2219a8dfc03b007e0b4c1198272909f1e5432286ef057608ac1cd865b049a234c483884ea37b26ac8d9c79d2365236e15d88daa377216443a51b99cde0c1472551b7877609da8d9c03d007e0bb48d951b5923a21528d9c353065146c61008db2a35f01d403c82dc9d9b00f401f810f077e3b328d6c7230d1146ae292887c91b708ac143466b8c9219aa44dc8db120e226a8d4c2f5067d19ae3cd86a70cd5469e1a983bea34b23e446a51a38f961f3c14c83dea3431c5c33c4813920a204c0345181a30201a28cfd0bf06854676469890712250a4e14981fc9ab7366c6b88d310ae2063c6ad519b916620a64848828a317052c8c548ff922223fc3b951998976155450948239216208a2edc5b30bb5465e64a85cf1865176e2de85b9183917668cb85d90bb617746345197a32e31f42f68ccaa32f17bc2f98c5ea32b31ac2fc8cba8bc333142f08c74a327178c2f38c5c8b6f464c8ca8c3d0b6e329a8cac5af0b6230928c9ccdd186a170c64e5191888613d28c7c04f00a20d1a56ac39d07422b52480c90712021dca431c91110c5207e484881e9037242c40d518d87be0cfa8c5c0eb0111462602780510685461e1cb839312614616076808894d729ac5348088a307161c40ac069102a22da8c0d181102522d628288b523032414450517f85b60222420c905108145f654e8a9f011145ee0718088a2f340bc1f55177829e02220b9c7cd0f9e05c60b9802502e145d616991738e520aca2adc1330276156a43cc36310f2)) (q (ReplayFast.packedGroup 6 0x1e22988c2ed0f114c3e0dd81e28647088401590b906464c3633281e2a6174bdc78053098f3619b2983c54f0b2d4c1607d8114a6070cc43c453018cce106a97fc08f01614bf604d816ea5f720a409152f98e061b7c12c866ca5ef067473952f585f200c2978c08b01794bbe04680dd018d1f7e81685250fbd4bb643f887d208a40b43ef52e58f0a0d0a3b7c7c70ed21b0443a89230fbd1da63b4876f259f43948d1d04706bd460610e81e2a283446c95a4db1843e07826d7c0eb20d534ce0209140801f44fc034882d1132048c007842a80b71c9c28486fb00b64b8a488c08d20d922962998574910f467432c44358eda0d7a02dc7270a1211f421a84f10df6016c8d1443580b61bec28487270f721d8c8d185090e4e1bec3dc87630fd6016c23e92c909de014c40087af114a221c3e792e507be10d416b91e6910f014c111847d0dbe0a3c443832d210e483a452c3332359221e040845f05ba0954257484781a63dba281c0d51cd9016e3dc92cf0a121bec393873900b61d8a0dcc71f046221ba02dc6490c9a11f497692ef096e11f4325833325da06e42788911108e088c324864f091e039c96b88a520d63674024845d040e1a6c44388a11b26140c02e805b1b6122966cf8daf1b6634cc106845901aa1a6c281888b114936c68c080d51a5d211e11186490c9e123c6f08db11bd2081c22d8d3f01aa140c450884725e24b5c6d392f3836a07b2978c6490c9a4bbe257845f083506e63be864b08fa139407081b8a5db11f497684eea59f142437d847d0e4e4b3c27787b90ec64bb60708299018a023425852eb9b3a4ba66c086771b1d4b9e6ee8db10cee37a28d1c0e10532468c85552e58f9a468c30c84f0a5c71ee43b152e18de61e3c3e952dfa41215d2481c7a5222e436448152dd8f0e15d2144c231051106e614c81b9219a12bc966c08d0189433622f90cc8373088c029847d259210e421a8089028215d43bc87870f0606e4966841b095d24463038910a5b70b4c1ef52d9836a072296bc25f03c14b566aa83071b514b3684386df09e2095496641b980a6192433690870dbe1e240dc84f1012e4822969c79f25a3106c25552cf8fea1ee43d783570a121c9c37d87630446014c23e92c9259e10e421a808901c2039c16b84f1095e15ac1ef904d0c92106a967c5090e4e1bec3b1822300a611f496492cf05b6425c8f352cf8cea11f4966891109e14b3614c80e105b94b2e1d1838d073e2b2a964c041007612ba438c3cf0462419c4388362a09b1f3c82651c5a38a3aea963c14902354b1611b837ea4b3053492c8596a5871dec1c0529d85ea4a72960c3cd22454afe17e8380a2d745ac15952bd81ca02da95dc0df01954ae639692b783f21a3295ac72d0dbd4ace047816ea56302540b752af81ba02da956c18f1ce54aae087830aa55302ec73952a785ea0d02952c2f507b20df2938c6ed24e14a8e175838706c14a8626e8576a53f01f4172529d87ae4a6e11e8382a337466c2c15299821214f4014816ea52f07ec1a35295820204b2949c3c90456498a948c1711e714a3e1a9927ea51b059c1e2928a979f2f6427c8bcea5170e3481852898e5a10f43435287838e1e5432d528187aa4a02942c76d0fc94a0e1c98904a5031c7c895527f85da428a93ec2f703f949ee1768353064949e61198274a4ef08cc159527584661b7a939c4f7095d49c6204865c973b07741954b99973213e45ce526f86e21e22936d11b0dbd48563d19214a417482c1c052338e5a48ca935c7a320a949a6046803096ff1c7c5bf526783ba19b2932c68f0d11498e05d87210511498636e8274a4bf01fc92ec0830355496e92d83ab074e2c9a92dcbc3075a2b4a8acc16b02d20ddc8ac5259810206c292bc6bf0b35495603e8528a4a70bbc193525186da05c2927c63f0c723e8a926c2690dbd492e0ee92498e0619ca923c701083549161d887d8a4870e241168362a4831cd436f523f846e0dea8c0d1810a0548f604b80cca47708dc85b5239812241b291bc1d104e148d624085a4a46710f4275523187fa105a917c6f307461f4a916d0470fc148ae86e87d2a45306ec0ef522787f210fa912c10f1dc5488e205887b00d1481685584ee91bf1bfc90248d9812a0312458c4790a62236446f910d113e22c42cd84c9031e1572910c147022d487e11e837aa43b3bbc90dcf3d0aaa3d0290cc0950199485e85c8116a1d71bb4875521583ba0c92909c1231052203a902c79f20a947d604a80c6a3e704040b651a18a0e11f4275519181c6032a8c5c0ed035545be11286b0a2d7037c044514f8c0243f629985a4a1d7102432c436784620d9a86bc0e1019513b636884eca19b0fe42214121823e0484009c013101d3b3617f8ecca18b1f348b550b5847a43f243cc7c710f142ae0269212a0fb19248f95075803a4642839d18f22dd41c615e90eaa07b00ec85a50238f9a408a81cc03b20e540c63e09038a04f1f0c81850218f52453a48ec71f21992446029902092171f3c81348058f862012484c6472409241e3e191f4920b1f1c81e49038c8e4682149c051052523e6111918a91ef1c5486b48ef809e4312473c55f215523960a3907491c7023c83848d181ce41f21b1c7c706c5196632286588cf3191c33c41cb806e072a0e6c0370399072601b81c8881b00e4206440b8072102a207c039081d) (q (ReplayFast.packedGroup 6 0x5766cb86290c4616d42e38643079a1c446c98d97070a1e14324864d0eee44ac1fb89230692234c3df868f27ca11bc0ae873f0236106c13386e31a8636342798d7e8c87192c5df8be3174e326c8ab83c722a2247c0a9904525450fde8e7912a8387171c1a581c2869b119c07484a50a510d2e324864b195e32dc3488cb28387171c36686d70c92192c6ce815d0f6e09846cb8d830c52188c6c98d9908de03a43588527043613646c08d2f05620a045b44163923e41141b0401387660ed438393df0ff6058c009416197f205820b1c6490c9601ec03c803b0d62335a009c653176a004c0ae81618eee4f840b0415d9b3a345c9f28181030e35bc8488d428027194c5da826704c205740b18d831b0a0f945d983cd002605c46b741638eee03940b0ccf10366057e9f287be82bb45440d68d9d0f6e4f946cb909127da350c2a38ba280271b543c181530b56192c0ae8bfb1716272c4e78bfd17e21c5c48191170f2a0d341a586e302be058c49191a511a6196432d873f0e82114c1fa801282bb1f0c321864b02ca05840ae8cdb14c229945d78cd90e221b8c1758795069a0d2c3d29117124624848d288d31202196432d873f0e820fdc22980138386036c0094bb58eee1a3c5da87bf078e2ecc678888104ce4fda9fcc6490c9a4faa9fbc6490c9a35fc32a8d8d27d711a420d4cf1a7c24782440cd170302061c6b793c51a85194e1c287b90ca62fe46ce8bb5078e220266bc6d50c92192c0208a8314fe2a1c259869113e634a424e8dd897f34fac0a5807503652ed6324864b17f62fe43488bfc91030d243258d1707da21fc43e9045205a445c5fd8bb503024a8a329c349070a192c01d826727d64fdc6ce8bb31afe0fb4329888110fe21f44329045205a445c5fd8bb505d64a8c0be830a97671b543c186490c962fe45d98cf1222e247c82292a302a605942d58cd6a7ef192432583c717f62fe45fe86911b394fd60748520a7e707f41a153f18bfa17fc62f53ef843e078a8cac7db0bb246529f6cd851afe0c146a14de79bbe379c2aa8d6aa7d74f8483553df87664f7c3f78c00a7bf05649ef53e981f64f9e04790f4a7cb192432593e3810a020c35853e180fe03ac072907ca7bf0ed41c286490e0e1fbc5dd8cf50f2a0bac1e2836110ea4694469864919ea192c67d86d50ff633fc371870f0d22196439f840709ee12542558c3ea7bb056495153db835a36729ecc0ef0a4d4f5e3cf87d8a35746ac1f74cf78f4633da8cdd19b0245205640a8580a7ab1c0c82a53d387f2106a9e8c88d116d4f3e24384f08adf15bc3c453cd836e077a9e5c0e720d94f2617d824106f54f1e339822120a92d2627f84fd16914f160a49090a787039c07784aea7831ebc3c453bf9cfa3c2c0cd8f94a77b037c46c53bb8eb21d3436f53b98bfe17ac5ab53b78dba090489b85a4a76b12042d451078f0e441a9d9c6dd0482090c81153b181d64782960c5ff25814ebe91587dca043191c81053ada0da12c29d5c19b1ce14ea609f812ca74f1e1c2cf902507054e964039326a74748bc87790f8a7430f641c1539f8c1e1fb29cecf6f1f220f947bd539b8e621fb29ccc91511a61cfa9cbc1ad1f41441e2d6848d220d4e562998572a72707449b851c78f4e471a9c8c59f22154e3e87a904ca71b1c0c13a538b879a44aa9c4c1f900614e1e2038658a70b459449390e4a707180485d53818d22217638790f89037180491a42cd859a206c42e537f85e642e4195537da1ca1aec1af537b858e093287cc6e921f14de638883c70edd4dde35087bea6eb10a487885f91246227426143eba3560faa9b9c7cb2621450e116835ea083141c8a1497392e640c61d291da92e71b9438889730ba62cec1cc87d30eca0f1c872891f208a056481849738dca25cc1c287d30ba61d943c88b2d075e1c4455f82c716c70f3462290e492e71b942e985c10baa0e943e9878b0f222cb41778b6312e625c45af8b4b221605a4894870126e207740ea904126e54dc61779370a6e7120489484b3095603a48365371a0ae0c940a38114a6df07743818270919b2334479536d829a462a9b5d02d21c94da613c827503a208e401853678d2219629b2c35321654d8e3c883930fa5499e0a4859699ef1c0c9334bbf977e33da9b0c51f0a52038c27a535f8f621e22093c02b004a049c96f535da17210c29adc443087e428495a5359820a040c3c45357811a037483680b125de03149aac47d0e6a4cba9a9c72f055d4d4601380df03ea03129a7c0df03514d362a480f502214d2e36186d1095d4d2634686b0896b12d436484ac90970bec12083808863051408a41eb8cee07ac21888991095424e20d84170e02424a40cc81903d209ec06253478066036440753458d961b7425853438f4619ca9a0c89910614cfe2a483f5081513ce08683050a920ca45d244ed89da13ca99ec04b008e3ca299dc72b0fd9217e40b885f05994ce60778528a66f03a42935335810e020c2cb5333a63614a294fc083253d47b639891eca6631b0c36884b0a65f1c2493a532d810e01fc293532b81f2045292ec0eb24ba0b92994c0ef0a4e021c17253278dca1e441cf87d2a64b0bb419f53238e5e07ec344532187e61d044698882a63f1b2436e8270a63b1c1c3d087d8a637127c25386dea63304e407a855502454c5e31c8528a62b13540645313820e) (ReplayFast.packedGroup 6 0x3f442328ed100563f5c98c86510cca077c43d86610ca215242328131008e00d403180f3004a00b46db8db9261a104444488451052204498a825901624d6c2a78122a62b38c413a80d901a208cc7ea93151d0d4c36012848f01621274718487b8a9204c4023803500c6007c067806910f610447b5807d285203b471884971fa9199698c86651da20c8c7e988231fa204c4023803500c6005c17f82f3269a0c9c412930d227d4c661918fd310463f447688131008e00d4031802b03c60bfc179934d104a44fc8518017261b033ca34907e86470c8c22588231fa10c8e76883230f6e3f5a415c123268210ba411c02d26010c8e015802d28e24c6441588230262103c9a6865105fe078a033c131008e018c012846f08d63f547e89347267e38c2031c0631f92084c7ed820b1f5236dc6dc832300c63f241098fdb04163ea41028fbb03fe00ac0168db71b723b449808fd128ee078c986865128f607f417c806726be018c7e482051f76508c78a8db71b7204248618f4b054a22360c78e8680cf018c7e4802b05f2084c7ed94231e2a019c012801f002e00b46db8db91fae103c7e994632412421c2ba440f8a920fd498c888d081d51ee0318fc904163ea41098fdb005607fca3b86a103c551e60a69428a8ef018c17990a2a8df05347b553d185f21e223d9c02520d90c469e8858080c7009400f8017005600b46db8db905f20c447d48201041a3eec7ed80630d06518c90487b30f11018e1888fa904023eec1998fcf041a3f6c17c94231e2a019c03180f31b6e36e47e987b30f7a42e47eb8ed10aaa466c2a48fd128463c540168db71b7211ac20d866328de1e22a3ac46b083551c69808fd0a8c71194221431185f207fc0158db71b72518ca3883110f121e6c0f1547389ca031aa38cfdb040e3eec1998fcf28463c54a37c10903223d2a9eac1df27aa078aa31c3531b6e36e41918ed105f207fc01581e30cca199c3c48fd10a6e518aa34c14b1ed5518ea118f1500ce018c079802d0d421ef43548fd7088615247e985552335508e0ff8db71b72508c7e483371f76081c1008fdb28c63ea2a11d4691b6e36e4102820b04263eec7d494231fb5461600f801708ce4612a36c48f28d703940585423a8464d62a34cdb71b721e749ac5467818e3a1aa32c48f092e02c47185463820a00ac9ac8311261951861fc845f082d517e2348596a8bb184c9cd545b889a10aaa2cc0df0361515e36484f4a8ab4d64096545386721e22a28d3571d0d513e04680dd0161513607c812ca8970cb43c45449811e40e2a23c0fb283551163ce82ef215d510e00b801f0111510600a801d011150f6a1e8114863b42e408a4311863a0c443c45421a6b25082a1fc117287b42c485c522380960fd4911543b8622078aa1cc72d0d1150de18c9220a86b0c6484640918122024c36f54338ace50b2a18c46d0286159c2cb530188d64c029e6c215279950be1fa86770859022e0458497014d50b60a19294a857037483654298076039404444cf899e136c36f531788da4c5aa13c44b07ea10ac2058845112550961c383c312094c761e3822d0fbd465e1da931c8bb70ff420e45b78bb616dc8cb85c50b92306a2edc5db0b6d30d661a85d30b82175460d44df89be139c36f429d85220a7436f533f88920204444933f091e02c2a11c665217d50860a18567025907b642481eca83f15b4082812ca83b13848ff541b82920452a0cc4e5087d417e040905ea82f07f401380c4912b13948fa4003912a44fc001842aa82b149c29086fb096541960779064863f0c7c0b054138f421e7c0f1541184e209dc07380b0a81f1b5c324864f1b9202c403f80e703c609c284ed09d05260d02a06c35302c1502e08c8115063605243df5409812a43d29f3d1cf27cd372636b94089b430a6414a833e9a93013403682b705c90c061808da11b920c1c6a440138e0e1ddc00987d8a81309dc8c08274a80f1cf46c9540586a62ed29fecd451ab146c69fe91b11b514b3606e92cca80700fc01d8276a6571b5c3c286490c9e1ddc13a827102ba4caa8c0c6490c9e4602a00c115064d352e6a58326a6570c9c0f14d4b8682351609e932a860705140d943018606352c1808d4486070c0c1828da2a7ff36146c383e71b054ff610682071b3d4fee0a39304a7df009408a53e985320b929f0cd8727bf350c0c28d16a39f007403680b09b8f0c6c5da4db3811a03226d5cdab1b8e080c6d94dab8422081c6d543f788c60fda8c4cd971b32189c6c94cf1827e06a266cd2c71b2d335e07d811880271ff40094bf988ce194a5dac6490c9e4fba5d9c52510c1299632a8d8c911b22344164a618096011c6b249cf8f06192c32685770aea134422049cb8f0a192c32781fd07ba0d02445c6490c9e08840f146538c92193420d464380ea01fc07480ef20f913ce445881687ef192c32685650885004e3fd801283871e148c4415d807a4fa2009c7070daa004c020803b00ea01dc25981b3008201ec325864900f21ac401d803f1b1a35fc68b849d13ee19546ce401382ba004a0b0c1470235057638383b507661fbc0b081c30c9605743dd87b7258e36146ce8d4307ee360c1f284f3177e445c48f90450b8e2f8c5d3817d254513ce9638d430c92193439e8d9308da106c6c6854b09e62e94440826727d913ce32a8d7f04ce22021fbc2611101)))) (q (q (ReplayFast.packedGroup 6 0x198a449cc950ba63372446c6e526c521a60558239013d208e2ea85d318391ed689a8ee68f633a8480d84bb202d1a66384906d096919d60e38fa88cc717042dd8ca689e7421c9134323a27e22dc2c241eb89da4334a3090a10e5a13c20e7c41728c20fec27541cd8a8e3b42031c0631e2a03e43314065818e031425b827b03d5018e6db8db900c604c409981351da23f243da8fd680c7208c7e4806506463f5c03f8063004a36dc6dc81cd043608843d88fbb1f5242e420881b51da23d2c182834f10d2206444641cd839a153c0328087005a3f6c4498583042a3ea40e786510caa106c7e841cf839a153c1918fd710463f6c4498065005a021c2c1821509e601848538f4b1f52110c33a8fc900fe018c0128db71b721a64470883f1faa42e47688305039e05e4123906d1c6113ce032802d010e07342a788930b0608547d48037088619d47ed804700c636dc6dc8e871e96104481a8fd10caa115c27986989d0f3a1c0c98fd89d0f01940168087039a153c44983231fae50648538e87031e3d2a449c1cd0a9e0194043808306463f5c7e9855711263f627eac065010604747ea50a79b6e36e43d684109fab1de43bd879d0236042a449c62f0b2d209e17c810a90470c8c3dd8fd68b0710fca1c8442882304249894323839a153c0238065010e018c01685550aa63f4c7ec843f0b0612dc2688fd508b20c8c7a580fb1da200d440988a101f63b4403284111ed50c8e0e685531fb215547e9802d00ca021c2a79419111907360e68f6b0c7e497c03241cd9faa073409a8fd71b7236dc0988ed102661ed47e442798e0219b20e6c1cd1da203ec7a5827900ca01fc012818f28cd09e6411802d039a3b4407e80ff04f20c8a12cc2590dbd0c8e25b80fb1e96011c032807f00c603cc01283231fa6000c44440118022072a0e6c035008e0194031802d1126210c4118827227e3f4422d8fdb043608841138fbb1f523f240da8305039a1944a3a4893905a03cc0914411882201fc97f925f091e18842804889905a048a43dc1b503d121b601280c690534c6c05848278072114c89f406580ca3daa412c01f002e052423680888a3b118c04442798892116c7ed8db71b72114c13c406580ca051428e944301f63d2c07c8f1501be223228ec08100ca051428e81b28f6b1ed485c451d8a3a18f47eb451d8102019407c8f1501f63d2c012851d1fa60c8e0c9818f06451476032851d1faa03e478a8555026a112441388b30c52161228ec065028a03e478a804700c6007c00b851d01da46147eb80891fa204d4224846100723f4c2aa83f5104e222440785431049209e03280f91e2a03cc97d4825804a102c24780b1014638c2032c66300c9199631a81aa8b07209c2308fd501b203547188e8709ca4bba032cf150cca3f5c0328fd30aaa20a2208c1871c61019e25280b080cb3c5401285830102118422f8fd51fa2519441186651fae3b442a4804700ce3f6c22e8065006a018c015913f10222094422934d08220bfc328865503c63ea2411cdb71b72036441145838b06153c78a882980ce3f6c3328fd708ba019476880f30a8e466a2c1cf15008e019c7ed86651fae11740328ed1006a018c012802d087e12dc2c1886d102622844148fd909a23f547b581870c5238c4a368500905319947eb806501e620a2436c5830cca3f5c03280f3005a209c7ec88298aa6048a2c1c02d008e019c7ed86651fae11740328ed1006a018c4168831227e22e44138fd90aa6151c2c14827887e1344a0c8fd501aa3a1a332c6651ed520763d693588ccb19947ec8631035919963328fd30cc63c5402380671fb614747ea845b029a0194768803500c636dc6dc8557097220742348fd107ea10ac448880f268e208e06a94511c61207600f80170112037c0ce8e868ccb198c78a814d003e005c231808901be3a1c332819d1fb11996231814d0aca18c42cb466390463b42032ced102623c540808f4b00ca05e4718451d88da1992032ced102623c5409b8fc902723f5c7b58065025e019c7ed8025003e0394a14846308d211b47e98fd11faa0fd4414946d0a3a224c422854b08151476a1783371f75044628e84188117135406340679da236dc6dc808b1ed6044471881791e96040408481071e2a209c033802d1b6e36e42a482799fa2106c33187888223007c08885471fad0446238947881173dac768881d10f63c540458fa91b6e36e40be8f4b0212041c13c94430222209e9af8fd6822303b47ea80cf0262011c01a806301e6116489f882502220c143dc8fc884f33b44045881d10f63c540988fa900c603cc0a58fc9060a0444413886d069d09be13786cb04f121ee00f81011e9605e47b58e31027e50a240ec08108921194237847108d63f4c7ea8fd71fa204e4033881d1e29019e2388fd708d63f442328fd307ea11bc7ea8449010200942aa80671122516c414c4b70976519a40ec03500c600946db8db902023d2c0bc8e3126ae02c4743848f1039022e768808b1e2a208e080817d1e95207606a922286473a1ca398fd881170c8c7e9846510463f44045845508a63f5c7ea8f6b0ccb0534076944281170c8c7e988231fa211947688131008e00d4031801f00561994414807d019e204c40e87bd1ed650a407680df1c623f54743808b048e077c0f082f3214d20a600b946f20fd19961918fd31046) (ReplayFast.packedGroup 6 0x12c4020910491631c6421488b10cf91f16014853c8a5f1f1429788fea9cb020c10c81150651538e15b94e181c20b9aa6fd3cd0ce14f1e33993c703bd537646e867ca9b71fdc55b8ab30f3619241e087cf07922e2494e904d0822535ea6b94d985ea4a74299816b0a7241cc0fa8030a9af1fdca6ac5bb19dd44e61e685fd2271534e23e86fb23de50ac25854d1879a17dc89554cfa94a36c2a66c08f0169500687c88e911e136c61778db0a35b1e849e482ef24760df46d8d1ad01f6415c6d88326a35b0bbc9b881e10106087ca004ff78e461d8c7fb91aca46f08d491b54cb85da0744a6154c983f652ac1a3833f005a531e0a0812ca98b1a3c3a054c3847607d40df5099a2e242642d554c18dd61e3432d53198e2a4c62a5fc48d006152f60fc81bea97714e424585a4a9731c2425954b7890243a2834c7830dbd146e28d9068a96b1c9c30184f0a96708dc138484ba94a212aa58c39b057608ac8fb537b838e08b49bd515d8e5e4c8c0fd868f22b952be11b8c02a95b08cc37e86de90f317dc0b3912b0fc21aec35c876b10f152ae0d793232953119421f514d8586453238dc71b0d224c62465c6fd090e232a7a5c71f0bfe02ec7a587e4903714cc40d54a785ea0e02a52c027005605baa51c71f05865286622912aa93f1bb43718c22a93b009c11a94109c5302941d38e28a9370ea411582bd18fe47dc941c853123148ae91590e4a2bf4d8c8af9282a2870bac1c791428243011c090533381d24cca8a0c64b228100060238000a4171f3c90551598f9e4562188c455062113ce22f84f29a9301c46a453b784864eda995c6c526554b4e38292d2a5f3192497c48b18bea22c2907c053241d511603e9304a67f1b9499f53198dca4c6298ec3892639503e3e79444a7a3443c9e8440f889e103a9bac6c5281d049e03b81268ed31c749ba46b78d6e1da283ec6c520f941c638a907081ef04d407b545188ce5142a17c457285d526631b81ac9d0f122c74353e780764f9a927c633249d51fe073947ea8e30884a384869890621a2a1dc21f2875513609e944ca86318b4a1852d984024b62321c6c50c8537263628dc8a92f0d4c99250218e324082978c0d125e14b5e10e92d6908f0354423450381b6140a484c7a512110a4e10b829291cf0ff447348e5807a2392468c22311a1003e06e800ea8570234a155491828a4c129e9c45f27a536ce06e8db2a4971e8c925522788be489a265c4610995430622f90c0a14b00fc85243eb870e0b0c1f5548f873e0b0c8e09326a7af0f6460142f385e64f5aa42c7ef194d43168628ca50dca329ca4287ef1951522699784a104e552168628ca50dca329c3748b01232e2e8c3718ca124be0ecc5ef82eb070a1acc35a83c7290a52221f5c3c307d6509293cc2d324f14316862948d8fea32a2a41d48119414e161948d450685431686283a529154316a4686b30d6a523c5ef9491292e1db417593851746325424090c5232e329a862c3c70d6a1acca4b876d21ca247c822836302a652343708a37146a520c5b087292189525e1e394890f4a328c8e68b612906522aa48d48f17be0f1c60e86ed194252445d182eb29121e9465194958d4e19ac3919493a8c21a1aa48cc1d0de2329c8cb948ca91f523c60e86f12915523ea4682370f9e1f6c35987fb194e1bac650864926ce31543318c950902437c394872316c2328c1e587a521ca249441c919b0796054c05d85ff0349523658086f329171fec6535385878e05949c28362a9131acc35a92cea90f02ec39083d50bfe1f944918859113a0a3435f84c8a29706bc0fd914aa9071c7c1e58231071a1f7c48691db1942520c3b694858f4a1e9c1af8ca3191245943509289124e31542ff912aa9070e341e5871f04621f7c48691db1942439448f9045284a0d7c5d187670fa648bc3728b01194a52063538cf6a2ef088c8bb547f843a097c173431f828e0c7a205c629081509e620b827908354d7e07480b691130e1c9af431f863e0c7207bc55501ee048a007c08d25de000e39a80c48003003c0018001111151f60238135102549ae0ef926b03c1072e0da81caa423021c04087350e4e0b92005c00b01790aa611f82a924214e260289388a8f7038c26c91f4a8f31b2427854778b1615e2a39c73509dd51c633381e2a8df1bf43b1546d81ce3372a34c0e111b1519e39c8522904b05244128114a8cb1b0c3698270a8b70fec20b5451808203a4252808900461062832c22520c9508e04e809b0dbd5066076852880cf03a403353d785e200c29b3c72708fa1bec36f535f85d650945d9830aa69b408c229c1690061102e2298543092a0c46188840aa68f0a749a0c0e121554cfe163922f21df43bc3a1531985861d0298ac46108814c4e9898c690bea3312989c5fb0be231d215ac14503510ab615a86d305594c366858b891a0a4bee3509322a4bf1bfc9eb52478d961f62911c9272255466e2d485ab0a66187234cc69909553f2609f8fc9025a461629d85a4a26b074c0df50a7a48e12c2256c4ad09621c049e950a1a1ea40d41fc878905f600c280dc48110453d2e7a581a4a02f1b8c9b34fdb91da3f56825862a9fa7037c8fa4fc9827e507c94a85aa9f7714cc30785a49e9720e44924f15828a045498280ff0b553a1e014802d0a7205b42d54db98ef60d026dbc0e519bb023c83646638b6a)) (q (ReplayFast.packedGroup 6 0x16ec677881b19aa14b424087cd039a56143e3959b178a1e5c17595992b0e564c43992651a16192c397932eab270564ac9559bab0a5664ac382330f3a1c2474384810f9a1ff455b8ab306a60bb4a65959b0c5e18cc3df84b109564c040559475065200c432490b8ab37206c66a8e8709021f3491a93b520d214ec39a872f02da32142238d0b2a1217ec214863f1f3956661c582c32aa9565e0e9841aab2b0e1caaa52658c8e4992ac9c3c5254556463fe8d0cab1f42e408c54c385ee530aac6c4870c0616a2a7ec7fd29f9562e11f823b006153f63fb94fcab1310440b648558f261b9c42a90eaa4f71e7493d55878ffa2e22ac2c7fd1815560e40583ecab030f0c1188362aaff14cc3c4557d8c024e52aaac23107865552abdc6bf06c555b6389956caaf31cd424386deaaef106c25a55758302384a442c7150e82221447e557383f60d0aab8c3e71f19093e428824eaadf202c1f9556d89f61cfaab5c38924860b1c8d5541183ba55340149410aad30f0c7e752658f522402143c85911a60a1c3a081e724c9559e395868890c70f141758862aacb11a420b55638d921b7413b54d788fa535aa8fc3fd2a99522611994892a3d55860ac8f38a9131c24119864924960774a44551f8c921c0c925951f2a99557e16383eeaabb12d422f84ac8f8b1f140bb555b807e00ec13755598e660f743f6555582b25552aa5c4910e8519b69a1954b0cd9555e014802d02d955561b1852510fa54faaa9c3fd2a9555462348640aa9f145420d554da49633dcaa5c46b082d552637386e31881551e23e84b0aa8b00b40bb5543882205da5cec7a31739422637d9088aa830ebc81d553f87920fbaa9ec0a50dea093aa9dc08300fa0b72a9cc0bb0bea06920e6c801039954de7b98f3303263beaa9ac6f50d8154ce11182dcaa63074413b41cd8fee0732a97cf09033a39eaa96c5471f4554ae7388eff033a3e2a431c797021e0e74431552999ae3bb2a93cea31d8e067472555259c4637b40ce8e00aa3b08dc17783af070148ee1d7923aa9af141c27853b3847a0dfa883d3b3220e0e0294dc731223d45a61ec83830da6447a254c4a109521b7a772c3db25352df61ce94d6839b3b945be81cd0ffa2adc55991690f3a547407d930526e202140ee81d129fa1c248829525220605bc20d808f096554963ce8ab7156605ac87a80310a724132a8ed28f22d32f1466b839d021e17442dd8c4f19de206c2408cd51d7618f431b8fc91dc23b8c2a98ea49dcb2df43fe8ab71566442ca6a4b7d96fa07343fe83af178a043c8b4836d19ae17442dd8c4f19de206c2408cd51d7a18f431b8fc91dca3b9c2a98ea6a2d307343fe83af178a043ca7e870922d253543e79151276a120431b86330c0616ac25884ab190a4bbc3bc853b09e604648f25169956e2acc8b485bb29f633baa79d29f2a193b4e04880b091ef08dca5348cda822023c13b4855919a1d020e6c7fd1a1a2154a7981cc90ab1ff45958d0d1da634145be838511ee2f14177879d10aa0b7c1a983d72a39547e1fd86de914f039c05b4855870a2cac16394fd114e4a745c4822b29aa4ed43018c8524c621541f748a786da229aa7ec5d1189d23de16386e30f2654640e38d0b29fa1974943840708121a3c627932317121c54a58884d10a646d447e88f70e86079c27b86892a231b0c36884aaa9fb546468582c70dc6235c447885311ea52c48fb8b8904521aec1eb915ca9e740ec16f54cfa99e0e02923d247070153c638a87409da72df476987fd1a1a073416f823d16561f3c1d0950f1f060a6c32485bb0ba233bc62787012111535e0878eba839b2cac16381cc9faf075401841cd8742018c7b5863d086207347eb503b87ae40ea9c2d3c729e2105a881c02922053b4e3248b7d0f9e0e14a7987a305de0ec45598ab71a1a2cac16383ef1106214442c904d06a63b4c5c483d72186535a769c6e9045623dc12681e703824e12453cf6d29223b4a280c069114e1402a79c7fd077d53be0408fdd810a06a2769ced31eda151c31e8fdca9b73adc0be8f32970f151c7a0486386160fb4431887e96532e1ca7e8b2896fb547c5be87f329dd2df6a8f83c1295e547ca6d94ef078240ec5be51ad8292045a5bec3c1279246b40f282df2a2253cc1e48ac916fa0b1c33ac39b0ce9086610c81fcaa3f1fdca8f55238da216b2a90c0e919b9538610e94e0aa3f1ff4a6d83c11a0a3434a8f83af046e2f1408782f50706335ca90823707820bd41c18ab7156616ec677816b02d2536487a904d0f561ebc991833f1a1607d434891091d9218dc2d255218ffa0f245c4551f8ffa536c1e083bf05de1e741a9951da92e4d94852951b9a8a0ca2a8cc6e30d224e044669286aa2f13dc25a551583ce0abc156873523e9481636986d70dba4812a89c143025954461e48b34aa1f407ca86c0eb03514d4e0fd9352aa170b1ca7e4b87858e0aec5c35069a0d21692a84c09d011e12c2a83c41102dd5416a7f8788a9b71ff4a6d55039a8a42caa80c0ef05cd53fe201853c921f243c36e85a8a9fb0b0c56454fb8f0e0dc42d551378f9e0e0c3c4841102d644daa7cc2af22a60adaa7bc2fb294a0e0aa7ac1f5056153ce1e48b86a9e34f1c043846b29e1444688881fca9e3077c33654ef8fee0f041e4903b171153b660186d30fd953ae08791e4a9d31ba412754e7896a) (q (ReplayFast.packedGroup 6 0xe845b156978bfe448ab4ac15b1e855a4e2f188ed8f4e23b2b48c3cb29455a3e3d39600ad1b142c221568b8d1e4a1aa76c48129d95a26130946cad0f0514848568581ce0b9aa7ed4fd23b54aae1ce92aaad0711f428484aaaca3009403e8116a48308f49204b538b962d4a43cc3d310f144ce3e791328f431f243d0440d88ae1032845c7cd211553de12094f6aaf31f34abc50898f9a4222a5ac50f2969049e0378126abcb1e9cb2852c9a3ae4b22938c79324e119f63d2867cab6b1804ada55498df6579293ac7c924e943ae3c990eaa97b1b94aa4543b85ee52f2943c6ef250d428631e93b0837706eca1d4b8180a64282032c20700c92d665b78b8108522d62b40cec7030e388aa44c72905a65222b3fc50909d559f627b84b0acf7174c2e88c2eacf316ec661566f810a59bab3bcb85190202ec2f48e7caceb1bfc7eb56738bae1692b38c07d0a4159be03e8522acdb1c4c27e873e90b7227c42d566b84620d7ab34c3f90831599e1698762accb13f43a156638e221cfab30c7cd0c961cbc84553878ec612ac3479386a4db1c9c936561184e209d40e880312c22023c2d5565f83163862608c4fd09fe30425c8c4ff1721592e3e4964aacbb122427848bd8e6a49da43cc8bd208e21e2b2dc5fd19855966119872905a60aba35cd165124e21dc45f85310bde1f9435c859aacaf1ca4158565589f63162b29c43d0af517ce38e85f30fc9594638e85f90fc9593e11982b0aa7b1c04882953d00614e3611b938caa7b104c25543a7874e08ac15e953cac9b08dc16e47a38dee19b63d1866cac7311f4b1c564b8e6a49d2b24c10f07220c2a964c6fb008200ecaf292c8ac8f1b0c99884b308ce149ab22c2ef065603ec9b8564388721012b20c7870b5558fe24096370ef21692a6ec02b02d922bea6e88aea6df08cc9b747c78f8e08b4a9ac4772a69471e38891c6ac7b508c0ba563ba14a0d0aa35c08f28d5219e0e3928710ce0c32b1cc7270a124df49e984aaac6f1c143ec514387a6450a967c3d10e3e08c4967522d87a60e542fe922cac6b14cc8265633a84605b2b18c15907a6058c872539fa73e1b447dd562f8e4211dc474562d8da609d2b15c6fd04e558a60fa833eac4f1e1c97a848b0b5952fea5d94bf0b4958960fa94f8ac471bf413a467d8e2e19f248dc397045a1bcc48d562189023eeab0fc70303c558761e7915eac37037c0635619842e0b825cdcb9b172d585e3079558a5eb0bdc97a5615878e410ab09c0e311b1584636e848b091a500c018560f8a661f343ea926f21752e6e5db84fb1735583605a94cd012616aab05d31d109919b67eb866cac130c4c3c454ed8a66183c2d6538f85ea44a495283d9271e53b2b03c03f007a0caa3d0c7a126215816399939eac0718449cd56018796570aa49c3a129254a4e15d92928d3f1c8c34f5493874a2c6a34fc69f2926415265dc5fd197557fe5628b1905762ddaafec3a507162ffaafdc3a5073a2ee2afcc7270a121d8a35bc7c30d6d570e38f90e4a82b4544a0a85aaa6fb1424ae195469203043c05d8e4a8ee71f34394908a8d7b21cc35e46b78d6e1dcc48091650d7b24849be46b78d7a1adaafbd5f70bfe17dc63555f799be17d463e51338e5244caa56c729295957d610b82dcabe71f2c3999132abe3202ca9f55ef82d605a487a55eda8465622af5c7cb0e66422a438c15910e156f6ade8382abd30dcc36f54d38a12534aaf3c3c506bd562e17a911f07b2463c9d34363878a0d8aa0ac5390a76562c36f52c980f6010401d8075282a4b22aa3c6fb0a12551aaf2c50908fa12baaaac38b2aa92b1616382c31589578e1d994aeabc3056479b55df864a0c7c1955543a846550aaeec1851c11576e17a83d92bb30ecc91f54cf8762497c8cb87a107620bbc3ec86cb299d487e1ed921eabaf1cac34352758e0e004c93a54f1858653c2aeac469083d56461e1959111f9574e16187150e853f5e020803f0ce519b67eb866caba3175caac55cfa9f207d488455cd847a1ca416991fb237e1f341eb929d055e05ac0b481f521ea4424a5655cb836e09caae4c4810961093e379922f057608ac1278914ab8f04ac29b810aab8b1a7c99155c3a85613baae0c0910169553e258954f096556fe36a8788ab7b08dc1df55bb8d424a22adcc2f30f1156de24385a8ab6b162c45255b39a8a4d92ad8d0a5065156be3ce83530f7d103632a840c86ff08f41c1837f05f60bf4a7d86d1091a122ca7c8051006156b63bc87bea71f05a42cf938eab571e7482655a98e6a13c2191c4550645569e5908691164956963bd87be839b174c0e655a389ee4cfaad0c1592b0156464059590ab3f1a3c991559d80a2014c346559b8dba09ca9d0d3a112f9564616183eeab0f021c0fe4b318c1244ba569cb3105762b4a931c3c924c556160db8342ab0706dc0fe556b858654faa7ed58312314e86381866ea6f70e941f6530d8e0219ba932c23705ea4e828b4c2f522d12e2611b93d6839b20040e687f72b0a1f1cac894fd0ffa0e2c2dd8cef1036335429681592b0e2cac374822d171209ecab58bc50f2e0bac1b2887510e62144932937b261955ae3fb95910ffa561c59582c7039a561411686e9077a05641c5956b10ea214412681c124f555ae3ce822d0716490c1b283c105d20d4c6a54b8996562e241e1956aab0f1fdc3fe959129fa) (ReplayFast.packedGroup 6 0x502cb8f832720de08740f080132e7604f4ba082d101121ddca2688030b121efaba0c785231b192c32781fd23195cfe0708da105c95cee36b87850d8a192c327973a9b431e146d0506f8f0a1ddcb8f832728161b5c32486c52e7e0514b9390a520de09d2b9fd71f27fd5cf6324864f04ba08740f057278f0a0cfc1a1813f0d9a1b5c1ef934f05615c7ea0587850c92193c3bb87bf2e7a004c3fe81e1214a087419f971f0685501e6ce94071b055c7e04180870daa1e0c36286530b2e159c1ef85a52e5a50ac259971f2e4d5cf63bb87bf06421b3436a87830f0a1df432588030c72164c2c5862f241e16946a9c65309d64c4c6a94dd7867a0aca6a9cdeb1aa6375c2a5834aa8171b543c187850c921b14327877728160ebc1d881e1214a021c19f836d10061efc31c85ab0ca612ac61a540b8eee494c3c286d7070203eca05573ba13a4b92b9ad7352e731ff4b9bccff0b8e32dab9ad70510055cce07297318c7a478220ec6d50c921b14326846709621072a04c101281145ae36686d722d6443ab97c1cd06955cb636686d703de0ac2b95c1cd10055ca62368526ae4f327c2df8c26ae4b2f140878cb8ae471ca48fe40eb81d654ca8bdc46d22f519f68ab90d90cf95c862e686630b8e3272b8fc5bb0b8e337ab8ecbab19662c2465b9519195d56f6ade837ca8f31b0ca3c571b877e40ea827c07700ea00f401f807b135e45f48278a48ae331c0c3509308ae1f0aec1638980ae1716d457f5457a5ea1e228a3c6ad0d5e02224dbc9b72e161ff44e849c98d86515a4dbc9dd136e27242dc89be936f26dc8a392350f0e5c3ab8bc50709d926de4ee85d5136d5c2e310806f00e6165c8a3970b0b6a5c344e4570f80a2013c3dd8342ae1b14cc91a570b8b9626dab83c5330af55bd62999712ad73121cb7a54a38e6211f427a539f80e601bc2cb51478c5e27442e389be9c7b12ec79e4e3788c611b427543ff8e5e07ec1ff92749c5b0e74a5146878d461a1a663ce2d1c7a0ccc71b4c138796451a5ecd39f17b25c3460996b9198e17f46684cc78ffa331ab5cd70b1827304c6868aad155e14cc2eb879905ea4134b83864d0c9e1b54b5c4c138a66304cb878ccf02d205ac2f58a87151233f487a97118f324132b87cc130bd617fc63c4c138bfe206c2998ce518ae1744609570da73e5c34b88970eae2b0e948e45713809e014c2bd57118bfe174c6848c56998f17f42f58cc6ae1f4e7cb8685fd0ba6323ab86c5d3196d5c2e65b8cd30bca073467f57098a0e12d2b83c5332b7d5c160e68cb697db1c248204bd9a73e30245ec85fd17d92f669cf8c091a1217fc5ec570385ee1e229cfd39f2e062ff42f285e917da34245ec5703ae064e7e1ec939ea72743d43e6879d0f1214e49c98030a73f4e7cb8285e90bf6331c3ed81cd191d5c16b8397050bca3192b83d7070bae4e6c63c5707ae0a1f6c0e68c56ae0b175c9cd57038fb607345f15701853a42aa7a5c3d51e951476029851cadff11f425283f909dd4e5e12190f2a52f1c1c3ec514b8a3e13e49cb480d82024ac2216c2f503f64a7494b914b067e050494a428ba84a2034a58400b80d2204c44c8821001610b2142c28b0d760a12b7ec397045a0f44b7dc71f10dd5be62858640a5871c1c1d9823725861f62b7bc36d06815bd639884f4ade711f4ad44909a22e436448456f188c2110ab77c7a70bfa1f92b76c7670fa543563d490d4ab731e743e686d5091a56e2adfc7cd2b7e16b2abdc52d0f4e1adaa72c7a50fc91ae629c853b0d9253920b2c3c70bde1e9c298838b02ca166c35c957aadd7038417256c18712557a8d1c22d072e0f1c437c86f2d821d9c8d156c1a1ca1d9443755e7845a0e24af354a98dca1f4a460c8bf124a23048b296c087ff1a3434483ff29515ba611081e0adcf0bec1208382a6d7024405751478e3e451c890887d0eca4daab72c18f1a8a3bfab71c2491a2d435638c90d4adc31e5c087830ca57f046466b92beabe30b0caf84b9d875e54741778b9d27f64852b6fc08f006155fe3e6957eadbb0704938489b91361322b6dc79d007e00f419445e18bb21782aefc79d2bbd539624684810cd93fe610a94e48a7b120429e4ee19dc2152c7fc56d99cf6066c784567f88fa59fab6bc3dd2c05419e29881670b350d9e0b3847920ce20dc88690450b361dc41b354fd874a53f2890d22f2242451ab6ac465088149e637e9278a6f70d249bd56b7ad6e0692b69c48109555b460e68cb2ad9f073465c4c758bd231d2750cfa325763a82b66c13f0ae95b2e2fb85fd190d5956b2a8c24887310e427556c98e3a1c7c59c54b5890e52d2b63c70909555b16388871f16c95b0e2f596c1878e10d2b5fc5eb2501437686e912aa57310f4b299233257204ac88d4435a2561f8435d8434ad7b202443b528592464a027facff51f651b063e1871d08ee1b0443a8923250a0d7a421c84310d55aee08e81e7115f22bc2ae56b982d64d32b5bc15320a55ad6388912aad6713f4ae955f1abe22462b58c72921115abe1c68878ad5b121c2d656ab8df644cab53d601208e5602a9cc3c92a7130161a4834297f72454469931897c32f845fd96a70ffa30125f0c5c717c15aa639884eaad4f174c5f051f3812a47cab52c7110bfa1e9c3ee56a389d65a862318442ad3f121c30885a4ad3b02540b6569b804a04b2b4cc711058e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce4400830b010211243b6824705a6443c8d8805b0d3a238441f906b1afe072c6c0405b8446021c162940506a620043dd8761061602043b682d3221e0d2432586eb0f1a23e4835805b10ba2e0c1e494fc80b7192c67d8b7b0792016c6c548f98572291c5c7839f11f1291e15c838d11f31c6c3e9485d8f7620041ab94050dae1e14835918900b636041a383830cee040409685711b1d1db615c83490eda1e3442e922f23b60e7c56b485d9232202c42e8ad707460fca42ec91910160e7c1f9476d8c921db2185c08706a6088c15c8349058a19248f388f905ae0b6c887830b0edb2ef4590839f0f2248bc38dd56f12310c2e1a982c50c961e341858bc1164a2e0c349d22f250652c2185c7bb010e0d4ca0282c50dae469c185805b18050c2e9658d86858b021c34786491a0a192c68586950d262acc55b86cd0d8a20041858bc506a656bc2c9871b0ec61db49b68bc50f0a1ddc1948ab51562360c6c28d43026e0d3c435913f058a035c59582671a2d1db636686c50d1e1d8c3248d0506424db49fb471b810e1a3c55b8ab30eee20041858bc50b2656bc1a987852e7a0ca433d80f9283519ee3c2864b0c9e0d0414992e48cf329946bf4593ab5e0d4c3bb87850c92193c19383250292164c10e81e12e760b6c044858f28990c2e324808710021a3c36b86c505fe0c2c33c8bb506ae19ec13881e516560e6c6d1467ba17a0e746c3467985fe021c40087770f7e19e48c092c7060119e604385938d9a1b143b1936d27fd11ce36b86c525b609ca1a5c6d70d8a09cc16982d9221d016e324864b0c9a35fc6c086550cee36346c7845f2182016c20c430b85fe1924682864b1a16021c40083bb035a0c2c5da8d7f0caa36341a5833506660db46ac8d811ade064c0c786771b3234bc6c784e521810d2e1dd86d70f0a0e0c84697251a850c2e32482ff07761e14185836d06820cfc83190bf27d90c2e34786490c96342c3bb87bf05fe1e0c3c28d6f02b633bcadf83f7258e363c9f68677217e36020f2cd05038e2caa0e2ccfb0b6633a2043c0870f72021c1ab940506a60d542c9862106925cd40f287bb0ffa073437186cd0dae1924362864b069632e4b8e8a49149a2eac5258cb3148e36a46f4839f0f1a4c9c38781c5122a244c8d288dd11a6219432c871b0e7e1d04203845516d213dc15c82cb04e60c2c33d867903ce1084158847301ba0222185c76d0f520c2c09c881490ab0f5c1db4593810e0d4c40180132e6a1924325859319ea33ec5dd95191639164e2c980870f721eec40180132e6a06b46ce8d9718860b1c6c180ef0c52364a2c9c0870f720d5440180132e6a0b9c8358d83058e310c6ce45899a8e15246dd446b8436443a043c64b0c92021c3db8deb08d64f940e197350daa1e1436287770b26004c3fe87d910ba23f4405885506824b941e0821b27861ac46998c4908de12ac16385890b862bca42ac08708d6192c32485930ffa1b14818801310ba23f440587b71bd64f9434781c32e6a1b5408e8d030d6234cc23784ab10aa31249578b2920de362a42ac6490c962c7467a8cfb195230fc163870f10a94abe62483e51b0941be36286d509561ddc3ec80130d9a1b5c1e0833d05624f0c9578c491a2e0b1c6c6849d15e5340e043846b0b261ff436287770fb240c4009885d11fa202c47888350f6e5cd43c2821b067e0f04837972d01724f0c68191890bae069a9e1c3850026557c58e506f810e11ac2c980130ffa217447e880b0d8a1ddc3ec83850f6e4f945948c492a7e2dea818cdeb27ca06ca6f5c6490c96354e040807f0d61340e235808727ca1e14324864b08de1ac403f821b2e5a0cfc1a180b903620f0408e81a70c46365a624cdc50c52360c8c58dc090bb192434797350c9a2174a3a8c4890bb19243258b2110ba340a624c6d50d8a192c3718d53189212ac27b873f0e8a1c3c1638b249aa71b8c6a98cfb164a13fc16387449aa71b8c38793810e7e13fc58e4c4998924e045794593810e200c2c996cf0c9619243479735039a2c246578cb30f1a1c3c9d145ed8c921934a3a459390065b3cb9a85930e1e200c324808708d65cd40e68caf039a1b9434786d50dae1b143c685ed111e530432c81c1080e09c41c294a9122a234c39f84f70956125461345ed922640c22c9c8030c965b42235c64b0c92021cb9a86cd0daa1b14112916f2e7e0204237846508d60b9c2778013100612ac0e68c27197232cc62d84fb1bb634f426084290b7a378c6498601193d16261638b0883cb19240e68cae810f5cd42c487770f7e021c0f287fd27b64fe41a586d50f0a192436285ed203e42f46bf8d8d0caa33d46a9833f042e0b9c07793c30b26364a6a9c64b0c92340c36a87830c9e0a4c6c086770b5e363c67183f70b4917b6b9a858903ca1ff49ed8c43058e17b2621c6490c96569a2f6c1ad1b05164e27f8c4283cb1b3436a87830f0a1df4325877703c9162636686d50f061e143be864b0eee004c0f2c7bf0b12200c2c986390c5e483c2d284eb03ca5cbc6f541e5839a324c62d85ed193d04f607282b4810f1e14324864f027a078c85f81e5010e0d0c009906f020203e409587850eee1df4325920f0d9a1b543c187bf100618e431785ab1aa541be3278649027a07940098785217e0d0c0f18083025a16263bb87bf0b16200a09ec03f03861e14324864f0eee) (ReplayFast.packedGroup 6 0x12ac4214a478c9e193401d96de9367085c14a910e90bb0a6446c484382fa061c6bc92ff1a3d20d607290849013037c84241c9869e210c0e443278f0a1ddcb9e832723011db613082de8d3b099ca154643844a1d7435841e9840a07a22c9cc45222d162638887171645145e0268051056d11ae04181a8856b037c15a43b99ab2063c697434b807a193c326809501f600c218dc64b0c9a110c306844086030c0465485d31a010c062e685c71971092e68f8d250a9234420e2c2232a01070e18c816081d719e46ce40878b12371202dc05b0ff6021a05fd44120d9016e05f87b9038a02fc1a98bc506ae0d54a0280eb00b6021c36686490d8a0c046aa92d51ba2092c3b194510f7637640e18de88603071405f8353178a0d5c1aa8ab701d6016c04386cd0d8a05741809437049600943b1831b01d2510a18dc0810a2e02c2180c6d70f0a37441c083871815071605f940d060203ac05f80870c9219341aa835306ae5144185824b28ea0712185c6cd0d8a4b8a180c0eb007602fc02d80870d9a1b141808d551bb207141a9824b0ec61eec40080e91bd215245268ca923ce145c34e424b81ce0984b44824b07710c063dc80be84974a74a9941e586a60eea0e2c05b074a37420e1c549197103ae07580bf00b650141a981c501d602fc1a986c50dae50148db80bf06a6016c1dc8b2b2596070a0e2c247077207141d181c38f723742078d1bf12c503ae05f805b010e03ac0e19085017e016c07841c385ae5c8c06f80f18f723672075c0bf00b6021c078824703861ee436686c51b3a03ac07687628387091ca9981c3077e0c5c84281e19a2e360c1248d7e8387421468b8d870496360a078c0bf0dae1b140788385074a0e745958bc504ee09d418d81e527bd03c605f86d70c921b1432781c303ca03c45da821f03c20c5c13a41e582965432078c0bf0dae1e14362827301e2300c1c081ad066a4ef431b8d5f1a6e06746e641c3817e016c36b86490d8a193c6ce8d87044e03c41d781c303c609ca0e1c05b1b3a1d7404340f1a34e02fe02d87830dae1e1432486c50eee02fc07881e527fe0e146ce81c304e60ef46c28d8307ca0c2c6c58b2116560db41eb91db060235bc2358ac9121a04740ad8d81050220d458a81a70bae56fa0e1c0f103ca02fc9ff834b0076070c3c2864f0c9a1ddc0ae808f065200c41dd81012ded0d2e07881e527fe0e141a580868a33073464f434b8d9a1b543c186490d8a16ac1a58ce319de1bac3c691db0baa173448a8c3719be469428c938686971704a6a8cb8861f0734584430badc635fa180c7850c96193c1a092e507ae07f410d8d9c83cb02fc02d80870cf60c2c3bb8785064a418c1808bc5074a0792185c67b01e202fc0438785061609841a5833f061e0ebc1b6906323a911268e98d42861f021c18580bf08910c2e33d80bf0f0a1ddca8d83be83cb1d746e841c58c922cac5e28c0b071207946d1412585620f7a078c087100206b205fc03f010e1924327877706161efc44586af2dd21d7440080bf01e20c841d78267035a070c0a8812521ea071404a8592838b1b3436b97411bae0ac2078c7850eee0c9c0a293fe817f021c3bb830b10021efc3ae86490c9e5ba435786ad038a00fc0e186d70f0a1b143259147017e0d0497281fd054a03c413a942927fd03c613381ad01e102fe3bb830b0f7e00fc04381c3228e20043ae86490c9e5ba435786ad111607143c2830f06420ebc133864321ea1db407880bf23191db60e19727067a45aa321c1010b2706b48ea430f807e1e143bb832701f20c3a185c1c5007e070c04386cd0d8a1edc3b1880123025cf42c941c5810e0c2c0e284738c764db2185c777058b1d6c3df41c5810e016c3ad8d9c80b7021c36a87830c961ddc34782c500b61efc2be8801061611cc27b876110ba190c67d936d1b0a360c1f391db122e202431596730389190e04387770d1e1efc400803f08da070c3b686430b260c84133936d11f3350c470c1871a2d1db63c286490c9e0784852807f0ed9190e23687850c92193c0f190bf0c861db604183430eda06c4974485d90ba1a3c02d87770f7e021c239880126d921763bb868f00b60c2c9fb87be8e37129420c44738616021c3bb868f00b620043df81c30d9a1b143b1867b02861c6c42e93f908e52176324864f007e08748bf81e088e71b34362868f010e11cc3b1476d8c9619342b484428e371a3c02d87770f7e1b3436280870ec619ec0a1830b100202042c78469036219e433d87850eee4604b9e944d064d1a762e285c9184d11ce85e867888931e1416982d904c2443c239833e861f43d4362864d26d202a481f411198fe4d8c570405b8d1e1b1404386cd00b61eec1a99405058a0c2c3c686eb0ec60d2436b871b122a244c8d288650d3a0444224803b135e09cc1cf89631492071c6d3865d0a920c3a088c04102211c6e3c686d70d8a48bc8ed8385073e09c456b444986160d2416284490d3b1e148c783c129f91126224868f0d8a021c366805b280a0c2c3b191e701da19e2224c0870d9a1b14347805b0ec6119c0408801280a0c2c83586788617021c1628649100233d42e28cae8223192432684670222479a02dc2b906920b1432483530616016c4d78a9d073e1c6c8ed430b8f0a19244d98a9f231e0e7c1e081cba382476a02dc353280a021c3478223058a)) (q (ReplayFast.packedGroup 6 0x36642bd8557199a295c33c9177043a0c9c0a4917a849703d406b80d101b2000420386d50d8a192c1258631062218ec525862d1ab234bc6c18d8f1b322b844d98557093a4bac2598c2a86230364188463186221e0c31d862d1a5e2cac2bd43118c7a364a125c0f501b21e0c12585770aea181c59286371b25092e07a80d701a200041258631112a22cc4208d590c6a238418848b38002192c6cb8d3f1b8a18d457089b311c24b9c24e8c2a912b000420388918daa1b1425948418c42035c068805d00c20004324864b0c7e34bc6c18d8f15c226cc1fa855525d610bc6158ccd1122102445985808c63092c07a80d90002101c36a86c5095e359c6ed8de10aaa37840008311893a150c60c424b8c4203d406880d90002192c3268a4b28c6111c6b38d3d1bc237942728de30aa6064c6bd834b1aa2152442040f59a2e03d469083110c62348c06a824b1a1d18c631d89ce8497344c07a8d21062218c43108d170c7a00042038d271a261e0c325864d1a4a15d42a994631a52064c68a834b04962102318cd17019e18d469180d51a1e22543188d14939f292c332c461139d0c4607a8d210c9619341888d2715ae292c332844695af03d469083111a4e0fdc68b864b0c9a449c22089cf0ccb139469180d51a1d18c60678191031e34746878b2b09ca348c06580db0532346a188c0f51a42345c06787830bae0c448f0857486231e143be864b0eee449c90740f59a26199468880f5062218c456b819d1a1d2b5e2ab800107ea017403080cf23ea12dc21588991062048a318c1931a290c46332800107ea344c68b805d080e349c5da8d2301b6346c5de8ad70c4218c41258d25092a15541884bbd829619ea56bcad71a2d2ed66938d170c6a06b2332cd131a2e19942ab85551a4e34943188d17028a2b5e06781b08ccb00041fa8d130cca348c06a8d0f0696345456b81931a4d2b5e68b814500ba033c000840b23a23492332cd17028a033c56b8d0f01a6346c3328ae11a52343c21086cd0daa1e0c324864b0bae13042bd84f518c2318c348876118c92b5e68b8d13069634540c98ad71a4d2e0e40c883c96571354592c64b0c9a4c52570c46f0e352a76324864f1b564b5c8d848a181c22172420c6490c9632346458c890d2220046474643879a2c72218cbe310f2326a20ec7850c96193c0fe82a506810006218841d0001161e3c2834080cb174cb3c4001800210c4324864d1a5e51d403241e18c92192c321406597f236745928d7f041a00dc02680411b26116c2c393f91b2e01946c194071656036c450884128fa356407c90f5011a078419b8d81153a4b62450c0db11424fe46cb86290a0a123c24d944f1a2d01962c38d93009a0104327864d15c2036468b808d006203e433d8587009a193432780411b262b8406c8d17011a00c407c8d5927f2365c5928d7f136636040da80e11b3a116c11190a908be363c2aa806495c32c944d985871b0201246ce8d9308b635fc106803715c2205c4248d811b3a083432493d325d64bca570d3f91b2e04d49fe458791f2350c2c381391705161e02680411a86364c2c380db1b064b3414c88b7281205f46b748b793661e141a345879b3a2c946bf820d006e364c22d8ae1227e22dc9fc8d4308b6365c31485470b0d2b86324804b15c12e0e9fc8d9696571ddc2be87be964b2c943bb93f90f7d2c965da8dc7062e361c0c48d429647089c854488b8642222a590c06d036519963328d2695af051456b4ae1a7a6363a3afc0ed03511c6e324864b0ebe45ba224c7390d61019e3f5861a800302e421886cd0daa1e0c324864b00021c6c6b7844900ce364c2d5818302fa361c6a193f91b2e18a457084ef1b1e12ec0cb8d99032a05640ad83b917aa31ac6368c6f20c651341d8860900b631cc58ec6eb0f1a2352570c0b90d9a1b5432590c1219a13c42b883b8889335bc324864d0eee345c224817f27f2361c0e194750f7d1c6e218841d8e36107256bc63523151c6e21880e51fba194a252c4a5182a170460744a58b7e175463940678c921934233871a800302e421886cd0daa192c00084a515ae023c03384f12182210c56b85ed0f06192c21886cd0daa02e4047806709e243042bd8db700262b84325843121824fe44704ae18d9a1b5405c84f10f06169462e85c118cd2b5e218841d883a194a54fd1932329210e4218de30976377a470cde711c215442a98d6491c337742ab8d688d2b04fc94a44a580022b8405c84310d9a1b546cc8d43094a13c46c984bd0c9643046a184a51b26366436a87830b4a061c3128d170d2a554432945ed809e17b234ac783153e286c2bd85ed8202291a252c6490c9a119c20c84a511c100062188bf9293210c49fc80b908621b3436a864900024f4c27740019b26365c22c8ae11a8604e456b80d508621e0c324864b2182363c25d8b1d148e04042bb8d590aaa318463185ed1b3a1a540004b1d91f22b86570843095af364c6cb80b90d9a1b54027805315ae356427791991b1d2b8607d8653010a045254fcc5f0be231aa421c4bd0982376a218ca9f086218fc6c644319b1a1b1436a84ab1086353478a9491086230d46bc8025002602d40c08d1e95af1e0c02780530aed2b260269268953f06b46c64a9d85fe418a532d3ef20d90d2e026834a9497192c32696f0908736340d681871a3e039436a86c50c7e) (q (ReplayFast.packedGroup 6 0x175caac8a79059a0d741e9817703525582166c9c5055305bc94e41ed80b2022402085d72ab20f041eb81ed138a29e42fe85ff0bd6293c50a8a63224a29b43d287170ffa29cc1c68b1d21ca29a448f8807236619ac4ca888d14dd0a863ce82ed2c0d07b602c80890bee07b2125c2330e0e500a0f6c5d72ab2177c0f4ca8f0133073452440598bae5564027804d00a6026402c8a2b20ba121c53e85f10bbe297ca3b8a9080b3175caac809900b106d6028804f0f0e0d1a07ac051009a1b7436882b68133026407a80f78bfa17fc50940f580a6013c2eb857b0a66029e2fb85ff142d0266029804d0bae417424380990bae014c02785f70bd651dc53340998bfa17dc528405980a6013c2eb85f50bf629f4b838a5e80870fd40348899260e10aa008c65500221032002c049008a4cf47898e5d013200140218e0700b2029c37d8701214a01547888f2d01ea3c64124895b12a603dc32a8f2b09463c9a07ac0e12c31029e04c933d014e1bdc0da80f51e56012478980590132029c37b90a51e22010c7038497127627e412486551e321d4c79640f580923c4c02c8099014e1bdc8528f110086381c99e84610eb21d44b348f191e5a3c9c124865512a5029e0228e5d267a029c79580d781c603d2053c0a71e5a03dc06b40a7814e01640218e07000a02640228e5d00923c4c10d865f0cc23c9c78884971276092478c80e105c1035e02c80431c0e256c0528a00814f01640218e0700923c4c99e90a500aa3c4479680f71532280432a82a12cd23c9a02cc0431c0e02640248f13267a1c2437e870300aa3cb402c846105423cac07b8a0080b3026438186fd0e12011472e933d2cd23c9c02c8f2b01c6035a02cd33d00923c4c04c86fd0e06015479687090086381c07b84971401010e0028099008a39740248f13267a36cc26a8f2b00861c2413586fd0e063c4402a8f2d01ee07a454c40558436119434186b080870114a158e5c800b011472e80051c0e03740214005800a091c12580451cba012478982a51e4a0a5478c82491e224f3418b83e51e35010e0028247008a244472e4005849602640228e5d000a381c06e808d04da07b4059400580923c4c0f781fb2ab2011472e82a51e4a0a5478c827b267a001402a805900860f947858f1b01be052c154808920fe11841508f2d1e56029c07b82cc85530124025892b0cfa24a2150c46108be3cac24b8f268497012478980451cba0a9479282951e320f8c79141ed80923c4c0fd95590132012c38489650cfa255a0f4c655036b3c9c22f96688133011472e809901be3c2a04cc0451cba0124789933d1ada35ac0da809909ce42aa07bc0f70e7a3c6204cc0c90052009c04b80990d0a561c22041b5808a39740248f13267a35b46b582a10552137c06340f78e72012478980451cba0a5410b96ea81eb118406bc4d50a45028e1e683c5168d021e963879d0639017e3e487cf0775017602e900d0976402a02ec4c1097a4022006c05d001a06b46ac400d80ba35640068001080e1b54362863f1ace035469584ab289d017602e805f0c7e06b402e4061ae42198c449405f80ba00340678001080e1b543c186c509564af497f80130b5630d202ec00d0f061e14324864f00ba018402e8d6f010e003406787830f0a028c00f8025021641b406b8d8301ea07b42378b2305820034043805d1ade028c3c187850216033c012906d01ae360c0698d2f01ea35fc00f81ed049636040da8b2b1b1e091c02f8d8503d22064424883d105e4b6407b82ff19b107b6000840701d607b2125c46f043642a420e41ed8f061b542d586490ba6170464b40d7804a35bc05780d6814700340518d6e80bb003400084070c92192c32781ed1b26092c523805d00a2014c69780d31b064b5c57080eb25d62a52125c00d01f60c0c69780d30496360a181c00103da364c07d8d430a961e0c04386d5165651ec6c78d990b4a15ec2ab85c1190d092e6a196890312361a0f6c0cf0495021e067808703da364c125c0d501b634bc6c1885d116d07b600680cf010e33740098001080e1e14324877703da03ec6a1854b049632b40c48d8704ce03ac3de832927da2ea20f6c64b148e0174039805100a62a9469792eb01a61c6c6c14087801a35bc04380a380ba0ee2043c0871ade00340678001080e1b543c1802520da004c2d581ed0496028c3db80ea849700046cb86350a86292c64885551b1d07b601280cf20da03d613380d78306361a051c64919c216d42cc8cf30c5a3662043c00d0f061e14324864f00c3364c06a80db1a5e360c046805d28564b5c085824700c235fc4d98d81036a017c06782ff17064b62030c1610cf5017601d864f0c9a2b22006c0f501ae092c18886310c6a292c0068dbd1aba035c6e285551b06033c18180d701a234d40678001080e351c0438179014635cca1384b723e9003633d824b01ea0344067800d136641ac697400d8cf618c457083110c6a292c125805d00c2017c06780010cca41ac6cb8d8125d6363c1fa8555085e20ac44b800d03d9199633d824b019e41ac6ac46358f0619942bb4631849603d406b80d9019e364c6e0906b0cf50c4607a831101b2364c06b90a11b810c4612580cf23c211b412580f501ae03440678d2f1b060c4426c87610a4d0c465958ae113664bac6ce8d8f009a356423680cf0002101c3c186490c96) (ReplayFast.packedGroup 6 0x262c1c282b9078e164a297c39d0ea203c43d285890dc2107423287930a5e2aa44ed86e30d220f1c17586b70d7a223c29f86588a5f03c438b87a50b12119420e807700ea00ec01f804100f201ec02c91571246247c8d288d30a5e1b8c34890eb0e7e1d0427b82b9096a20f449c452f883a1e4c322882f05d614bc53785d110ba27fa3a8c5890dc208f407887170f4a119420e807700ea00ec020807900f601641eb91571246469446e88d30ea22aa4371869121ee1d0439f90eb03ce0ae427b8a0526960aba3a8c0f100f201dc03a807b00b2455c49188dd07ae4a7411e835d0f4a1624232842f105e0b9ca8a90f68dc346fc3fd895e8b1311942c4839b0dc2071c123841d0ff63b32370c58908ca071c370824700ee01d403c807b05ce016420e839b0ea24b8455481c701e2225455091571246469493889ff10ba1ff453785af150d225607893230d1e4a1c46785252286275c449c23d07ae4d4a3a8c0f100ee01d403c807b122a24348d2902d250e1a3c44a46e1848e107403a803d007e010403c8739058e0b9c342cfab0a963b2a2c4c24708ca107403a80790b1226ac34282e7134a0b1c370898d10ba1ff44ca85af13351b864d2841d00ea010403d848f08121ff44cd852909fe3f82342c5890ff626aa2c4c465083a1e4c917890d205a16244d280f100ee01d403c807b00b247348ab89a28b1310743c9922f122a234c078871127024e8cacf89a288cb1074078803f008211944d083030cd61e6c33886651356269434789310f1e1c449d1446581e201dc03a807900f611942c489510d0a08cc38886e1153610bc4e983c700b244ac38dc91f208a564a370c0f10e2201dc03a807900f64c9c3728915121a234c816805922ae44ac4498a928b1310743cb80f100ee01d401f804100f201ec181866b0f3619c433986a10cca1b844aa895f0b121e941cf88f488cb03c401f80410e361d44478902d12520c0c3cd86710d422a8c3d2846492531c6c54d89290e362a6c4a989f7083a188403b8075007a00ec0d9810f014a37e23a8c71b0ea22a6c49589f712a701dc03d807900ea2174535841d0ffa16bc53f492b8e361d4454d86f50ff603c454b8711058e1d0c27f89298ffa29fa3a8c0f1007e0104181879b0ce222cc34789108e3700fc0208c7f122a234c3a8871b0f3619cc38089288e371d4463f890d205a245446980f100ee01d403c807b152e2444347871a92531f44123841d01e200fc020870b0f3619c42e7868f122227fa3a8cc7f121a40b4078807700ea010403c807b0cd601648e6875092231c4487c48f580b24eba332c03f00821992474d1b3048e0efa232c07900ee01d403d805901e2455c3ee8aa30e224734554441d883a46cc03c807700ea01ec02c80f11326290c232894518fe245448691a5205a455c51d92fb26465a2c51c4465883a290c23291b313261e4403c807700ea01ec02c80f1046646fc51f87110dca1f4c9d78915121a1e94469902d147622de449912a88cb46cc4c98385072640ec4de441d80f201dc03a807b00b203c401d803f116e10744f386ed11d2251411991bf0e0e10bc1398a3f137a0ae438883c72256248c46987410d1e1a4423248e9916e46cc4c980f111d228ec8e69323147e1a3c3889287111e23d487c48e9916e46cc4c9807900ee01d403d805901e2455c49191a5250e1a443fd8a3e883b21743fe841c916f0c0c51c48b380822a6c3358aa8912f4c8c4aa489580b24c8c8ab8aa08d0b1a144a848938782457242ec7050076010424084b290834c8c4fd483d84661c1c139482f93ae10bc4ac482b877e38a240ccc7f0fa60e5c4c547bd808e484a3acd29d05ea44940fd90728ea728848df893e8e37016438d4751a2ae2a4a38dd15726462a4a318c63109651a168df8a968cf7065c0c78f0a8cf339f40c98e5486233ce49568f0081e30c4407845e38b2e3dc2188c3110fee28d43f785cd1485107651a85b514610c462dd87f70622171c531431180ee1fdc03d841d0b2e0c4220ec017002a183c85d912f02d90c463fa807700ea1ccc3fb81ab007a006c03c807b0bc608f489783db083a183c30882b30a4e10fc17383110b8e2864a75899a8bc701dc03a81ab002e00540b685c7007a27340ac85e3238503c652480f10ffa171c54746658f36492232fc70904e503c68d9804100f2197c8df80f10cd60efc827465fae562922318c47d0a4d18b61d891488bc73d042a48eaa8b330ef415044a393a60c0c4ed4465a64628ea217c3b3049510ae37586f312a1107603a80150c22031a188c3af22910b3632288e9109a47da0f6c70103d90aa64b185e3129907b63cd8fd680b307b402c80890bae556415482cd0622107440d85d113c617fc504441d883a17fc2fd8a5c883b28a42fe8a10881b1e74176957e86230c442e882a88623016404481ed059a0fd42eb9559141217f418889ea87eb00ec0209708862334240f642cd8bae556416683110bfa17ac6848a528623175caac82cd151e17946848a5c8553016404485d72ab2292402c8089055217ac51a42cd859a17fc2f58a18859b28a42f48a8e8553016404485d72ab20aa452485ff14190aa62eb955900b202240f68a490bfa28b42998ce483db0164044944328820aa40bb81ed059a00f402085d72ab217dc4ef8a4902ce0f147aa854b1d5d0c0e3cf9674859b)))) (q (q (ReplayFast.packedGroup 6 0x2a2c1e5824f236626ac1758905259e45943d387a5124e2964551912b22c6179c512424f84960f2c1c2806b007600fc4ed823704e60ae41f7887d205a5afa125d1b300b2092c4c0806b0ff62612125c05912e21ce402c896700d62614181897d00ea00f401f804100f20b94125892d038e0b1c342424b80b2259c03a80790e720b940358985060625f437187110f2a00ec01f80410e0e43fcaad827312d2472c1c282290dba0bac1af87df22ca1e644678861115223c4b24810f124e0d2418690e70ed606e4875966324e625aa0dcc68f0caa1efc2be854c80d7016403587390e2206e4125824f0b120aa44b891b312ce016449683a90fa24e8c34783f512fa071c76642a9849e0bd403581b904960aa415096db070a0d24a54891907960b0c88c43f5807e010498642a980d61c4415481b9049600ec02095a309690aa603587390372093c2c4893105524e9448f42a980d61ce40dc824f0b121f6c297894911da43c415483f5127d14be03587390372093c2c4852f1296206cb5f894c8a5f17dc940424f8372092c03586e50b3214bc8d98645049e24ca322c52f037201ac372866f0c8a26f437084810b722712370c1b90e1200ec02084b28d7b1c2401d803f0082558c259466fa366174c4c9464587260eb2297c0590a5e46cc4b3452f80b225a4035888d121a149417583930372166449687090e7201d401d803f00f20f341af82290a5d166603586e50e2201642cc8969072e08b48e5886e8b3306e4125806b0dca1c4401f804112360af48d9898b1032526c48a89d311a61c04a62866e84971e2c3c7878d049628e22c4c05900ea00ec01f80790e1208dc297c2e504e506e60dc83cb00d646cc2ea898d0a5e247cb5a90e70f4e27ac2ff85f713c634244f7452fa74a01aa0dcc059037113761c683ad87a21b820dcc96b0b9e25c2035c6bd008219ac03581b909ba01641d68967125a25f40e38059125a259c3e8803b007e20aa1d6c1b90ba6251403585d314720eb426e80a523b6245442884dd04561bc42e98251038e264a127d18723b901ae0dc84dd091e01ac12787d10b3101ae0358017002a006c3d1424f8ba601644b882ef2db60d243ce803d007e415c1c284dd0a5e254481380a50eca093a297c3cb05de5b6c1a4879d007a00fc82b83850ba6072c15d8944837346cc26e86f10ba614bc32287230b120e340dc45898dfa16241c29403046e0e7c4c545898ba61c8c32284dd0de21f4c48689191016162437e803b007e08dc13982b92a7d1c8e3c889928c8b174c02c89708a5f174c39144dd8ba614bc26e86bd13ce2514322872380b20f2c4b8464580821914375866b147119164c9803b007e1e443918645123e201c3e983852ac64b22391c0590f4a20044b88a351476457c2d9864b0e4626f4a5b8a308d0f1c8c34344dd8a5e174c35e803f008213749a1894505420e141d787510dd628e23a8c05912e228e48ef89bc8dc308c4b7d452f8ba61b842974745872e21ba370c79d13ce092c51c878d00b225c41d182bb0796246c0e589bd06920bbcb6d452f8de6174c02c86bd12e2264c38f879107520f2c917922b121a1e9c816852f14591af62e98a3e8c8b016401d80412b8643944b5871d2a9225ba2c4d02d00b2472c88b871f2c0244ac3d3858904620e343ef458993aa27048b189b90bce20044e6453f808219ac400853f073e476c2e28a7e8a7f17144cd452f8a5e1e94b00452f802a016403a80c5250217ac2fb85ff0a5e14fc54194b5143d14fe8b18801143114be53691631429137637d86fd1271119654b81ed13fd10be292902d2d8510764af830312a101668d98058849700fc02087010ce503c68bc912a80b3162420e824b00b2173c322405988ca162412580590a7e03c44ac8691112d03c6232824b0dd6162420e879301e200ec01f804104661af4217852f073e1c2425a87d304e612cc27b89150572120446984dd0e221d0a26ec4dd08391af612585cf08391ade08789a48a5f016429f89ff0d22210202cc53f0dd610743c980f100ee01d403c807b0b9e10bc1cf87d3122a2434469902d0c8a1adc297870900b24c8c8ab89fa8d6f00ec020893912b212d427b96628c8b10748df893923ae4b244a684810b5e252a29fc6eb083a1e4c32880f10076010434785cf085e0e7c3e98915121a234c816853f127212d427b96630eb6256229fc68f01e201dc03a807900f608cc8df86b10a5e1c244ff871100b222da297d1bf04661074078803b007e09cc15c853f0a5e27fa29fc7110e8114be01d8041096a12cc24084f70e8a13762dc8a6e885f107401d80411262263438484b3090216e44ca424b883a092c4d587fd0b8e266a125c42f0b121b84232841d01e201dc03a807900f6092c554871100b24c8c34784dd12464e2a26ec6e3007601048d288d321d61cfca8b8a04849710bc397858900ee01d401d803f0a5e08cc3839275049609cc1c287fd057206cc078807700ea00f401d807900f601640d7853f29421c4438e875309ba5a0229fc3cd01e114be297868f085e1624370841d08ca1e4c03a807905ce2564371853f0ffa253229fc41d01e201dc03a807900f601644498933078e0e1c17596b52af6248c4a488d3224a59b449f452fa64610be20e842f15461ff42e38a82885f1624078803b007e14bc49889ab04661c1c217824b04e6) (ReplayFast.packedGroup 6 0x93c03c840905ca005403a8059002e032403b803d0076556c1b681a91e05102601d80411d2e125c6f843f3849e01d403d8017091e148c00a8059019202ec0e5427f849e01d403d8017091e148c00a8059019200fc13f427d80ea01ec1278017091e148c00a8059019200fc27d81b904fa09fe05d8e8284fb093c13e805900ea00f403c82e505863b5a13ec39b049e016403a8079060a09f417282c31f9509f613e824f0132016403a807905ca0b0c3328a9b0f7219547f2427d849e016403a804100f20b941618fe0837313ec373807500f6093c00b848f0a460e6c01e803f00821f043c881b90fa607a424e8fb7060e3ba20f4c03d007600fc6fe83071c55072e01d80411d3a12746fa41b989f61b9c390847700ea01ec1278017091e148c0bb801500b203241cd801900f22454486889d11a61d0c39f868f0372131469d84212c5e575c13e81fd1d0906e627d86e7007a00fc141827f050258bc6d68dd31a9e369419983051b95005e00b817780d6093c0f480990c42200a00bc09900b205dc4c287f712f2005cb0185b312e9005e04c801703960ae401d803f049e06e413783d9077505de0e582c3002f016412789810792093c3fb80991552072c02c807700ea005c00a83f328ba580c09680c5036229bc2de970f13fe2564188858902ed0fce1278099155201644c081cb07365c3c4ac8665152e1bac8af83d913ad0fae0cd8efa8397072c3fb809900b226141e4801500ea0314127807905ca0e6c03b803d007e06c475b8f6d1cda41ec7b0819d060a3bec19a8f6883970e6c0e593271232202c3fb839f00b201d403c824f05ca01dc01e803f03623adc7b0830507e5072e3fb839b073e093c02c8981150e0fac1e481ca87d7093c02c807500f20b941cd8077007a00fc0d88eb707530c147b041cb83961724232439b873601ac0e68992873701ac4d7839b002a016403a80c5049e26944b382c300f20b9403b8017036239b483d81971e660f640b6439b80b2259c1e4801500ea031412789a5058601e4172806b135e01dc00b8e890176263ca2e812d1e2e06747ef8f6d0c1606c2127c24f00d61fd44d743038776556a150c3d92351093e04c806b049e1fd4559424f808219ac035805900ee01d401d807900f61fd402d898722fa29242e78a090df6200429f8a8f049e24342d789630a4a29e4a12848113be42543a484ae849f1e4434941b980b25c3c161892c81331fbc04c807700ea00f401d803f0366093c0dc8eb3030e383a127c06b013201dc03a81b300b2261c01e803b12c646bc15d824b9d6e061c70941b980d606e44d783b5054106e6035809900ee01d40d98059130e00f401f80790ff62ab417282c321fe3adc4ef830507d5017602e8e9d1d3e12e474d40f18f3a4dca04cc06b0fe60262035c05900ea01e412782e504961c7c1e581b9058601ac11880f12ab60e1416640f1849601ac11881b905860f2c38f91b301e224c41c382cda5da0fba078c24b00d608c41ae81b905861024181871f0dd20e2498e9379109a23c423a94e92ba6124427b80f1075227da078c03b00821c14257406ba366092c0dc82c30796016403a8079049e0b94204871f00d600ec01f80f10e0e556c87f8273070a128c11486d30a9a1b8c5f08287059903c6078824b03720b0c1e5805900ea01e412782e508121c7c035841d126224cc1ce862d0dc600f401f80411f523b447e883050caa4c82078c3a103721ba4125822b0586016403a8079049e0b94204871f0f8600ec01f804107363ea47188fd11b6a03c40e38655280211d4249898d0e0a12ca078c40900b201d403c824f05ca092c0dc82c307361ff401e8ed1007e3ea41e583030e3e268453f83050bd603c21cdc24b03720b0c1e5805900ea01e412782e5081201ac32b839b0c5a128a32bc24b03720b0c1e5805900ea01e412782e50812262c316c07700ea00f401d87fd03663bb41b694da873706e412582c3079652c442882cd91060fba0dcc05900ea01e412782e508120c0c125871f0f8600ec01f8041152e06e44eb862d21fe26944ac839b04561bbc0e3970f1c4e3eac7d482cd0fae124c23a84b313fd06e62048303049e2a5c3cc824b0e3e46cc4d28795284a0e1c175887510e6459429791a511562194493876b147e1adc955830d069206e487589ff10ba1ff453787e3150d19161c2955e8a9b1b8c1e5871f229a43b488b44098a9a093c02c8075007600fc03c864505ca1024713464580d6093c55482c3049515362a6840980d6093c554824b0fb6016403a807905ca200c16186451486010401e8ed50812150c76c464580d646cc4d5810f1485102601d803f00821edc3d686390ce212d454d8a050812166624d8fe08a9b01ac1278aa90496016403a803b008201e417283cb058638cc2a6838511d2257c3328a9b0cae1954442454d807600fc1378e310742257a297c2eb259d0ea6125822b0e3e26344da91f707a21f7c42642a9ac020aec622424f849e01ac3fd91bc849f093c12583cb0e3e01ac15487a50ff61ce455188b323b252c40f3884d236a236a154c24b049e1ce4035960112462144a5887fb1165093e127806b0ff6257caad86fd28061d743b082a9046e276a154c7fb00d646f4125823107a21c7c03582eb070e509496788750f4a21647fb8aa2849f092c38f806b070a1fec4af86fd1002)) (q (ReplayFast.packedGroup 6 0xe6e01082930b9a289c1cd85cb13c90e6e053802300e6120438292d0860f5a2483b816d21fe41b2010c2930b9a0a4c0108307144e179c32480a7144e01bc03681b10606103430e43078c92029c036801d232e41b4206806d00de06ac00f861d01ee0454b40402185260e6c2f38649014e008492f879b060e2aac27e83f31fb6014c02887a5154a1a8434543f380a6013c2be83f30c3a296c795855520250fce029804f07e90c1e4d685e70f861f34037806d00a6014400f804d23b22a940d886470f4a455c48f83030c3a14cc3c48117148a0ba48f287970a8223fa010c29307360fcc0538021004601c403988030dee19ac183803a87e70e1414985e7014e01bc0368053009e1074204842f07e623143fd81b1134e13f4181862b0c3a15f41fa441d8dfe1e7c036801d0042008c03983b320da4f1cae48416881301bc0368053009e26dc0d883030c3a0fd6299857687e7179c1e99123123e41149ee439b944e26442f5925f0ff60e1451183cd2d6a247c493904510160fbc16389410766564c4dd4307882e077c13395c88527029c50d82930c3a0c1c51b438f86ca465c4e89061129d0d961d8925e860f14cc029804f060e15da194c06d003a41b2183c307065217444fa43298f3201b401180730e0a120482996372b921edc255907704f10c1e2e98a8c852717fc19440a78c360a4c053830714360ca61848302861b3ca425d8f2a861301bc5904307814e01bc03681b10b6a285c181c053009a3e8473e84bb1f390af63148fa085272a44145c5b514f909fe28391a109da003c998427da6ae13ba128c0150482114a127c4e909c21b7a00dc01500a610fc88d801a83db1e7419441e981be41aa0e5c141283e4c0a0e3d0d709d24d020dcc89f11f505de00a90c32261034601980d1101d044608088e281930d1493e8340813f1ebc20840878292021a04cc3530f3a0bd49478329075e429203dc3530f3a0bd49b2949724765134ad84079802a57bcabf4077812a41d203accaf038e1e5437782eb045a0e3c03a928710ce233c46b852510a60d940bc825080eb32bc123868f00ea0a2c5b482ff26461fecb8e4075995e1bbc1238cb906ba04441c7822d05d6071c3ca86ef122a244c486885110ca1494128830d02f20d92035c0292a8901663848239015609ca020c23f0186027a01fc4ff09f62f5a01ec36d02020d1a01dc6f70d4e4c2200dc43f0b06110c33f84f080330d041498342802f0ba41af4015a366026402c8075002a00fc03c824f0736005c064801905ca006c347803b130a2aa45128a0507ea00f41618a9b12be071c05d8e808077006401d801713c6093c4ff805912d61b941cd9327122a234cae984fd13e61fdc0bb403b80361a3c02c824f02ee005c1cd83f5007a10ac01d8959125a24fc99389150fee234cb59894c80770e6c3c88059049e05dc00b803b130225bc389933f09fa1fdc4bc403b80361a3c1fa839b00760af41158017264e2454a4d885924c6287201dc03d00361a3c1fa805900ea01e412782e50736026401f8a972e1e0efc33a401b849e00641cd801b007627fc01e8959109e119201dc01b00320e6c04c803b140a00f44af884f03da2a6a01ec05900ea01e412782e501321624181403b97f64c9a00dc059049e006400b839b013226144c0896f12d61e4438993a3125a16241dd86bc8033005c02c801912de093c510871501322894378839b00d64c9c161891511a61d0c27f8a19039a283200cc07700b2093c4c08713073602644c2879109f6006499f892c803301641278077130213ec3898099130a1bc423b807500f6005c247852302ee0e6c00c803f00f200ec2eb801b03d2245444e88d309861cfc210868f0396575c0fe897f0cee3e9200dc39b007a00fc0208fb71dd20c147f587b902ee01041cd803f1f6e00f477483051fd600043e58017003601ec80781b92bae559c21f832f0f5e421a0dcc0590032006c020807900f607f4220897f1f8a19dc804403b80b2093c03b898109f601d403d8017091e148c0bb839b007a00fc02081b9267600ec7db8ee9060a3fac3dc83332acd00ee01d817703724cec02c824f00ee260427d871301322614378807500f6005c2478523002a03241cd803f03d22454469873f0d1e072cab38e83067a067478741e98de21e443e9849d03d1072e02c803f00821a3c32a93a0807701641278077130213ec03a807b002e123c291803b008209f480641b980b2093c03b898109f601d403d8017091e148c00a80c90076006c020844100ba06e40e584c104fb127472341cb80b2093c03b898109f601d403d8017091e148c00a80c9039506e601d849d1c8901de0dc8177049e01dc27d84f90fee2a1a03bc075049e016403c807705c201ec00b848f0a460054064839b00760c1c13f824904fa37d2183c6f5045601d4127805900f201dc170872108ee01ec00b848f0a460e6c04c803d007e370c76b8fad1b7e0c2418388eb2a6a23cc48a87430fa62aa20dcc077049e02644ac81b912bd09f601e803b007e37f47158e35060a0a0c1408cc680ef05dc127809904fa2aa41f984f9150e01dc1e080bb081218142de8a6e881301d403d824f002e123c2918177002a0164064803b0036010499d844100ba125c6fb84b91be501de13e824f07e6026455486f10736457c4eb80bb002a01d402c80170192) (q (ReplayFast.packedGroup 6 0x3af24bad441288605d22f0ca9f0bc2337a151c2a324061b7a4b3c96712ea2c7a4bcc79d05de0ec492349758ba62c0a4b8c7a70bfa1f824b7c5eb2d69259e58185c712cd25b6a4b90a512c925ae85281ec92d30bac1c3835e91af122c46b49678ffa2c5a4b2c2ed06a607b24b1ccdd095d257e07d816e92b71c4411682c7078e0e2498e89310ede23c4aa546578e5e08f41eb81fb253a195ca7c8095056d25660429254844f088411381ec92af0304168964e92ab1c5c3888b7e862f0c5c0ef4953846a44d24a8c3fd083520a6048882886530e4c194494f8a6618342b9494da8ba04b24a5c2c705762d3a0dac23d253a0f5c07a81b4929319243cd8788928b40bc81549418e064c2249fc2ed064924e60a4945e8ee31dc41b049338e2e5392498c22d0e220b1cb0594e8925b4f4c13f4767a3de4b34aa3428784620e3438a82c30dca0a1c43a89152cd61d9ca54492b842a560a494c0910165246e2378528918b1cb4ace9115087a4a240fc821b0ae620bc244923309ea11bc07191eb011115ce9449115043607e421e872d2b3a23142b996530256050c3c9801509e9244e1ac90a88a4703a42914907811e05b2482c35305da07741a188ff9a8a07b247dc5bb14e123d681090d921e123b685c91ac8cbb1bac8ed919d006e00e43c6865c802b00548bd48eb802a451a474c0152725235e00a95b88a3b005428e48cf802a515a462c015257122de00a96109167005493648ab802a54f2454c015220d227e00a92f4912f0054a5f4895802a589a449c0152829223e00a938e911b0054ac5437f802a0dfa28dc0150a35221600a913690f700549c442f3802a0bca439c015269921be00a917690cf00545c04861802a4eda42ec01520c9214e00a93a6909f00549c8484d802a4502420c015241520f600a92de905f0054904482b802a456240cc01520f9203e00a920c900b005490347e3802a44023efc01523cd1f0e00a91e88f83005481247a3802a42d23cac01522151e4e00a911a8eb300548844753802a44123a8c01521e91cfe00a9022806300540184089802a02222ccc73f093a166239fce35092a38ca391c7230baa16fc15d8b748e4717542df8b128e4309d411c823702d91bd61b683ba8de3435486c95e48ddf14e429984468dc34374a5446bd8e661cac0fe46b7802a11b48b3469f879638b22c4c79d0b110046106801086cf0f3c1b345e18c421782349c5d329a913a639384e889871b6c26146858f3a3fe2128c09b04a119fe3bf80868ceb1f3c920466f8c9e5c0a332c38b2b41022e071808a80831224020465787ae1d62100c20110f5195629a96428c5b1844b5c45e385f2571a2dec79d24a50c963ce832486571e741954005808e00122d8c60f2de916261768d4a8a831e746d8453f8da2591a274c47d26f9131637d963889871b2c90244a38e06504224bc6532125124e3ce964489231e9c91644658dee1a7a229c15b2a7110ae3e69068883b01446a444098f3a4dfa1d3c79d26e10e6e12f946c871f4134ac44329900e411417593630d6a0d7a183c3dd0e6649da149c347067e0414a63428b876240ea0dac01502d61b4424395ce83630054a6c40a7802a57bc8a84021809a014c01084ed0bae029c0d8828b0c32121c27794730e4e1cb40da8a8913062efc1ea8907123e249c822880b0b9a2aac1f983852b4227641d9902b12b906d601081b10516014c02684ed0c32121c277872d0e1a51cc05385d7052606d44bd8a85060e2a342e98a36860f29544028923234a1e9c1838a81071e497c4ce83850a5e27441d99699129d0c1e3489017080e12ac4fa90eb146d06d6010828b00a601342768619090e029c01180730b9a0c1c25581b50b8e2912183c5cb081106d60da879f08350a4e010828b00a601342768619090e13bc396878b05262a141838aa5036a172c4fe43078b8a28f2149c02103620a2c029804d09da18642439473014e0a4c52a897b100a248c4288307151a1e3c51b43078ece1d943c5806d003a1f641c292cf060e27444fa83b327590c1e3b387650f161f641c292cf13a20ec41d9899d074e253a149c053009a008427685d703620a2c30c848728e6029c18385cd0b961e2c4b68a0705261f62183c78b036a171c2e68a44836b0084029804d09da0a2c30c8487014e12c4a39801f003a58dc19483b302da0f7c0da85aa85170c1c14580211a120e6c2e589f087e71e643ec439b8b6a0c1e14580211a12299c2df89f485270e14b48428b804234241458a670b7628da145c0211a120a2c14985b30b5e2912149ca330b8a29d2145c02108fa013402980a7096234240d8806d003a008c03992d30fb20e1483683b30b8e28cc43c89be8363008454881b11a120a2a0d8ca91060e18a401082930e4e2abc39a898900de01b4038807303620b9416185e2860f0a4c0108727155e1cd44c4806f00da01c40d882e505863dba149ca91009a014c01084ef08fa121c50585b114f9029e36186c909dd008601080a70526282a053c021014e12048cd830707362ada183c06d003e00743cc87052c6e0c1cae4439b8b9a2a42149c5cb1521008601080a7052612041f9429387360a4c204c5c713d10fd60cd8f0687e701b400e802300e6106c34c439b85260e6c010802300e6123c20c84f9091e01bc03691cf07e612740d88f9887e701bc03681b11c3d) (ReplayFast.packedGroup 6 0x1e1c0f646bd8e561f2c129905f0f6e1ce435e870910321cc423e88d914de528c4a093d30ea1206635e873920be1cac12987ad2e524cc43f6836d0e1229ca35ed3350f96094c04387ef0f5a1edc35e87e9162e20624fbd4bb00d509a61348a6f152e168caa1481993f21bd44b2826914de2a5c2d18a9a8d7b417c39c933505ca1cac3e587ad0f761edc3f6933b0d861b4c13986bd08d257542cb81d32222050c1a2472b84a61eeca1987ef1571094e3d682530e661fa43958a09266a1eec06442538f5a282482f825304b61f2c136809104c21fbc3dd88190fd627dc8fd912f0162096c13686df0122099c23f808714ce0eea4fbc8190fd6417c12991e1259a19e240cc7ef0f762a62129d3350f5a1eec3db905f0f961ce412986c30da61ccc3f482e504e6206435ec9f9152e1e1c19f81b70d79206682f87330e621fa44fb84690b2e050c065831084a7417c39c881904a64c5c55f972884a7206425a8b1f266a1fbc3dd905f0f96021c53887391646098c12982e5225e46dc0f687870b4e16da591ca570b5216da538c7cb0fde2c7c12e8a6f14e2121c2db4a71a0be47843e580870f6e29c48ff8af914312c7e40c905f0e722c7c38487518ea212d2590c26321912c7e40c87cb0f6e1eec3d687ef0fd62c7c0438aa10f0e2aa63d68aa8963f27e499a8a6f152e167461a4a9793a228c240cd3350fde1eb43dd87b720be1f2c39c893908d22c5c2cb8143152e09e423f932f05ca1fbc4b28818952f1f2c53783fb083633dc54b4b1788d2575420b894107f629ba4f2d1c513ca57747554b03877628d651a87850d9a56fc1b687ec946b1f2c3c48a3506e2548c3f64819877620648744afbacba02c257cc1871c3d2b5e1348257036e2132564cd87030635ba561ceb9030e38521fbc3f713792afe23e94b895731fac54c4ab3a16e078a557cf7b1f220f847c34aad815602b434c4aa98fde03c482683ba954307b45504aa3951e021a538d4db0e7a29c2550d5bd07752a7e947930f233d2a6e208836d2c792a669b28a9794b20eea54ac25504ca1b7a549cc1118ee304427d8c38951f1b1436b827495171a640584a879ed61cf47c34a838d92498253fc6c32c5929f653e8189031637e253ece17030e3aea53cca2902fa3d12539c7cb2bd929c67648e2502f23d12222c463088929be12b924c94db05e470f4a0982862822535c709096129a617681ec94cf0bcc0f64a63830e389252ecf7307ca3e5252cc3d9254d09ae16382c315710966135825894af1b24acd4a5385865652528c2c3070e55a2527c3c91ed90ea675b83a91ed1291e3729399148d29264be8f65034246e47344a478f2252a2522c21d29c60b7a521c25d05bd28c69ea930f146128160258a04826304c475181331d7128fe39c8b9b09fa2e4251ec4432d511d4623686308217042c3a84a3b83223cda51cc73d2ae2289233dcf6f1ef60f9c7c344c189823fb2188c3110cf6397c0cd8eee945328a47614847853a0b7a069c0d3108d28d63e58a3386d21e22069c0db01a528c63278788945b082c1098fae94533adc39e8ec8944b3da439e8f80903f0f741a240d181a2207c9784a21808e2882511c051042e022250eca1d1d5528860228e54826304dc0988efc934301344d04a1f9d6e3dac0bd8f32943b3a8c0c78e4a87eb0fd473c4a199c963b1c0cb8eaa87eb0fd47c84a17809a03740444847908e140c7454a159cda3bec0ce8f7294270b1c1618ac28c6318c42944a118d8e1b642584887a3b61e344434a0d85862af24c4c739169226245a640d381a639e2226c44d2031117e029845f011128263e59454940f09244b34a05808a396a500c13902623c22497c2c7058624ba4ffc64f0d8a1e1493581ec903b207409649fd81d214a24fdc6fb2d0527e6381879b20a927de0a6945e93eb1f2c36786c70f92200c4f9c7b70ec527c63bf813f029a15d24f7c5df18e927ae6b78d4302f6361a103c7cb0f9a1862102c205040e08441018fbe840f08147dc82071f9908161028213041e3ef2005c0450976113400549e99ce23cdc4f3c18f1dfd27960bd817f1bf119ee18881950322395233cc9e50cf619e24f2ce5f1dde06747a149e38936125472049dfaaa61e221cbc397045a1bccb76835e9177059c45d852524ae40ca4edc2c7157d275e3a990e893ab08cc4e9c6490e061b7a3a2c22d0e8927463ce9608939f1cbc93a49cd8de65bf24e2c0fb2565005602680149383087412e82e6937f04e409d8eb889df1b3c36c84ee937b1b5436684ee9377094c13184de9373009406249b5812a026c15949b3a6b24ea24a6c14d0b2d00f681d929d05ea08f41ee8733067e0d1c15782b7007a0504070894d23e923063ce924482cb23040b249af891626b6246889e8ed31da439e88f48ab7156c1f649aba7ba411cb7749a79f32127470f49a59e9e3ac41828f46934713e457d498789fe261a4d0c0e10111262e0ac815b17e126064c0898b199617c466f499b933637fc0be8e0c933706040c38eb0932b013c02883449327158c1a0499180a2086c044498f830a3b1a4c6c5110a1602224c5c5f7197526265bb84fb16ad261e27d8af8930b00fc5e78bfc807f00fc5e684fd178d01d65d58b0900ea2f9a4c0c5eb0bca177c66245178d961b0c28b497f8bd2179463445e18bd64fc22ecc5d90bc125f67bc8f63060a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac43680b314121fbc8f084af253655649668824895f02cc50487310e72125c31c846d00d621b429487cb2946292c88f8a6710da1fbc8f08824892f1fdc059873114121fbc03587cb14f212bc24b4a79ab6e16da341c683068529ce0598a09253529c61df838094cf48e49994a5194b205c251ccf6d03223cca504c0b30c16258e3f7861100c121b63fb905e8cf73dac0c58e12895f50ac39884f123da122405a44a188da18e42cb4497896a4d1423e8469092e0fe427540b38fee02ca134c3bd14f9094ea5d9102816702cc6a280b302924c1482f80b3029209a443681148167094ca16905f04a602cc8f087ef0f761edc39c972900d64cd417384a1021647d433d8a39142902ce05982530e72417cb949335273e128403587ed0d861b445048143011211a44b140b380d6417c3f78253095e02cc8f0810b14f912be03587ef0f5a1edc25087ed0d8628240a1859708d241544b684ae8167023c0594a0989421fb43dd8733266a4cec06442698942496433c425384a61eb439c905f2e5209a45048a1fa7f2104a134c4a124b209a4250825324b2417c39c9729096a11a44e58a05818e19e24e5c4b50052120c853425380d6417c3f784a123c202dc1298a7c895f417c8f080b7077e29f2250c4a1288e18bc3f784a100d61eec3f5905f2866478466e8a9914f9128631787ad0f761fac25784a0904b0ef44f244af8f96185c82991510f0e50841a044a180d618bc82f8739266a0b9c3f787ad0f761edc9cf87e70fd61f2c25084af14e2021a257c7390f9616dca0e80cb018e16ac1bf8893005208fc3c383bd0e16559415790a329bd1286317905f0fde47843d687eb0f962814533442b8306062c704441d87160e941d08ade88271b1436a84aa84fb0f947b54255950e3e32129d169077905dea6d873d14f1042e1b683bc80d7107421580ad04a61f2c3fb87bb23c201ac96380870f0a0c9412f93fe80d7107421580ad0fee4e7c99a87ef0f5a1eec3db82530f961ce4035873108fa05dc3f58e370b2e050c085825504fa4cac52593e9294509f68898411120d095639887cb08fa4be499a80ad23da4fa4250410b8e621f2c23e87090156042c36f8235095d042e3c28783021505de39887ad0f6e1f2c23e92f9015a1eec38487390fda05dca1884d904fa1f2c12a90cf2636272c15b427d8f6e1ce43f687f72106575ca1887ad0f964be43dd8a97019105de23e8aad27f24f4c13e406b883a10ac3fb93350f5a1eec1298739082605dc03587e9104a2a3c250d39f266a1c243e5932b0822128498f9095120d12863848259094248dc3a94825883a05dc39c87f7266a2a3c20e817725de10ac05687f723c21eb43dd825314a101ae20e817708261ce421580ad0fee5ca499a87bb0f6e094c3f686d30da21ccc8679465104a2ab4234841b005e52ec559806a904b4cd439c90cf015a5ca48f0882482ef107421587f70f5a1eec3db82530fd61f9c05691e10e724cd49cf8a7313d65ca438487cb104a51fc12a90cf298605da412c8250cf61cf450f4a73815a50cc8fa8a730dae272c99582b7219d29ce38487cb14e610449e489d6952f08cc54f82708a7b05f479f44a183c64c3c12c802f005614f43c44413883a10ac3fb939f0f5a1eec3db80ab0f9619244fc8941082612840e992f900621fa48614825a73a28e47ba442b883a094c3e587390fee417c99a9317273e20940a4930523c210ac54b87e915362a8e9778aa1a89a19e254dc1490a3a1eb427584ed0d921b54049848527d223b485c923700612a5e3fb87ef260a45b42db48258fee417c20e92ff04a610743fb87bb0fde1ce482f9317085620943f49259266a2a5c57d93e90fee417c3f48afb0f961eec9ff9356952f094c20e87f70f761ce421587ad24b24cd49778a51151f55648674a51a7fe282433c4825a66a417c39c87ed27361b4439990cf24b24e742db898925fe1ce496285ad130a1e1c52890a3147d10ae3fb87ef0f5a10743f5905f25fe10ac30885b688571f2c92c85b725de4544533441d8fee417c20e8739266a10acaac82e48857094c21587cb154512be39f8060883b094c39c862f0fd61f9c99a87bb0fde209436287850dae1b549fc8a8f1b92107485181490d6e12bc538c149260a45442db48258f96021c4124a67a8420c42412c62f0857417c8f08a7d04a71fdc129842b27f21b5482f933514ce052408a8825004a2a2a533c25314ce1eec21582670f0a07b400987830eee2c0c0304a6784a610ac9fc862f0fd6417c3dd8a7114ce540c9634a718fd61e14a18834094cf099c00986d50f0a2a842c3c08f151510ae3fb82530026161c3dd93350c964fe436a87850d8a193c21584af08da165c0a1875088571b3436a86d70d8a10ac2db458784a6004c9fc86d50d8a161ca189433095e28122c3c2530f761fac2c34a05a2a230d2129c7f704a520660238a048ea355649f9472b88d2516a35ed4a502e20ebc0f14269a5de19e2129c73920be1edc3d6825304d2099c12d826d25fe1af439586d10e625ca45548aad07fb11a41fe82788e571f2c3f686df09022a6a35ec7cb08221f9c53986df296e0dc4a82426984a61eb439586bd225e09a439987cb0e1257acaa142698e561af412987330fda1eb43e58411225e021c99a87b7162e27e4134875104c658ca3a8c7ef0f76295c37a81710b4a) (ReplayFast.packedGroup 6 0xd02370c7110dc10a4e3c382929103085c87d48698dd6221a433c5eb12fd2016373895a8d8f1ea4458442d87ae10b21b3c5f506cd1aae0838a9687ef0fdc5e04655841e28b2242c7272cfd11ce2c5957c862f087c18b41d98d560762105c4850ca906c61eb81b08393082c0e443eb8f9a224a1dcc7cf10cd076e63e84fb187d05de7b683eb1cd900563dd81ad002a05dc4fa80870f6e501a0bbc73902ee147c684858f002a11cc4fe852900da038c2db94470f92021c40280f9077105de00a87390b1e05dc0749337181e34240304177802a1edc2c786c6802b05dc0ed80150f5a27d4434808f118e5334440880f00c122060478a8f002614cc44048c7943e5c34a834869802a1edc43481da82ef1ce40bb88030c1e01820bbc01513ea1eb43db855f03b65ccc0bb8881143e004ca6648818f12104454b4869ae6605da432cb25053d203e29994bb2dea16942d3809d0daa1f343d688ce8bbb1ce440144a7977a05c224fd5f70bd627ba1b0c5eb2bed076e0d680150f6e298a051c3c90145005639c87ad0b1e005407493371a12076c5c09251069b517440141db8e72163c00a93371a1201840ed86cd0e72163c00a933713fa127c0d68b25069a13d42b483b8869b159c1dc41db8e72163c00a89fd094e4cdc24f80e9069a200c3e5873103b50d361a687390b1e005499b89fd094e127c07487c907621fbc43281db0e6a134c26b8360869b1ce42c78015266e34241a689fd093e195425380e900be076c39a84d309ae177439888028bbb017c9ab87ad035a1fbca6d8b170bba0ecc43483610d7b013c2b188ce86c30f7c86d41db812229e200ac7b70b1e1ce41b0801503b61b14324878527f222440f686310a3e01fc68486bd13fd076e00a83610e721eb43db858f03b60ec440781711a12147a0edc0150e720d8440181db110230ac52848818c1e503c0b8480f82e61f5c1d8955702e214cc24089d104f212ca00ac7390f5a163c00a86c50efa1e143c193f9112218c428f806d01c629cc2b3880e802b0d8439c858f002a14a428f80e31a1201840d6886507fa19e200ac739002a200ca76806083b7158c0784015835a16443db87d707fa219433c9203002a12cc5f881db21c121962b187a087fb157c3d04361835a1ce42c7805f18220d84294851f01c62204684817106e206b43d68bbd215e0ff21b0cc1100be1ce43d68c0b08220d845eb80951a1205ba1b0cc0b18221eb41b083bb0dea2ef41b8899286c3302c608805f035a1eb43eb83611a1211f40b884b3177a239c1fec56315350d863eb8c0b18221ce43d687b709ee163c293932d00da0d846158171294a2ef41d987e303be0ff425943618fde1f5c0d687ad00be302c0a987b70b1e15f41c285d70abe186c8578bbd0b420ba474384b304f20704125836107ca2b0a1b0c8c710ca5ad46548c0117760d845d996e090cb248448f8865208a0d845ef96e11715231e3158bf91192231c432904506c22f9cb708b8e98731fac1884c11835a2b2a539c6d50d9a30445394b8397062d845b385b316bd30ae684970d0a3d30462b484f4981f052496383b514c91b1e3d68149258e0454190802d04f2224404386c70db212ca605d3f911212fee11081be97f318ac82596b497e34fac9e985350af5073e23481ce97af038cb944a8f8f920ecc5474bcf85da0eda2b0c4ed178215825e3c5b50b96171c60d4bc18daa1b342784a8f951e05d25dec7cf24dd2ed670081871d452e462d78cee942737b40c38e4a8bbb1ce45628b290bba284a5c1cb830b5e17145ba4b8396e216e45bc48e789ae239a5c0d52100262e02473d3f911ce49bcaa14b818f9210440478cdd076605d25bfd58d23fe16a253cca7920d92d5e36e81bf0f252aa655485d30b82314a5a7cf8b03123b1a5a4cf7f07ce3e2a595ca5d1efd2c9697792cd289e50ac23e964a9647193432586d50d9a5a8a54ccd99163e366c9ab449da89e2fb4a15449b8936390c24a8e468937126c24e900c934f2a644d34a25944a3dea58fcf430302388a560c2c3058e2b02168c2d1059e0222543cb1f150e060c7554b1f950e3aea58bcf4302fa3b1a581c06d262e008257dc90714f92be6a368a7c95972b2c70481871d552b2e0c0817d1bf12afe57c8ec294c7092c531873d15f228a20bbc17709d507660ec894094cf05f45334ab9877a0eec13381ec9567074c3394aa998b216ec6394a6394c63b2254fc6e521de52a254dd525030e549a536cf3f14da3b0a144d1bb05112a6624d84951c350cae179832a829f053c2cb47c58b3e1f1254bc08f06e205b2547c01308212a1e0c4817d1e6d29e6384825b0dbd29ce3bb87850f06203a1dcc3b91add299e0c381891c152826384827493ef0e741d08aca90db39fc7a2818f1e19209614c90d68a7b387c0c58f8689c31384b8044eb8a7a3b0a257c261114d128679984979cda063c77d429f9e0e39e40c78f3e81ff07744b240b3862648a2035c06b029212840598a090e6201ac0a487cb023604543ce802d01fe03f483c96a109d61b540434269ab5623b2068ce711f0a3e3422b80d080d7125c0598a73104a02cc3988a09095e18e424b8a730fda1ce4236886d0a5211f403587ef0f6e25344fb87cb09ea292c2c1829f266609a2257c497141202cc53984af104b02540b8816d02125a7a257c731279e05c224bc4970c72)) (q (ReplayFast.packedGroup 6 0xc4216ac2d505ae02221acc2d905b602220e2c03f057200541c285c7196e2f8c1e6842f225900fe01f87f506b2071401f87ef002a32942708cdb0b7233f21acc03f0fea00fc3f781c5002a329467e85b908fe336a0e2c03f0fde00fc3fa8359007e005427081c509111386299860f0f5a28d2264c5df0bd231c21acc03f0fde00fc00a847f06b21fd4244ccb50b66326a23fc03f0a66183c2d890fd11ae0eea1acc03f0fea07162e281c4838f0f749b241c5802a071201fc1c70ff600fc2448533038e0e142be84a72b560d646548ca7218a2e8c3c887d323922434651902d22c64b0462a43598a6656ac1df88cb060217341e685eb18b208349608773124a2d9c41c80bb2d6d08362f58c59184a4b0427c8fd4807f071c3fd84890ac612241068d090b8e14cc3e681c7070a00fc1e685d30b1e30f45ff8c7b0e3a17fc1ac8b79239a33e43238933124646943e38b1b0dfa52b4119872b09c219ac9fa8cf32dba09ca1acc4770bfe1c7411880bb08fe33e432389330d82247c376904519e60d64b35447fa3b21a1c0f38421051a216c264403f841a171c01f8d00841b171c24485330f9a08342538087079a174c0d695ab1772043c23f435985d22522106c1c7091212042e385330f9a0834ad596ab177606b40438b7b021e16ba106c5c7038e0d6463e8489041a175c6008385077a1dcc4388b7a841b120429987cd0b5a0eec1de879d13a2016410645af879211fe75e87ad08fd158e3d6963489c31b2436889f289bf5af431544a786de12260e384318ff601821fec79117450d663db86fb2bf10c4e2e28b90856f0f0cb3541cf86b202220e3c0150f5a071c0e7829984160a462e38290839f14ccabf8bbd29f60bec17e8893091a122c5818030838f1eb400a8385038e55fc68482e92e6e0a642e38bfd039e31e214ccbe318ae073e1e6815902c64b020e3c015070a071c21885c7039d071e0e38cb68417082c65242918b6a326a105c5bb19b5073e5fe887919b5071e67f85af19d907162d78cea82eb009ca6e40eb8b922f2201fc5cf0b8a30fa00ac015007e05d42c781c7038a1ce400982df0c92192c8b793b12e7a1eec0758da107ed03ae00084070c92364c0758a92838f00fc0ba86d50bba07147dd85b6838b0004203841282eb05d43f7801501de11b401f87830e724f640ba86132e2621bc00084072e7a1e1436285910c62098453281ed077d05d639c801508da4f6401f80ef0002101cb9e86cd0daa1b5c3c286c50bba004c4fe81c505be288c3188c0f285607b442a82b6807f0ff43f7803f1a1200549d883fd0f920a642c785910f3205d42af8567215e129c01084d3038e1cd418880e10fae13820e3c7c90e720b7c13181c7062105d635b83fd0f3200fc3e48299002a1ce40ba8735039e082c189804d01c20a4414a80c313821f5c9a386bd09be15ec3c3853716ad0c4e39a856109da13c43c380530912233a0bac0150d6e12bc1fe87c9010e00fc68493b10e720b7c1d980b382e22b2a01fc3fd0fde05d42af83fd0f920a6400a8739010e4ec4059826304c20ecc12e83130f5a42bc2c785911606134c01f4313896212d43d687b707f611a413c40b3802a0a641fe87c902ea1ce480f858f05be1f5c3db8799215e02cc870880f0abe0c4c58184d30ac60dfc5e744d38f42134a2b1cbbd179d02ce10e80b286c30a6c1ef43138c3605d61fe87ef07fa1f240438799002a4ec414c86b7095e1f5c0ba83b507660c4c01fceed157e076c1e3803e86270c4c29996f50b4a52ec4d6957e86272afc5658a3f2a860a6c01f8a53131105d61fe801527621f2435b87b70fae1e642c7873906c20ec4423821d29c20c4c4e8957f0ac614dc918926b004e05d433c484787fa0d843e4808712c90d861fe8299002a4ec43e480870d6e12bc1db960f157e5a041b081da8d6f163c1fe8299002a1c143db86b704c209744a0834c8d6f0ff43db87050b1e1f2414c80150e72203c870821d28fe270405989cb00da1adc0ea882f12911ade14c8739002a0ff43db87c90b1e1c1440790e128fe4cc435b83b7047a4f341eb8a44901f0d349e5936b00524faca8846b794860b7c4a0826106990a768ff829c89a70da44fa83b6869b0d34258447f80be28cc1dd43fd8e720184401860f101d076e4c981db09fa305a1b7c40d07750d3623f95768533005439c846d26724f6423e834d0f921c1414c84db1642211a14cc739002a11b49ec933908fa0d3438287990f920a6426b90af16421b7c1b783fd076d0a6639c801508da4f6499c847d05320d3438289fd0f9203bc50f885d0d6e08748708bf1096609849b584d313fd287e038805320ba0b92147c28f05361b7a4fed01f2c964a7a1a6c739002a11b49ec834d0e720054236933927b211f4401861313fa0b7c89783bc85331ce400a846d26724f6423e85630ace15a414c87c90e0a1e649b689ff04c2021c68484a7159527fe16f884720b90a6614c8739002a11b41a693d8853315a42b38739002a11b499c93d908fa0a6416f880313fb1f2c3f48b2085330a6482e49f585a20f7a4f7c1971ce5264e27f81da912b16b4246889492ff39dc4adcf05031e3cf2473c47d23fd23266cd8d71032e34c2106c173082205bc0b683712afd08161068213040a42fc7d348c78002101c99b88910a3d22c608092b2912714cc8294887913e) (q (ReplayFast.packedGroup 6 0x18c49af464782763bf2318d239263518ae7a181911e1510162028f948b9f173c7b746258e6a27522efc5cd0b8e2d9a2eec1891451173e3148f708b5f1eac3c441db81d24bfa0e2c1db038915960fd83448ac73e4c3148f9088a3114480845218f3a4c42286cbfb269110163118f92826704cc784435b8f1e1e343c88ba48617119c230840481a30c2c06887770d8a1f64030430b81a21ddc36287d90daa1e0c2d2861d1006029c3bb86c50fb20c2c20e8d8686174544000840713f61424185875d2b5d0c2e000840713f6454436b86c5119a14240eb87830c9a4cac18588b706b6143428994428a134dd40478dc889f31e6494b44d9a57e29f2068c4d901a113a66a9891a89b31f241f987070e0a1e6426c928f24be513422b44d989b2563c54344d9a99a134666b8a7c88af0bb41a9963b24f50346068880287c71b9438891a286ff076c67f43598b9630ba068c0d106fe524c1ac861d09f10d6603080d106b21e541bf83e302d205ac284884f104627ec1dc84e887c7524c3e68cc91a022c6c2fe83cd1f163e0c30e837726ce53348148c3c86ff01841ac879502d205ac06888cb0c3a52ec018837f2bf613e21bfc2fb11d100ee0e9803a86f31bcc8d1435986b2034422b837917d60dfc600437988ae0de41ac80d100c20f8c268850909b1134628484d102a6406c8cd4509a9a6208a1f1c45706b203441f1445786f20d64068845715ba2fac6008bff2272247c40392e117bd12468228807072d115e068835906f2115c18085d702b2585222bccc91a02124458d437986b2034403086fd06f2115c27cc4d90bc23e2a26ccccb18fa17ec7c542458e520b4c122927889a31784b0a43e3999234041bfc5fd1f150de61ac80610f9a13e21acc0d12bf9091697794f4839f0d6c0e740d187c601843e680d10f2a05a41ac8245057a21843a480b32112168c1bc435f96923dca1acc06101a21e540b483e30b4218743938359060a142428685130ec21d54a66882b1f063dac1f28f7706be29f21acc06107c603443ca861d0e4e1684427835906f21becb5590890956572496696ff04a10de6ad583a10b960e74566435980c203443ca861d0e4e1684427835886bf244c91043598f9a1d843aa80b310560de49e083e081a30f8c068852104890af61bf82bc848b0d647c54131810a59c2068c3e300c21f3430e84b7090e1c9c2b183050ec21d6c3aa80b30a12143426884d901a216ac543831f2b59034674387cd060a0d7ca119633005603ec080809f048a105c40c813104f6385c85680d08ac70f8c290c38b0742173456f43e380c20f8c46587950c3a08dc29085a3209a1ebc18085e1057a2d243b08f728a4318743e680b30602178415e451d846a00c21f1c3e300c21f341ac8f8b09f3187424394ad07be028c7c144e1ab4a56bc8cf44d3a6061efa1f1c5c707c5129e07d963287c717341c58be487c3129c1f183e11ed1129e7bc83e71ed90af615e8fa289131f3489e44578f9a121cadb87270b4a0424b19437f8c4618947cf435f81d224a21acc6231f110c167c486291f0d05962f7816485b33b9c7f483051f690b5e73e819b1e1502ce3a480b285a31bf488e425d84ba17142e48c2284bb312c2e18cb4841b5a0466e8b1684173b1c71181791e85071662684f9190503ae25887490dbd02ce3aa86de808711c42368762807f163c01f8783016603acb8980430b6218343fd88c7004103ae059803f0026163c36a87850c92192c3268015008606b43fd9151014e34247dd87b70f762efca2383b7088207b485292ea808702cc01f85910b1e00543fd87b70f761fbc10581ad00b6000401c85eb1b3a36146cc84570426159c2b2861b001a29846ac8d8f096e04cc02140b3807e19243258385016603ac1068a8d146e2a04542878f0dd61fd40e2420d81d6163c01f865300021e140309151014e511c3dd81ad157222444118ca70a96350a075c03f0f0a01848a880eb003a007c0b6836d231d03ae01f878300c21b542d285d722a2511c0a98d0901661fd402d858f0ca61e141c2857d014e1eec55c88910b8e0f34106904301d507168e4805a816700fc36a80611f76200a01fc1c50ff612240e287992afe14cc01f80b307662ef41b482df199e0dfa059c1c50166005454484890f3255fc17487cd010e00fc2c8858f17fa0b5c1da825d05a24ec45bb87ef176e32943cb810f11120d241e18a892afe14cc269897c85af0b7c16b961719fd0b5e5fe8b19045a0ae41c283c723560d7a0e2c4890a661f34059803f0b22163c16b87f5094e56ac9d881c505b20b4c4658359134225ec0438a37133a240450d41c589120b5c3fa81c5094d0b5e24482d701660054544803f057216442c78bfd077a0b44aaa8b76891302cc00a80610ff6082a23fd16524450a46026805309d902ce14887fb052202cc01f85910b1e018429995ab08fe01b42d896f50c1a0084290874d20a60dcc844447f86b20efa1b7c3cd1f290c4e3c984f0852302cc18987992c6a005414843138166018416bc4e11005071629995ab077d02ce0e287ef038a1f2c01f808727620eec1de8261016614cc07841c5838a1fec0e2803f057216442c7838506264ec41de82d905a60b6c1ac89a10a3a0f7c02789b70d0e0f1c1b782d72dea175c821815306210dbe2c98aa486270dbc1898cb90b66327a16bc975009e) (ReplayFast.packedGroup 6 0x360c04093e7289e091c2f6886f001a365c22a80390f0a1df4325864f0eee483c4de8a6104e21efc6ce8211280e01a442f88c304f61a6c10c92ea84e3039c03f801300ca1e143dc8deb26561fd455c81690c2907fe6cb88f900ca00043bb915113d62ffc2a180130ff6089414c8d83058e5c2c58041e58dae1e143f583831571019603281e50002101c36a86c509661e0c2d287fd186901960ff8064802320fc422801083ff1b543c181e50b4a000420387fd0c7209c2032c06503fe0576624815c83ff01940478001080e1b540ff80e50c7e2a2a0ffc0650daa1e0c0f285a50bda00342ba8621000200e4437864101d2076c525851514c223848f18d97064607fc28d87df02a101960f28001080e1e0c3c287772b7e1ff4032863f04e101963fb805b0ffa1e143bb878303ca56fc6328d990c8235142ba8a4b2d9623840324c658fee016c3fe87850eee1e0c0f295bf0002101c3628b17186a41042ff8aa8862f099c18b4c63a53a0eea108c211041250146d441e583ca18dc3fe88010c5e18cc63288f918c631a2632c001080e104c8e780a7186907960f291510002101c3fe863304e3104c61a41e598ca000420386d50dae1b143bb808f1816004c400862f0c662a2c0738deb0f7e0794a02827098cb18dc6328c699a2e06046b74c658c6e23e4400862f18c74c149fd93e5108d3186039806d0a51317e54087d8989b04044834c49803e01bc08a4c439ae2060c6c44c3d8566261a2b6c5210ada42ca615d0532c19305e2cf9298982315b4ad542838506158a4b5c2ed12d64c925f8c20717e1129e36986db0d96129a607c7cd211d302e0008407299a54842094bffa2a201825fdc61b112618725fcca7f04de2a0c86f81e297e3186489d861c947328e477d4beb9e6a39bc0c78efc930f261c1a04821813a16840b7481399ae23e205ec813104202f25f2ca131dda066c5da4bd78506284a51dcf8314763bfa5e7c027003a009411c88b2978b27e46c34bc1832a3cda5dcc0250231125673a8495053d2ece3a58b20974b0334b2880ca97373a4c78e818f1ea1299e5338dfb03023ab2323cec1030e3872226c45b08b21132099c64702663df25ccc64b0f9a121c95a4b9181f6241a5c6c01500d52e2e39287270c352e067a081811c4122d684b84408b0b116445a858496ef0db41db4b57846e48e25a4c17d1cbd2c663bc877f0f06563a0dec1bd2b951ece08d811900fa1eca414c0e910512c0e2ba88d10f0e210256fc7cf2bd1224636a889095ab0e7451f4ad384b609b436f4ab38e7a3e5a341c6830f7d20f62bc80531079127625a9511093a535a468c7790ae91bb64c283c70389089613088d1044a5a12215c42b0dd92a5e79c817d1d792a0638387052999280601a80371d6526fe0718a808c4f189c7b8486f940221bc09a8ea282f705ec7c34137937e04da540c4d515012a4e22c9182826f3df409b8ec4910351fc44081be951f0e9456a4a899d7604e47c441619d4a3bcc0bc8e0282bf058408d92c702be563a53cc01314f10dfe11a882e838b07141bf417b9e7e05ec76149f9873a27e2542c4591029049e08d8119258e049a2c2c4590b0909ae1358ad293ef0e2c4fb4a3f947e2e6a540c4610a4d29e611b870714fe2a0c36f4a739ffe15547914a3f8c4228fc5cc4a51828a50fa4fcc38b074a2e321acc5cd06b10aa61e582a88d5338840c38ec488ff335c08c853b20a50f461e8847f2cd5155e2e385cb184d15462a885571e4111a63cd86a913f211a43df4a45a1da43c2521d5751e6528ce5198f34946b3cd40be8eb89467060470a4a2d92962bba514c2bb1619288e565836d1dd9287e1e595c3218e236a50dd2311291281ead9896493ff0f2c8a249fd873a2f124fac1cd184d1d0e0e68c9282cb0e2c0b24475a6f21d0c05084752cf91dbe11883d10edd27cea3184ec93ab1cb45f049b78b8226da4e8c1cd18b526de2e98bdc935f522457245539ffa3fec2a98f1e83ef1cbc0fb868c935b335c91249a183f6525a4cec1dd2e3126560be8ee29327247c4038972931f1ea4a4b96bb26c90a1e1e1828693130bd4ade498784320d1a4bec48d091603d4018458986a60ed42c4497b83ce4352318c11d0ab90ff63c783fc816f1e6c9bb4093816e41b431884a90df6024c2554975847a5932134c7cf04d125061d992c492530ecc94b4163878e058c89542f187760ef417881d103d9246e1b68b2a92273e2c4c78e2285f7090417d81be92031b3452584f4916f1b3c36c84f0905716b44d795be8cab20ac7e742058caa08147d882091f9922463e686c90da2120476948899e6e064c77f462b8c563e523adc75b1e72067c7774887932a221a311c6231ee521be5008ec490ab215475e42058422081242ec8530b551f1608487c483bf087c0ef485b810a01f42934225844a1efa42ace4b032a3aaa411c823101e064472e48478eee1efa415cff51f66281c71c446788ce48c2411c195101d206604692cd03ea00c2407ce991eb2063c79247c7851e0f7a3d0cfd91d2a0a047e0479787e6200a3b9c6cb0da61d8a3adc19303323c021f0c04b008a39da13ec3e11f0609f47bb41418f5e0504a2a474d8bc2332c2fd8c7c8e572bac4c38b188ddb385c0c08f368d831c0c55946bd83a224fa35bc823187a174465346539dc2150c2a38edc8c8f04d4323463181d2)))) (q (q (ReplayFast.packedGroup 6 0x68a232c79f08c92b4e88194a5270929ce1c595e0914f17dcb4a45539c2e229c7b545518aa615445394ac996ea0b0c6754975aaae1642408c9751021163e2ff858e8557464415582a2955b038c8fa4673939219ca000c001181d2a8e0008c108adb00042b64a9d80022f3a414c00110512a560008bf0894f00042534a6f80022eca532c00115bd29860008ad294a300045284a4b8002485a134c00104d1024e00080928f8f00043e341418002050250fc0012d6116be00085ae942f000454a40b3800202ca244c00109110b4600082d08a4300042904a0580024f024f9c0012e2127be0009632851f000414740eb800203aa4f5c0011779277e0008b2084b3000412c49d7800229ba4dec00113ad2076000881c937700044ef42a380020a8a4d9c001136526ae00089ba91db000447641cb8002072a04fc001013d12a600084a8849f00041274675800219d2498c0012d5524060009302871f00041c7467f800219fa206c0010819021e000808691f300049b548cf8002233a474c0012afd238600095de9167000445948cb8002444a463c0012b1d230e0009132915f0004a114899800257ca445c0012115221600095ea90f70004442486f80024d5242fc0012af1217600094ac908f00044654845800252da421c00126cd20fe00095aa8123000404844cf8002133a411c001287d10460008410863b000418e44f3800213ca40cc0012895204e000943c902300049dd456f800215ba3d1c00126b1102600084088f1300049ab478580024d723c1c00126b51df6000932e81e30004078477780024c6a3b7c00121551d7600087a28eb7000485c4751800240f23a2c00121851c5600090e88dbf000484346d7800242ba36ac00121291b3600086de8d8b00043c4469b993655ac5af464f825620f2321cc970c863262326c7a72d310c4e39883128b2300a4017848b0e7d145628a85908c9733b42f88cd28c9304049ca812c8c6b0004a2a462b82b605645fa46158dee1d8a2f6c07d025917661048f2e8b2333542f88cee8b1f17f462e457b85da0d0a00cc02b00310a7686b800101c20a7228ac5f72cb514266a2811b0232335c03e80250a765ab450244d3aa5e3e8a264c6d1091a21ec344449d890e56a222ac00109a5112e19e964f07bd104e3ad862a863f000418f43f787ee104c0cc81a11cbd104e1fb8f43032a39f21fbcf9513de3ce21e8c1e712110c8ea3c832286970004a29432b800258d2193c00120990c8e5cc89f28637000456995c0859f141c24e42718e3e1dba10cc71f07a1084638f8a1e841b013440c41ff82a6208a0f2c85d121d07862f5836e80b71c5402d41b1871224c20aec2ef11d1053e0288ad680170354005412f8f5222ba053c53b036101a657c8a8680cb1bcc3a2405b8786432a01fc3d3135500e660f8b1d1841004e6a286788023162c01f400d8eba200a000c211001a00040f2815c801b0574000814900b611b4032803f0b2d000602d801327c20574236806500021b141f980611a124cdc3dd876127fd000600993e100b627aca90824701d24bfc24785ed001a05742368065000200e436b87850d8a192c327864d2d424e7c99a8597029e29846c7932b025e112c1938ae1213a367454e8761102201a499b8011113212dca178d9e8027016c0ae80650daa1e0c01f88f901d207842d280a700261fbca15820d120217620f0c15d00ca016c01f88f90f06029c00987ef2a420862053c06500c20574032805b08da00fc0a7878511f24e7c0538ab880b70574032805b03c200fc0f2d447159107860ae805b03c2511c63441e183c2057402d944716462a8a0f0c15d00b60784963944d0f760194634834b07ee0c6c30e41e182ba1eec02d814903fe01943c286490c9e078408a905f004a29941918013289a1b3436280af0ec60c6c401405b82ba01943c186d70c9619340f2805b007e163c2c893e113d617b42bd844107ee4b3406e942b142e0b3ca24821f27fd016e47c815d03ca2c8c03287bb04e217b4195805b266a1e14325864f0ea10cae2f08d9884e305740f28b2325de192c32696a100ca1e0c3c287772b7e34bc4218d9913021fd403584c918f107960ae80650002101c3c287bb11f2079401f89eb2146104c2848c0a83cb05740328001080e1b540f2808f04e10796032878303ca004c3f78219985618620f2c9eb02ba1eec0ff806503ca18741fb92cd285608644014271a0be2a2a0ffc7b702b90786963815d842207fc138815d0656211c22a80fb0f0a1924327881318920454192808501065ba40f0932a88ab0cac42381ff111609c40ae80fb00ca1b5c362864f0c9a312408a8031010a4f940f087fb04e60ef40b58060865707fc9fd827198d209c442381ff00ca454403080130ff637ac9f28a6486470c9496b93fe86371fac859427183fe070c56441ff83fe084603281ac83ff019436a8783042207fc2d288f91816004c03042198d9a1b14b33421180ca23e40ff8c0b0026018410888f903fe17b4a3d8c0b0026023c032864d04321fd430887eb118e01cc05382712d120e6c1958bc484e31b3436b87850c96193c61e42198bda18d40ed8c0b002600040328407100627ec30e421191f207fc6058013011e17b40008065080e1b543c18a8b010208442bb831b00c1084647c81ff18160004203808f0daa2a2c55691cf01ce) (ReplayFast.packedGroup 6 0x1a7c5d140a5856602941d585d70bfa5c3464442b3a9160a2c5b083d5050e2f7c86283a518260d8c580891f100e1f4c8ed83fd173a3282052c28717be0acc24384250e4e211c60e8b01014a0a2c5b083d5050e2f7c3e781ad07420aec6098553194e1be418d86cd06d63862212c2b305162d8438f828717be32941d585fd1912253c65187a505861534b4c8b6319422c041ce8b9d17450eae652828b16c25a441ce83a507422e8c1ccc43d194d0ace60e828b16c21c7c62a85ff017611dc1598ca509f6131c44e928485671fec35b428b850e2f7c862828b17460acc6548399194e0ff41d586572392328a1ccc399194a1be41438bdf118628dc94e81b5294a1f8c4f94399850e2f7c1cc83b316020acc65496990f4a195c6514399850e40ec5ef42b3850e2f7c1458ba30cae328c3f787f5194e3294993891511ba01841438bdf007a079caac929d2c2e167cb4f8c8921aa3152145c28717be0a2c1cc8ca9050e2f7c1598b0105de1e7411e8425192a23a464487a72d32329450f86b6884b17046534399850e2f7c177879d146e0f6c90f87331dca1fb44f5885300c10ace143954117bd0a1e1438ca907a60acc5d1842507323294b5a892311a6200c29282b317460a1c1cc88030f920d4c65483d3084a3294b5a892710160bb434795af2d822c041da855f810e428a212c5fd0bee1092292c911087b465c58042878a4a0acc5d180f1087a175c3e583530fde1fac3f38ca726ca15b4143944d0c2e4a3c4b2859d13ad14961cc8ca505662e8c078843d08f6175c3e5835d146e2c041a995af0fde1fac3f3868f194e525c9b2856d078a0a1c0f3944d0f8a185c838896512d616745b0866107d511ee2af806a887b55645b083992b3232921ccd48d29160e641598ba3218a0eb45b083c7239a328c38b8379163a520c58044259912103464a42b3a18a11ec65393632c3a24345b082b319521fd4862847b194e4d8c486961d16c20acc654843d05d61494af38b01110a30741e289690d7e3294b6b8c5509f6109223dc7ef078a10f4654871b06c510f664a8167218a0e1c1e28879254632a48b2891926c65212212cc550e260e1c17f83fd264e2a7c99f891505720b0c580889d16c21094ae884c6884b02e41834363a22e5a5c6518c55129e25c464442b387a640b488b92c122720acc6514287871a43141e2828719520eb48b0887916c2054c64a8ccf0f9a121c6449139123e4114403839723b62c043128ca0850f0a1c3fa8ca4850f0a1c3e886110cc63252143d5590e621ce43e5838d218a2d84b0e959105864c64ae9828717461a3c27b8ca30f3a0bb41a995af0d2201ac0088561194249ec7ec921529c10b262928167078a1dc445d42b3835e322421e8c54855f0e34a5441658dce55b205ec2c705862af40b28af30e6624f415c9559017a2b6411e91fd007a4f5c94e8657012a079c57682af06b20acc574875d111a1f5c41f83be85674f5c3e586c715c6182c1278aeb0fae2bc42e28ae4855f00f40fa823d27ae0f7449e9605166220bc5748aeb064e1f542d98af0817b0b1c1618abd02ca2bcc1ee95590f960abc56680bd023f0d4c2b640bd858e0b0c55e816515e60f141578acd02b203c429595590bae0f7449b893b05960b241ac829303ce07ec576870f056612dc3088ae9131e109405e891710ee4a341b140bd917e20e42cd81a3034a11ec08f80bc85672bb457184290d8e2ba42cf86ef1ead0abe1e282c702ca2bcc1618abd2ab2175c1ee8733057215cc951896902ce08a435d86bf15d24d4c15982af2c0a580c57680b903ce0d645718429113643522b9c2c702ca2bcc8b28919264e0d8e3f78af082cb0b1c1b18ad902ca0d642b9838b081a21e4574457387161c4456682eb02b221e4b18816315d21e942eb85ff0a662bb42b98ae286c705941ac82c705862af41b1971b085f103461a4363858e05941ac82c3157a40ec57285bb15d21f541954165885e0b1c56c82c702ca2b8c878891f07160f1c493880b124a20e482285f90e220b0c55e815907da0d8c0b181a306921afc174811d2ae61da4576442f858e0f340b28ae321e2249c4058925107217e416382c3157a0f5c94e903b05ea054c1c281a307da04741a4834082cb0b1c21782c3157a0ae40b28ae915d6121c30187cd0e6a153c67287790f0e14ecac685ef02da025411f849d0562417428581fb241d17be49e80a682cb0b1c1618abd0e6a0ae42f791c702ca249456c8839079a056c0d280b923f910be16385c715c90d6643f8c2f0ffa0d621c9c5eb07a60e4c2178329121a247c824496f879244821acc359177a30c24a2c3cd128a5afa1acc3cd18520d643cc87fb185a25bc48f8927208a202c5e28ae7232e4a5c5ca83b32b262f2a5e2c3a12abd2ef63f78359985e30a43e8835890ff174c60c443587de21fc43e9045205a10d25d9c74b0d992c8e2cf852095ef17f42ff8af695432a8458b418b83165492590cb1f21225a0228ec2390a392be657c85471cf52be6a968197170d2b860ac815b17ed2b7e9e784ed0e5a5a82001d71700064682325c64b0bee17f46604a2d8f3a18d49b2458f87ae4a9a139d313145a163a054c89f261e02a41394a2d8bee4c4a36ac6fd0da910e63c98439006128365af968f190d178e018883d01f2178a4a5c94b141a28b24edc2c313b52b5e2f8879fa436)) (q (ReplayFast.packedGroup 6 0xc4491d8821022e0c2454591cf0fce12a2010c02300da01cc0288003039a478c010852709ae12e4037801f0356007405f884520da1bba0e6c023017e0d74037806d0356000c028804d009e01cc4018799039a128401084b92586149c2668705117d073603680bf00a201c449482e6817f01bc036802303560134027801f003a05b4188800300e201cc6248a1d15962a1c0be91cf017e09b412d8d710fd600845fd84d71051008e001806f003e0074026804f051216c4317802302da073408a8a1c839b014c027817d2439008e0e6828900de01b400f801d0522000c31981cd051201bc00f88210dde01bc036802300e201cc8e780bf25a624a20e6c0030c5e07840e68917000616c414485d700a6007c00e804d009e1c443d387dd123e249440388390d3205bc18883c10af629d40ad8ad68af71704993857b13311a66144806f00da007c00e869901621bbe3778309803e0074565830902d91a662d887a70006175c48b87110fba249441c8633051201b4029801d00460134027807309021a64624841b0f361f0c1888a1d078205f43cf47c38006007c00e87f102d91bbe2bd81168b631bbc3fe85b10ffa000c303860105121f14026804f0c660a7c6248aa9143a12ec5a446ef8ffa000c8f186010b63296c2e98a2e861301340278303959629f41b68be485234b0c4bc906d022e2b2a0f0c0030c0a0a2400e801f02de01340278c39000503de4aa93ae8007000c181806f00da06ac2d84003860603dc148805300da007400180b106123124377863f03c11bbeadb80f68613007407b8291003e0134027816f0c7e19e2181c0f700a60134027806f00da007c00e83030c5a21b2181c01d00da014c07b83090006013c18185790dde27b42e88a2e8ddf014c00e80f700da0c2400185fd14161744526430981ee014c02783030af2014437783090bfa1794548430994aa17ac52f40f780de01b400f801d009a013c3e180b101ee0a2418486788a2f381c0c78df681ef014c02783030af203dc28b804f003a007c037806d009a05b440847c380da01bc027804d003a007c436806f00da007c00e93b502da1f0c0d485b19892014c02783030af2013426995270a8e16c23e1c053009e0c0c2bc851701ed16c65178f9d0aaa3c2a181c06d00a600743e1888d0b62000c18145b180de01ccb7a8596860716c43e1888d103603dc3fe89370606289c2e98a0e860701bc03681a9060524de2be924e922f014452085d3155516c644685b10fee4e7a446c06f00da007c00e804d009e21b60b78811835219e23e1c01d00da02c4026804f0512312454d40f781ee28ac2fd8a5e8337066c77b405180a217342e9867790020292184c11503c3007c00e816d009a013c489836d277d01463fa804f10020c2402680510ff619e48f1801f003a05b45468053156e07842f5836d1f3a3e2c1d086872dea258452d88471119014640083090cee478c2cf801f104224dc3e787fb00de01b4028801d00e201cc3fa82f50af600843e18949022e1bd479d881106ee40e453e4677926e1fec0298687154a20041848051009a013c3e289170cee21b417a87b90685245e028804d009e245a49bc7fb10020c2400f801d13ba05b4539857b077524d61d98380925f1c140d849179df239ac0c78f30917f22ec33a89d9058e24d245dc92f12ba0aec4c1488d911a289a44cc7bb06bd03d61ed80f48a2f0f6445d40f581ea145c44c48bb85ea463a44ec6292db1226e98e88f1122122362148aa490ff1c04ae441cd839a293240bc7eb2a5515ee028804f06a615ea3f8c59f064d1f561a983428f8b014c026804f12fd1dc638e83788e271c4cb3247698bfe17d4677475d94522db2397c7d714f9188e3118f708e37547c925470fa19a492a373c47d0dcd0bce3ce82f30d891be638482350d991bbe02680530522528c63046e78e121b321bfc7090d9a08e41bf46c78e121e0a27dc71f2ddd131e98785ae88ef1c4c23b84fb098d11d611982d324f24bbc8b94245846a09120d8c7110dd20b1c116931d071206c447884748d770f341e28bd28cc706b40f040eb8906009428e80ab01d5189623093368427083c109874081b3035406c8e5f25de3822048c0bd16c5010604880408c170ba447445ef94ca27ba2d9ca99154115ce33c8d451431154e05389f28a5320fc3f588528a4b174c05244c1878e5b0225ec3dd134112e603680730a52008221ec4590276205a218c4e3244d1096008905e87fb0c5436243c3827e51621d5c6fd15390e661cc8e911fe212ec7f7439987323a3425c8e8e873312f4260430d861a39721b1c6f911850c6e2f8887e856f313c6238c1516a21e947a542b38bee068a145c20b24a2244a144c06f00da06a2143c7350e5e4302123c3c305120ada052c0a519520a1c5ef824705162d841598b0105760f643f882df06c50ace0528ca9050e2f7caed824785162d841438bdf194e091c580831b24762e8c1598ca5073e57c4993431b814a32a414383d917bd091e159828b048e0b7c5b082bb014a32a418d85d7035a41ec1b1431b85660a2c12382df16c20aec18d836385162d840d68a4e86370a2c12382b305be329c1d18b6105760a1c5ef81ad1ed61adc030836d27690acea4680a585663294052843085670acc0528c950bee0a2c5b09691074a0e841cc42b3814a32542fb828b16c2) (q (ReplayFast.packedGroup 6 0x1c4401c805b18321e9c1c58363076a06b47c6405b814a308c3cc838b0e2217ac0ac8bc70c16058a01cc3c70d1e016c61087a50e2e00e4611869121ce307c493880b2d822b9467b83628073016c00b80390ff6309201cc3c7071a00e202dc05b183e086461187fb184a08a637584dd0451086602d8c1f0d1e1b8c10c83791849086602d8c1f0dc61a3c11582c304621c441e3821917260e545728389059908661618711070e0bac2978271048e08643d384bf0bae0d644628c0c872b1f241a995af076a021c93f405b8d1e0f1c00b8c23072a309446f946126461a2c5a581e700b6215c42c904511065094b608b9319ee2b921cac01718461b941bcc4dd04574c8c5a54229a39a2d2a00bc017123e0f1c88b94951841005e1e39045100e005c6128329072e2e4ca408ae4802f005cac98b92802f119461083c7222e247c822838b078e0de46118711002e08ac57240178f921e741da8cf72496128c4dd8229002d0e461da84a286f31f241c595a1072a26bc5a5436397260bac1c89630849b0d9412642a9a25214e42bd80f504b509365c985b50bd6084434f8553169508b6b57821180ca3274108882f014908461268065193a200464d81c117ba1c441bc821080cb1ff405287ef193e07045ee83c70f9201941c285eb02b206b40b8843520b23d0c5af861b0ff6326c5e382c710de2bfa032c065193a08b427c8afe845b019464e822d0fde327a116c065193a07045ee822d193620144978c1a845b2134032c1c117ba20ac154822d15fe1fe464f89cd06f21dc45af871718a632648928064845b07045ee838d045a327c1e386f317420bb41b186b50d661bac9768c9726f648521b1c2a903822f741c683ad16be0b4c9b7881c85530aa411683d1193d0aa664d882b03822f7457f83e3049b1fdc64f422d8fee20aa115c22d058e0b320e0c2a90f3a0e8c494836316be19dc1d187fb19360b0c1548aff05be08ac1d086e900c60e9c0e0824d10a2220c1d087ef13fe327a1d1c36316be32741d18aff1022304c64f43a3855219dca8e849303a22e7464b8c9d074a0d8c8ed891910160e8c64f883f00e21a6c39286d487470aa45ce8c97193a1bac33b951d092607043c683a523b624548d2865b0d1e2434816923b07821e741b18b5f00c220a450642a98cee0d8c5af8ba10552327c1d18c9d073a0f2438f87f303591c7e1ec8f8287470d8c5af8ba10f220aa464f867712de2e2457f42a997420e741b18b5f05521e9464c83a3193a1fec4298c9a85530d8c5af8ba1073a1c7c1548b6315fe0b0c64d83d1109b1fec64e46779082327c1c2836316be213c33b884d19363274429d6910bd61ff4052484f9082327c1b18b5f07620ebc64e8c1315fd19de4208c9f06c62d7c4268c9d07662bfc4a28676909b1f441e883be90831fdc321c7ef00c10d8e1b18c9f0fde0d8c4088c9e86c740ec32b8c990f4a0f341b18c9b2d322bfc87383b32a82247c64e93a517410d8e94e94a50c8632741b186f780e227ca321c657253a529481d83850f9e190c37b88c300e21bcc2908ba0905f188441548118fee0182379c39f0f220f4457f86f323920e8c64c4065874a20ac4088c9707460192415c7d100c101961e68c99222e247c4038065174231fc108c3d115fd01961e691171246234c3d2871707a22bfc0328bdd04221a3c3538911193508463e7835305da56bc2ca8143145a0d0c1eb81e704222d7a1d1c3d115fe0e8c4088c9725f6304c5af48298b1620043df95af19360d24a478ba087a30f343e883d117421e441cf8811192e01844008c9b0dca1b8446a85ff2d963264add8c5290230f343e8865110210f461e683d1074a207664b83cd0fa22046030864323b6243481696972272314c3ef8c8687a333dc4ce89050d1e0f4464c47e38b9a02923efc607118901e608082f5064e01e4053812d00fa23623e2c45908ba40523e1c6d30d96038c3b747c18022050e0a1881c8f3f0ecc81d4795ab664a3a3c9c40d0c391df649682ce8eb301343be47538e0a27bc9da42f38eb64882001c00305e50dfe001837e81d7000c0754529800614a22a9c0030aa51476001851c8bc7000c2f14439800610e2054c00301511cfe00189748ddf000c41546b9800622522c8c0030b210c4e00183128d33000c58141e5800607920e7c003039d034600180d085ab000c16a466d8006539a316c003137918a6001898c80f3000c03c425180060942313c00311d50576001815c8b63000c46b457b80061ae2293c003119d146e00188b2899b000c45544b9800622a2254c003113d0fae001866c8613000c44b42e180060faa148c003111d029e00180a68513000c28d426d800621ea12dc00310e507860019428839b000c43041ab8006214a07ac003109d02fe001884c8113000c4204073800620ba038c0030fc501be00187de80db000c3e0405380061e52028c0030f25013e0018758809b000c3a9403180061cfa011c003006100860018088803f18a473c401d9ee6189c7b7400380a201bc0368053003e0074026804f00e201cc0018023035602fc01080f5039a149c26b84cd18c218b438a816f05c222ec25041cd817e008407a806f00da008c0d58051009a013c03881cd05c2078445d817683c300843f58002839b008400187eb017e08dc01087cf00de01b401181ab0006007c00e804d009e) (ReplayFast.packedGroup 6 0x4e540e58576897f18842f283c5035a3e0c3f58f8a896714ec01144a38e62232a241d12902b9119616982332c5510ee1d289fc886b212c0f1442f8be2419a00fc01f1cf51096a9d950c80cb01943fe85b501490ffe0808db887df11f484d86cc87a315d43c38342872f1a9c30a439593265a9200ac397168e028c00a8b392d9217fc1ca87fd2246248c46987fb16822d0c27e90e3157608c42e58b36872b0e5c5a3801501462d141ca8801167217fc891891f100e109200ac39707be2d1c1e88b3d002a0ffc5a29139123e201c1f78397168e2004212c97316850ffe3fe8015072e2d1c1ef83ee802b0e5c5a383d1167a17f43d380a307fe180c5a087e1124e202c59d85c50b862d1459b87990ff62d0c00a96370c8a2aea1ffc39707a22cfc30c8b3b0b721ff45a243d187a218343038b3f0b6a2d021e8cb3b072e0f7c5a383d10a6633941f743d1872e2d1c59f85b9168a1ff459f85f707a10fbe3318b4087a305c40d69694872b0e545a043978fee2d043f78395968a171459d439182d6096a164ca23050f284c0d0968084631ff400a40a9821e0e7477140158592578c39c848f0722465c38387c9035a08c430d861d0f3212047438533112623a4b1b84110a4e1aac00a89ef0a3a5424259853f265a216c07780a9022e0164333839508aa028c14385768463123c1c88231232e06b416495e3072e05c424085a52e1a11fc29d85e10797241cb404397891e0e440d693b5093e2c5c8cb81ad0592418c20942c98e72123c1c8823105920e5c0d6849f0c3605c40094397a32e0f7c0d687070f921204b30888b07e6466c3cc8411120e572429f885b084a0f2c30e85e116410b261d9839684631ff41e8839104620b243838481232e1ce43e4919b0f320fcc0ba8411120e05b44f795c9096614fc42d80ef14960164a3884250f7e0d247438481116a06b48cd8411120e191c1f785c71776218c60043ef98b62f9c65983c508520e541e58c9287a30e4411882c902e22b843fe849f035a186c7a140139532004c58b42c98e720ecc11b82f5070240ec39b8715108a212c37b4231872208c48cb82c90ffa127c0d6861b07a20ecc11b82f50702335c5a743d1835a05c45708f4286cf0624a9542c9acc21ff424081ad233648643cc892917b62d1c1ef80a3255108c61c883d106ba08c48cb8b9f17620d9c2fa817107160f1416483ff035e07ec4e7887d0876120c25483ed07de0d2415c9573210215c4b0d8a9886cf2e7c59a8367176108c6b309197173e2cd41c5815904620b0cac091bb24c50f461c882ff06ba1ff40d6842f2cc20f7c3cc87390f92294c1e88b7b078a158c1ca885b149510be1ae849f0c3605c40ac8f4287a31ff42be83d10f6e4c8a1e8ca5316b62dec2f4959309fa137a1e5c4811d0e14cc45a834b0aed0eb62a38ebc87470f7c948439f87661e5a1cbc7992c6d0e4602d82af0ffa1f2443783df014616240d687990e721f241c8847f072b3a1c77680ab09521b1429d816d152d0e460d687990f92057c0b887c915961e2479c817d10a90e26a098928870f1044483437986220fdca0f890086c71cd44ab430b8ffa06b2157c2af05d7171c01c42af855e1ff41759197172d0bae3cc8707073a0bac4948bcc85d721e45298c33169a08cc42f42af8aae27d461f424d846a54c2123c0512c9508ae99187b90ac908a60398520843301cc18540bdaae60f7a048c081069900e6116809116960b0c1148c27017a2b94374803917920f2c00b8c250e221ff405282191246216446988db12221c4c0f3868f181a50e4610854d049a307a10cc0a50452309c0488b4b079608b4b5a91172d2630841158358817b00e45e48017184a016e1d984f8807308a4613809116960f2c11682c3002e309438887390072091c11882190e822b94a4f805b183e1a8461091171212247c0f38905208a25a45c94091802e30941168229184e1ce405e80910d6a527c3748c1f15ca08cc1578bc9078e016c3508c21222e247c822896907222e4a157c22d017a02443748ae5002e1e7c61240bd802e30941168229184e23f4123880b179240ec1c283b3017a0f341f7409185d6249c4058017184a08b41148c2701222f2401c84c12cc62b9438382330ffa029427e8c0d10be0aba175c2eb1792024681d838501210bae1168229184e1c4400b8c25078e5ad487291170f4e30841ac87fd0455024600b8c25045a08a46138711047a0bd41eb95d922ba02443d28c20802f08b41148c270e221b9400b8bc905d62e4c993839f0f2224544698363169608f41eb915d239230821b1c22d05d62e4c993891910160e7c1148c2705860f2c1f743298b161902175c7d1085e0e941148c27002e2f24116871118321e9c1758b4b05862d8a175c22d0452309c388954101210b3689783db035508a611487f701490abe2da821084531fbc114422d845a0abc4008c22855f08a405242718b820842116c7fb184508a62e68c24802f0f1c116891f222e30841388c23002e08a460f4271878e08b448f9117184223cc01c931921ce5ad45a587a706b244942ff8c0c845b0e341e39045100e0ca4945839723b62e4c0a98ae5183e1c6caa6924b07f616ac11642478e220f1c47988f1100e40b488b90e52d6a30843b287a706b208ac3fe82af184908ae2eb80a5118a179c60642198e22226a02dc7fd1846))))) (q (q (q (ReplayFast.packedGroup 6 0x526400d81a901da037ca7782e703c20c6c52890b1024e170c3e487cf0d9e1b643e5805f13f213c41398dce863706b44cd87fd03be45a418d93832b1a4ed4358431b835a266c3fe81df05ea56f419a833322d21f3ca7787bb0f72281418d8699077e0d648f88689266230d21acc71f18690c6e13984ed2872100422141df877627e4533401b85ce006c0ef81a901da53bc0f0831b294a06b403a837102e653bc3fe8a05077e01c453592308637077c17381a901da53bc0f081ad0ffa0ade25a8c3483bf006c0d682e700ea0db41b883732d0e05cc0a9950d035203b406f94ef03c21fdc3d786370ffa2814136832b04a60efc05385a30d2a41cc53581bd03f248c4a3c844703be0f8cb678b59056e47e44f1901283bf0f2430681870ac901d63fe83ba803705cc17381a901da037ca7781e1035a543403a833506660cb40ef817102ea555cada9499013e1eec3fb87fd140a05b400d89f9139613b42a8923106b21d0c348849a83bf543417394ef03c206a43dc903b01da01d41968333066a5a1c0b981ad100253bca4c87bb0ffa28140dd8253151e077c2c185510cee09be71881871da1077eada9477294a30d403884ac80eb06b403a8c0302e6027c31b81cd25f901d63d781ad0fee555c0ba94ef2d0e1ee40b982e7082209bc0b689f703be1eec4e584170ce2194c31d83cd00e909be13794af0e4205d4b0f430da4b6194c1f18cb481cb05c47e9809519ca04240b64063867a300a02ec237294e06ec07282370f9e023ca358789289220d46789491035a0b9c0d494ef0b7a053431f825317120c6c0b78435071a194492f86c72e2e09cc1cc8063080e2aa41f3805d061a1ec4775840f1ff9101e0dd808f02de0e34084903b0f9e19a49e884070aa21e847718fff0a8e2d7218dc7090636565cb69439987322aa2203c3e700c73b6c0c480628637224412d41bb84de4e34541865b046e588c5c481bb063612e40b4905b0f9e200c3dd87ad0b1616542d2863502ba1e1c8cf431b8376101c31e81bb06362262203c2370cb6588c5c48802863708dc9c6865b1412588c5c481bb1006162c28a831b2baa18f431c89a68377142c9c6826f0c9606ec1a984348377192c11b938d04de142c0dd8381035a2824a77825308321f3c5028407150629fc84280df09e2054c5c4865b04b6453c8b881b70d1a593c32786b18d6217ec34887428d632744348c3e323f1193e24d83e3056d192e11b84071712588c32d850d8c82200a285c2372c46101c286850b0c822e2432d88028a1b09bc9e4923b247e2fe411095a48a17142ca8e94910b79142e137938d035a2a0c285843585ce10d2285d0bf00a6453c1ba86950685101e5c482372c46196c203863f1005101e203850d2b5a142c41f857520c629f2285c40704de4e3432582371712588c32d850b1005192ead790be8a172a0c203850d2b5a08dc2d2864b0a1609bc9c68a7f2b4a0e043448077206e1382325c237080e1434ad283812c4628249c6826f2cde4a54270450d846e4e3413781bb0702239453e44078f9e4e34137822108de08dcb1186b1150628243d584c70f0e0e0420887b9080e07442de825b25322314b378114880f1f3c9c6826f044211bc11b96231412101c3d584c70f0e1ee453f90bf17f214341a1856f289a29f2263c2210f9e20fc263440788de18fca0c431b880e0c6c61b425ba0b652ec12d45f191b24864b0980811479062e0c5952a890b4f240ba447d82e24a641934437a88a3372203c5fd06b10f8e2ea85d300710e36012802b0c9d06c60d88cc30ffa26020d8c1b10baa0d620d8c2731302175c0d887ff0a2a121423e876713f624c420390cd17d20e3499195c50d1e21a465e41b1998a0f344c085d704e609fc662864b0a0e11f41f1872d086e06c4a6b92cd09590f8e2108cbf219a240c82086910e0232f20d8c6570c962fa413989810a0e175cb7980c108fa33140d885f114d621bcb2581710f0214541d281591ae235d409e9085157106c61f181b10e0a330a2f8c5f10bee17f458545f1962a17c4587471f88fa29ac056806e8e370a94a0b439f8e0e0e7a389cf931e0215547c746f7851e0b7a379c3df1dd91bae1ef8a968dd31e7440c927e8dc7081c59186188d7333ac359c5d304211a7e06587270edd1a6e3338bd7049513063e684c085531e1c154467795821d72333ca2314f905761d7815c8cc71de418e452f8ef614ba1c8c04f07210106457804086ff1dfc1bf465b8f9e29e2134c67f04d11956036890a889f113c3e246458db61f0a321c7870d7118ee13786548c2b039c44045618dae15821c7c173071d12ae37d84aa812748e4049460d9c7e37c40ce8e048c17530c11444db852a435a267c2730c3e2c7a151c4db05461f0c26745e782b605645f945e1828e0c643d78a4a81af1ce406b45c38f9a1e12235c63715950b9e03f846a85bb039c13082dd0ea20b9a2dcc13f269d15f623185968af71ce44ac446d88da18ec4a645659dce3a9c0ce8e4e8aaf3af40c48f828a9b0a54a34452f862a292a27cc80f09bf137c0cb81931cb1137e732819d1de912f61e683c9078a2dec94e8c00838f190c3f796210d6d03fe3e583dd038e12f4516944d01fe4f8a01ec03d03ea556439983d7253a40ec11e82f50f9e0efc3ce80f1038e09b4208941f2206008c80f89b489bb59bc3af44c18a66) (ReplayFast.packedGroup 6 0x16c3e489f304da1fec149855303f21cdc3eb86cc80b7342424387fd0f921fbc0648e870ff6016c2d485a502ea14ec01189070136025407a964b0e6a127482e875322b611844da827300ed03d63fe81ad07be028c7ca9529232e0b7c7b695ff0bd62ca202dc0f5090e057c2d587870192016c3f787fd035a342405185c9055e1f5c08b42af890e1cd417040f5890e057c2d5853b0fde1ff406481ad05fe0f7c157848702be16ac3c387ef0ffa06b468487c901ea188a17fca971a8a4d9408c42af8e6a1f5c170415f8fde34243fe86e30192016c3f787fd035a342424387c90b92188c1db87d72c960f7c0af84e309ae0abc83193c50e26158c5d642af8ffa06b43cc87c9070e3bb20afc6cd14c2129c77641178ffa1f2407a40c98fde1ff43fd839f0ffa06b43f78d0901921ff43e483b105de03d625680d08193016c68487ef0ffa06b43cc80f501922edc5dd8ad10c9a2eb207ac487047a19d43eb865518be1362064c5c717562b3c4a28b2c80b71fec3f7805b2e721ff40d682ff090e03d41e680c9022e335c31185a5076e14ecb2589070de5032606481178ffa03d41e68799035a0bfc24387c90c460edcb25815f0dd5032607a83cd0f321ff40d682ff090e1f240ba859f0c461f5c1db964b07be0e3c208809b011e02fc7769063022e423404180c881eb0abc2c9836f01ea27ca2c9c1ab13e50dbe1d9805b06d60dbc2a985c7160e25145b2436f8ffa06b402d82ff090e1f24052810f0b86174461d870510be1bdcaff8eb6855f016c1ae8bd9073a1ff40d684871f160ecc2d4839d1f160bfc5bb836e80b71fbc24387fd0f9206b41ce805b0c9e592c1ef80a31a1208c432887110b26294c15785cb007e2daa2c9cf83002a0b0c7b6859313aa277a328c65114a630042e58bd28ca32d4c5bd464f80b61ff40d687ef05fe0edc311c7990ffa1f2468483f301a223b453e8a81150d016e3cc827f00b61ff43cc81ad05fe1f2446386230c9e1ce416f839d05fe276c7b58b7729b5188e17f87990f92231c193832b0e721ff416f81ad03560a4c9e6864f014a276c31187bb0751193e39c87fd05be043c75b85c71589192e49996b5177d17261e683c5171d08b62e485c504590a6614c80648c1b1f24382950909ae22ba305c7fd035a1f240098cd708220f2a2f1c7990f920f7c1a5832d139e15dcb6a87be87eb0fd444e85628b871e643e4815e8aa3043c052443d90ca29b215bc13f056d06c62fe85f7036106d605381b50b490a6e424843c85331ff42a894cf0fde1e643fd87cf02be06b43cc89290ff61f3c2e382990b7617445d78b1119be30cc5be82c7079a1c1475b86671d7a0b7c14d88f88aa301942e385bb0ba2043c6198baf0e0a23021e8c5511f36151c75f436592521bfc1b28ad280831ff40d6835d02e21fbc3cc83c50f92262c5398f390746170c6a280870eb60104a1b83d080831f5c3fd87ef0ffa1e643e4861b0c321cd4020815f0642182a1e8cf430cf2260415283d08b871ff43f78acb1d562c942e18f431302004457c80a48b871fbc3fe861900222e1c05245998ed231cc2fb8c84806300ac0128411006113c63e782f507021b2c36986dd0ede13c22c1c4810e1202acaa745658f0e0bdc08383088abf0d242c745518a86152c762451b84ce533227cc621035a0af2235c7f72e0907fe235899a833707fc27c819b1ccd11c6238846f0c810aee5b282bb160d142e7b68f73034239b2280c2ef11fd13fe42294a50c59137e3bb81da899b1c8c4a5422384460b921fec79d07f912b63dd855e892713fc4d14447891a008a221c735008111063a3874f0d9910d60d680d0883f1f3c90180e311861a7a20cc2ef09260e02121c7cf0a36090c01142c58f3a0b1220ac7cf1025073e0e78342881f0524068440785ea05c213fc0a7064d006e0a5801a83d7206c30184870f9a1c049da9235208209fc28384b12976023c08484150f0613340f5823b2599100639c885a87f71d844e0439985ee58a21a6c4df033e06840cc8e52861b116428085d115090ade96e834084e745541ef4075835a1fdc03a41d3951e06ec4fc41bd9dc6061c71d4075835a1ff408d950d003606a4a7782e703c206f40e980ed01be06b431e86371002094c13980b7186a105c03a84411a12110a03ac64909da11cc15b807513f2194c2a88039192631442ff849a856f1e6c12982f507224a9c1a186c103ea1bd45478653061a00e44ed859884e706f40d494ef05ce07840e98c352a1a006c0d494ef05ce07840de81d3056e06b406f80ed0c7a18dc400827304a610640b9834d2b4a56b42d283990d2a10fc270834114ae1bd454786530aa20f8c6484399871a4e542648440869b1eac6a98411069a14cc3378308869b1a5421f94ab256e0e4418483df0f0e0d0215bc1ad0c6e200431e86d1186a453c7e485a50f0e56b41a186811aa509ce12984ed04e61cb42218d09186909ce9e78c3483a703b40e981730f361c0420881dfab92529433641d3835a03b4a778637096a094c20d41bd835203b406f94ef05ce078400d950d037a06b4a7794990c7a266c0ef82f50f9e0adc1ac93452662272c18d838129ae1b241fd83bf04e60d3452b81d30bc50d6650d841e86374d145358a70837b06b40ef938305ea014c1df86370f9a16442d485a70d9212343bc853b1366008c0de83428037)) (q (ReplayFast.packedGroup 6 0x3cdc12483211e5d08d63fd808900b61ff458882c719b508c62da8230822f022402d87fd00822b72032c2350ffa06b40328117159501963f78cd700ca1ff411a81ad14f9019602d87fd048a1e643e48619082205bc30d8171035a00444f58b190c1a0d9403285db07a1091602d81710ffa06b43fd8089048a42448468127203e26047b98f7f07ce246c7c542458f32016c0b887c9082205bc04a82450ffa08d40d682c907e5091611a87fd035a1cba11ac2350473016c14c42358ffa06b4044805b076e05c43d98a868463016c114c5c70421087605b9110838b31143f0417f9cf6155473b40bd85460aaa044c0bd0f32022402d847c817b1ff40d681c50fde022402d87fd017a260430c8f43043a08a410e810d00b61fbc3fe80890c3226047a187c91f1605fc71187890ae508a602d87ef0ffa022430c87c90766262c27c88230ff6256411885e6843b016c3f787fd011218644c08b16817b0ed494785892a3a1fec1da81c50fde1e643e482ed2b5e0d4c90a875b022a351405e93e2838b1f240e283b505da12b20e2c7ef0f32022402d87fd0f9226044768619162d058e5d98274822701c44af86e881231cc437340898112016c20380890ef61c1c3ec87ef0766465c3fe81ad01121e1c3bd87c9118e2b2c59282610122058c1ef834b104e044a0b1c229152d057ea52816f020220f2044c7ef011214dc3e4821c8113465c08c87070ffa06b40af81c50112058c1f9809115962a5c59284af045322f4051416382be07148cb811907be044e3fe81ad0e0e0fcc04882472986099c56540918ffa06b402d861b093e2c5a044c15f038a1ff40d6805b0f920224118811307be21bc30d849f1e86179c11987c910de1c1c394885d0eb2530c0fa824512a6099c15882ab012247fa089c15f046207143fd87fd035a016c3e4816310de186c24f81131e860f34570421d8f321b120e2c237126902260af9197023208c43fe81ad0e0e016c3e4808912821fec0b1886f0c360a741fb41638ffa06b402d80a30bce0e8a044c08905a64b0c1ef40898ffa06b4383805b0f921e6436285350a3a02241b087c70dce013430d849f0c2a0a2a044c3b30111057e383805b02e2529497e816f0766023c3908277043a0e22089c05b0ffa06b430d849f1f2901de11c82350451016e12d87fd00b601dc3f7861c80ef1ff40af81ad00ee09cc089879900b61ff4b1b87fb0389044e139879911d201dc08987fd035a351477686ab152d044e3fe801104e61e64474853302c606b403b805b0aee1ff43fd856310b618944df811317c909ce0af825b0f3223a4307853300b61f24139834b05f20abc00883b71d0e12a424685e2855f057c3cc87c9118e1ff402d87992c6e1fec28f81ad14fa241c21e8a73130909ce3cc88e906d20dd4029425b82c6016c12d85e90bd61fbc2e38c5a84b7096c0af879911d214cc3fe81ad00ee3e5413987990ddd09ce09387fd035a041c1ba83ca84b71ff40d6815f00b60abc12d963f0ff63e2c28f8ad51f41096e02d82af0ffa06b40af825b0a122c5a12dc7fd035a016c157807704b61e640af8272855f1ff43f780f484b71ff43f7817b81ea3e520b1c7fb0ffa06b40af805b055e147c0b187ef04b6187407a8a3f0a12154476341638ffa016c157851f0f3206b40af80770f92058c0e282e1118e02940bd8b7d147d0b863fe879911d206b40af87c9020e0dd448388c714f9071628f8f8315aa3e420b1c7fd0f32071c29982af00b61f240b1919b091a122c293416380220e143cc88e905d214cc3fe805b0a3e06b40af80770f92054c08389eb02da0edc7438175091a1c1c18485ef0bc6175c3868f91130a058c0e242af8ffa1e640af805b0f921c1424087ef2c6e466c1c28153055e14cc474970d13d60ba408385d7076e17bc118870d17fa058c67f42af80b61ff424087ef23361e64b1b81ad02be01dc30e80f51f2a09ce1b6860a84b7187407a8fa082bf1fbc20687fd00b61fec12d8273076258fc28f81ad01ea3e2c7d083a1232e057a139c7fd035a096c3fd807700b61cfc13983df081a52ac07a82af276a58fc176840d00b61ff43e4852106a614ec3a988e3054e14fc2f68342855f1ff428f8fa1130a07141c581590c963e2c48f83b5208a490c0af42738ffa06b403b805b1f2a103407a425b80b61ff43f7879282bf1cac2498ae309fa2bba07ac8670e9903262e582ea80ef1f2402d83c100ee1fbc051815f0f32032407a83c50ffa0f3460080a30f920edc42e8c090462172c35d40778782164c03b40f587821e5407a415f80ee016c3fe879281eb016c07a90510ffa1fec28f81ad022e05ec4f28a3f164a0e745e08e70822f1e643e488c681eb1ff40d6879918be134203bc7fb0ffa03d43f7805b00ee58fc376811702be1ff40d683c10f9212f43a687990f2a335c20889071225057e3fe81ad00b658fc28f88671f41045e3fe81ad01ea016c03b963f0fde1bb428f83c10f9214cc08b8aaf0aea1ebc480411787821eec55740f580ee12e41e093c9009e096a03bc3c100b61f243cc87ef00ee028c06485a501460f0402d87870a660a4ca6481e7079a03d41e28bda81eb1ff41e28be717c230045f784290f52435443390d30afd032636e86d1091a122cb1284a912fa14ec36240778782243c03b85a313e501de3cc83c1121e0dc447483730fde) (q (ReplayFast.packedGroup 6 0x10e19a944d24fd00361a9800d03a2010c93f83af04ae02bc290805b0fea033a02dc52106a61e749b2874500b61efc22080a129fd033e02083df10ba0184050c4030a76111a021c00d06421fd40eb86fd0f3a006418e80430db6020416d905f04ea0784068404385da0d4c6a28343001a0c840e881d70dfa1e7418e862700421b3c36d87bf0142010c343909c80330514207400d808200641a9879d0f7e1d1c35786a30fea003417681ed0dfa35141a1909f2c5602bc29088130eb61b3403e889129fd02be02087cd00c100661a982ed03da05242be8687015e04546a28018815f0d4c17681ed0292021c36786fd0086165a050c46324cd024e020841c81130bdcac240378ace050a015c6070c6e024c06792ef01b200ac0c18037150e03e411c4037808202240498c630c6e181c06792ef01b2180431980930bae08c429b85208057181c06792ef01b2009401580930c6618dc317854f0c42397c79f8f41008a035401b8a871d5602bc01a81390a8e536c542820f04123cd418b8f2e806f18bc31b80931e8218cc79f8607019e4bbc72f85d70c02022411880d9004a18242a7862101f203f40798041006e3cdc54789f904660e0201bc0411dde04d418883c1021a397c06a804501420e1405783bf031a128413388331e5e40b401b8209150a0c34891869281e7010407e879d0dbe38f455440cf8082036404980890c6618dc31786070c02175c31081ff08562e0407c80fd019e0a7c1578aa9186a070c25d84b512b655cc86040cf804a031c8a9807d019e055452180f90856153c0918047026a03cc7048f3f0066046c542820f0bc23cd208dc041148610ac1c285d30b7630d408d93450642091432f8b1281e703e4091813501e6153c0ad81810322387c70c8459054a3844101821104521ef20aacd710302346206cc6010c0e18cc06c80930bae4bbc0ff92ef022a021403e8277018d036604980890c6618dc31786070c0218840aa80410bae08c411a85710ad60a7c06c818302fa287411c83fd18c508e64f38e7081b3153c7a080d908b208e4290811884730104777813514422a1c50e80350a8e148440a83bf04c2099c2ec84a0846b010411a8e5f1e7a3cfc25d8aa8846b060c11a8a872dca39c211ac04102fa056c0ac85d7046208d450e85771632198c108808300fa174c16e8bf5092e54743a88b13058e1ae211ac17d02b605646a291e5253a2f52118c7cf1ab636546b8823102b2056c5ea41558082024c31986370c0e18042eb81ff02aa356c50884a51b2a08c66c884bb1a610556020842b1a8a0a7c1578aa9186a046425d84b50f3a0c54279895a82473bbc0c08e0081270104303860101262aa2065c041077d024e04985c10c021aca049c0410c0218dc319809302e2054c04486090bae032c67792c1079a249441c81a505ea0f5c21683471f22339c0f384bb0cf9024e2b888b1020235143238abf256212ec04940cb8082180404486092d9e11e42dd817102a6175c38e823129a2247c4938235221a202c08e859b0a56010441f8ba9073a157c1f640898112180402080cb0b8216ec5b340cb80821acc5ba40939a8a08e2044c0410c0e18042eb8089078209c4940892510720a74020860701964bbc2eb86010c6e18cc04482712502249441c828b0c5e153c31082992502249441c83c11cbe069c73d8d3102aa060c09a84591ce2024c0698123105a20c445188b90b021744b4885048197022431b86090c0e18042eb82a303fe0f7c15580bb055e032c03e8414855f397c0c08dec8557010455442a38082175c3008607011209c4940892510720f0414ec153034a0a6605d8aa885170f0414582991c3e0a742758d45053d0a7692889c51f0e062476142998142060429e92511e7d0a2e05c92ef034a060470f427180821804304869304e201043048cb884e3010430086090d2609c213bc041139630d2049c76d01ce09843a58092811318dc044827705160f2454b428b8c6e18040b8828b2d120f24333428b8c6e52bc03442778c0e022486b86370c023514188817302e2529488180fb0046096c16f929f2476208a12dc74b0eae22ba044c6370c12181c300825b011109ce5a48e4a84b7010412d8aa304e6351434d88b11311096e0b880a31a8a2a5a044c6010112091e2e086b28113181c31b825b07aa18cc31786090c02175c2a78621011209cc1888277138a3af401a8a211f26151c12342778622199cb2f8f83286a4a9a139c7cf25de032c90c923d08562b2c03e852f0705096e02086330c6e18bc30486010a9e1884349825b15622ad4123425b8082180430486930c6618dc317854f0c42170453d8a77048f0f247b68f011f223e4c15f82c1026a2a1211cc8b1142508d623c82b3106e20ec88689270b361dac2f9423180820f3465c42298082174c47d417f9a1220042068601024e206c29983cd02fe0ca42c5847308c2148c1c690bb0612199c0ba417f80ea1634b6641178082045c68085e519a9045e02085eb0bfa3322044c04107be18ac0b883a30c6e3d6202dc7a32a25010611c830b00b605c4020406582fe3952020c0890ff601040328acb28fe2592044c04101121fec80f80650f3a1f2418e40418082536c0448a432856351425040418ff6045c02d87fd00822fcc2da8bfc808308c402d8040822f0b1c08b85b500b608a411a42459c12) (ReplayFast.packedGroup 6 0xb2e26a92ba824b1b3c36d8124847f0bcc206830a847708ec11f8002856f006c15b807485771f3c81d886f0195085e1d68f928383174c2e081c083d31e6c0f44017802e174c3f141e986ae1a9c11a4017848e07a40bf8621079a174c1d282170a56250c4a38afd0f4e17f489c81c51242247c49388ad100e202c8ed85d507da156c4b38017041e07ac4008af5160e0aec16592fb160a23d421486972306156210bc24703d205fc1e685d3074a07d4177880119ca054c57b9043042e259c3cd832715b50bbe82985a72c1a086631b842a83d3174c0f48b08842f0f341d2878d23b61b844868b0d205a44e20fac229107e032a0f4c5cd0fee14920e8c2370f9e148420c81d100e5045ea3481ba809b14dc026837e81d3136c0708295042e2314a0b40c7ad36031a067c2ed027a49fc09e829c80db018406780a50ba6033c3ce82ef11d2547407481170a5207a43e7861d03ea1e9cb4c820d056601b44214117835a243c1ec81170b65033e2e6836b0f3a0bbc47481ad019e004cadb85e90bca0862067c0cf0fd60a2a1b5c79d05de23a40d6836b0fb618743e782350b96171c036884300710dae2f585b286d34a3c1a9866b06aa24e4206806083b308dc38181d921a252ca050c44d0142113c80e421d8f3608720e5c7af03950aee4ed82ba86cb19e41b6818a847b08f490c838281f300e42e980f886af0c543df43558f361a9c3df41358a3204d42e68cde868f003411a412b805a00940958886847b08f491e43318f9a0964530840911c2241cb20432f85de120a196c8891f15000e3e684b300050c6e30196f8862f1fdc0d6431586a6014a186c59d0b61010602084cc861701042cc430180821a420e9c04103a500f6020803c85ff010435c42fd808257ea17cc0412e550bde0208ac885e701048fc42f1808218aa175c04108750ba6020851485c3010454742dd808227e216dc0412d9d0b5602082f084bb010412e42b380821ada158c04129250abe02085de854701045c1429d80822ae2085c04102150a6602095bc8523010437a428b80820c02144c0412ca90186020806084eb0104b3b4271808259ea136c041297909ae02085b684af01045634245808230d211cc041135108d6020880284630104553422980820ef2112c04116e9088e0208b32843f01045b742198082319a106c04119f908260208bc28407010465c41f980822d9a0fac0411a0107a60208cc883cb01045bc41d7808233520dfc04119a106ce0208c80831b01045c24183808232120a4c041189d05060208d0c827301046034135808233ba091c04119d5046e0208d06822b010460a410d8082312a07ec04116a103e60208bd081ef010462340f38082280a076c041162503a60208b1a81c7010459340dd80821c2a06ac041188103360208cb4815f0104648408d80823162029c0530f5e0374066808d0b3e27aa046c7af019a037404687eb015d0236020808d0f5e1f3406680dd00a603541b4836b140a23a429d85390b3a187431980e301d20efc13380ab00460ccc0df40e980820c6a071c0e3019a02343d780dd00a603541b488e90c3a18dc40087cd05e628142eb87b901d24bbc0ff40e980721f34179859d039628742a58e7509e60d642ed808104fe0ccc111868b09421cdc86f894a81c70104066808d0f5e037402980d506d223a430e86330c6e20043e682f3140a16740e585d7070a1eec3dc848f03fe089497784a1053e125424c84f30bb609fc199868b0e6e437c33b826b16522b1c3d3879101ed03563d780cd015e0372046c041019a037402986030c22023440140cd8f9a037402980d506d2281419a801b06da19e42d495b7091a029c06640d580821f3406e80530f5e243c4f5853302820dcc1b8826d297650d43dd85a308220efc1ab835504fe0a4c0fc81b701aa038c3fb81ad09a6549c2a380a5080a0f242ef40e386e650d43dd801b09a6549c2a380e3100202cc15e80a481c7010440186410512076c54d40d580824ef410685f12c26035428640dd80820eec02940d980820eea06aca6f2c55033e03696e703ca0e0c245848d05fa008a057c1ab064d023642383be80b72a1c1c38a7c80a7006c3e687af00b6104402982f315f5016e3d787cd05e6006c54340538082023410f805b0f5e1eec02988e506ae0a443f888030036190414481db14f902363d782f5064e0354894853b0a720ccc029802304a206fa02dc041011a20043fa87cd0f5e1eec6d780cf01aa27e402d87af0f761fd440080cf01aa36bc1ab87cd04b602bc2548daf1f06028c16a80d108661302057c7af0f7602ba06ac2f5064e300c1be853904a1033e6d7832d015f23a4068408d8082023440087f50f5e1eec3dc8773015e27e406780d506660cb41ef88e90e520ac40f480d081ab1eec3d787f5100202bc3e680d503d2016e51d81cb00b503561ab87cd06f245cc0518b9b13660cc447440cf8f761ebc3fa8801015e1f342089221035a2bea057c32b0869028622d845d08a10236020808d0ec21fd43e687af0f761ee41aa806f01d2038c28980a111d21304299832b065e0cb44fc91d9055a4304051866b146218ea050c08d00de03b440087f50f760342046c7af10021fd43dd846109821eec040808503660342007d2cd03de037401081f525de003c046812d041a014410c843880b73e2c7c181991e6d)))) (q (q (ReplayFast.packedGroup 6 0x323c01f87db074a1f3411a831522720f34491891f10b2201c8ed8cab0f3611a40548237173a0c9c13f8ba70a722d94b6287910fa60f8c35a84810e2a1b1c0f58c570e6e02ec350828d03ce1a2a054c04b007e0e942fe83cd17c605648214059890208a439f86f913ae01640114057813e04aa029c1eb0ef9012e2e9803f86d6015c0a0804b007e1fdc10685e900a5015e025803f0bd605fc106404b8096050401f817f0469012e070803f0096014e68481b28097188401f860f096e012c08694ed035a585c90c8274809712dc310803f0c1e123c8a5403f807e06fc2fe85e501c2050201fc04b027200fc02981bf071602a43e6848700ae050439896030fee05d4aab820d097e042c06c89d713be000c02c825c80af02a40258139071600fc0298057041a180c06680c1041203644d640c18152014c025955702ea000c0298095013602a401f8057041a180c025955702720f1c0df87a7090e0e2c0a996a7038a063415c8735093a41748aa968c8153012c0b880528097014c1ab8123018606341e4835d17b2054c0df804b07b2050427d89251072068c08e8927101605a40b582f50152057406040a986ae048c01f80cd018e180c029804b06da0d745ec820919ae02a2025c05306ae048c061818d07920d745ec82f5007e06fcb019073019a05040f387a7123a038c91d804b018f171c10640c386ae048c05387cf007e148406682bb0ba20432060c0e3037e1e9c0c68257123a0fc40f38c04807f06fc0d980e9028217e43d3803f00a6054c1e68f4b2bca063449289270cae0f5c81d88391016046c1c281a503461bc405c811d03ce0d14156834905720fa201fc1390366014c0df85fb078a05cc0b895570186063406094ab021e046c0a087a90e325794378803f1242079c10488ad018d043e1e281bf0bf6014c0a983dd2ab20c542cf80f104124a8c43a887711ba20e40d1811d0456207c4bd811a80a7014c0a080e980ae03863fb820c81870e2c438405380ae0834029958d06d5014e02981b280af171c0664053837e0f340298057031a030c0f381fb0de2046a061c05302721c740df80c3007e0822061c1bf0e3a17e43d383cd0fca247c886805302722484456904500ae063406080c3085e048c3e680c785da14841a9852b0c620d0a061c1bf0d7e25a410482ed019a14b42ae811d0fa903060df8421085206bc08d405782721c740df85f90f4e0f343f2891f208a1992029c71d037e17e43d383cd0fca249441c892310b208c417a929d031a02ec94980e32a3a114c0d281a70246055c08e805703ce014c1a1405781761c742fc87a7079a1f944918859290e0a341428423084e08bc16082bf0241012e10485fd019a335c087836b0c063b9a024cf831ce206847c54047a6ca0bd452c898700a653da010d3d3016e430200accd700d1003e2fd81d680131e2419689e5056a0e143c4842b04a6025407d802302da121445081bb0012511c32082bd0561002615a83850f1210ac04a80fb04a6008c24288a102da09040b796132406022c05982a50b4a074c17d867f260a4fecad681d503ee4f8a003c8a1037500160078005066e003c00384db000a002495d833d16550026010800f000e136c002800900ae012c1528b2b01be3f4c09f83c3018e1fdc31f854f03f64a741bf83c52006401400a840b20010086007800709b6001405c80211fce0cdc7f983e5200e0a947504021800a001c007802100963e7406f9730804315a4222833d067653244774015a18207c422f400f86e616e400240078092001c00780c106fa3d9a007c04b0092001c7e384e705263d241718179001e3f0c00a83cf02ce25da00ac01507aa1fb44f0400f85c60f7c0248007000a1fdc1e18f66800f001419e82e3052605e400283372736001ca26800f14d200840fd80c280430014a26804714f626c401089e0808f011c024804b01c22f844e189c70e2e14c409740e187a63d6416c8167132d00860b389a4801f03840608215000a0a4c19b8007001e2cac09f94ef004103860028293000e5134061d2cd0416037c4dc93a8801f5134070829513724b349d4820a800f00141c384d509ce0cdc0958129001e03a4462939b05c6061421c80c31256028c00380571fbe3fa471f8fb50492072452e82b505b10616002833701d206121c3c0e90096400c00283371fde0f947f1437f8092012c5f0867d13c10b8e149929d05c50df6678800485c70014171833d0b720dce0248f6685c70a4c024837305c63d9a1b9c0df272e0312171c005066e0b8c1b98b2b0f9e03844d595f486e70a4c02583731f3a037c26190f286e70a4c17a864507050b8e149837309aa0b8c02580491f8e0cf4002437385260df406f837286fb0a4c024837d27660a947b3437d800a0a4c17184f1066a03841af4373a53a13c2149c179101a00120bcc48721fa05e20c2d351165505e60bc8005030a0cdc3e68d450f120a4c34a854d16550a4e3e696ad0ef226cc105418582f2121c0248005052616b434a8f6682f300140248373289a0cf4767837d07ae4b34717818506da05e20c2cecf030a3f021bec00506e60cf43e68005289a0124767878923e638bc0bcc1791e910dce6678005066a228409491f3269e0db41af436f87c60c04101c1490ba2080a1b5c2ff06af16ec2e080cc8443088417d42ef821248d20c1c2f30305) (q (ReplayFast.packedGroup 6 0xdb43e78789000d05fe11b87cf0412078c11e4113846e0ebc85b951d0f9e5294089417b866a35142de4161836209aa083d1c71246234ca7885bb03f10396471829101f61e7440c8a6881b303d430e82d70c3a05ea05ac7eb038101d605a8f82808f011c0d68161008e0394b43817101b20b7403a813f0c6e041ca3582ef120d041e0de8107033a3a940c38e02820f39340c38dee808f058406c804705ba335c0b98a7d0aae31343c480b5a7563bfa023c0d902c205cc16e82bb189a1e24a9587eb057e05840b982bb0f120b7462680d902e254ac2d089070212041c04783df034a078ca369521016a05fc2d78046857f05840b882dd01b20aec62681730f1254ac2d089070212041c5c882bf05820d8450b8068858354ac0e085af0c66095215fc16102e60aec3c482dd189a036440b403f867a00fc1ef42bb81b229f466b816084ab177412a405b82e61de402d42b982e25a749019184855b3bb4b408287033e47cc5da4287850e3bb2077c0ef034239520b0c0d902c1081e2eb877f0f9a081c15080110aee13946ad4161855a058416e906313d210ac6218788855b2a1c0b0c2dd293203640b08f5300ea05144ca416185ba058415682b1827e01d20b0c2dd02c235d473187890562051453342b185ba05849a78e6282c30b740c98075027e051472b8d610f120582156c197033a3bca151c14d00e90a8630d802b0c3d0a662d58a870cfe034214ac7891595080e1f1820285271b5c30c428d8c7e051409e950d14d64d1432f83211505052e58b899b05ce53bc0f0814b019d00feb2b803e806f1ce401b401d8e720072142c73909b9048e39c812285070d5401f41d98e72076213fc475007d09f6255803e84f70da401f425b84b600fa006c00d007d058e0b1803e84eb1ce4a7940418e720102131c441007d090e121803e84bb107c01f40e381c600fa12bc69f007d094e39c950e849358ac01f4241872e00fa11ac465007d08c636a803e8097012c01f422f8e720bda116c3ab007d08ae54a803e844b2e2c01f422394de00fa10fc7390c2900ee01d803e842b1ce4274420da2e600fa059c0b3007d082e244803e84130b4401f41fb8e724f8a02ac73900a907de313803e83e71a1c01f41f1a4f200fa0f5d659007d079e262803e83cb573401f41e390ba00fa0efc843007d075ea37803e83a71ce498b41d18e724d820e7c739253d072639c8256838f476401f41c5a2ea00fa0e0c739046906fe351803e83671fd401f41b1900200fa0d7c755007d06ae3a4803e834f1d1c01f41a58e5200fa0c6c727007d061637e803e82ff1bec01f41798d5e00fa0bbc6ad007d059e39c873682af1ce416f41418e720b92097c2d3007d04ae3b0803e81bb143c01f40578e720372023c763007d00f60f9868a806f00fc01b803d0bee011c11285eb02fe0792023c5f7008e08442f5817f0149011e2fb804700ae4ee2023c78f0bee1b942eb85ff02fe2d54462804680af17ac6848b70808f5c545b94037806e00f600e8b69003a0be201bc5fd043e174c5ae401d87b2007401b804705bd00de1ed8047007900761ec87f7006e0f6400e87f700ae580c13540578fee06b4023801d025600fc5c6851f00ae44bc15e92192bfe142a02bc12b008e07d43fb801d035609aa00ec01d00ae04bc3fb8139855e14940f2412f87b6221416681f50255015e02b812f0e62232c01e412f8fee04ba02bc7f700ae04be00e82a280af0f6c89786170256011c420853303e9011e3fb803f02562e3400e812f0946015c4228885035a0c543f3923b121e335c90c88450e1a12041c280470b4a56b43478139148e13dc5358267149104e615781e480af04bc09c923b0242128c3fb87cf0e6644bc27f80570c2d04e6095923b02421fdc0d694f70e12128c11b803f171a04e452c82a1043a040445890bf03be4ca432f413985ea128c11e94f724761f3c04f908d02de18b404787e7059104be3fb80c981920aca095cb8920761fdc3ca82e1035a0b7c7b58123807e095c1638016808f2cbc11185c51659007600e827b05be011c932412187b201ee17a8298808f0f6400e827b0fee497416f929f007e04845c6826300f64e6c99d9329008e4a5415e81c680f71f3c3f38a651042027c03d4121803a09ec5c482de80f70ffc208401d807e0b0c00e401f8506007a01bc2f500da0a6200ec7f704f600dc00e87eb062e05dc51c8963243100763fb81ad006e1fdc13d87cf2a6e285490c961327360db41ba8f6b17120b8415884ad003900de13d8317006e0f6417a929b047a142a01bc7eb0fce0c5c3e7827b039600dc150807b04fa0bd414c810110421f3c6a280cb14c2092a03dc7cf0a02047cad7807b0d4224aa08dd4a503c5043e0148582821b0bb40e7404b8e12012a07fc3a5153d03be0cf92f681d70ebc0e840e9875e0cba018c7cd0061038e1a982c481c31fdc16d40cd838226da048c7cb0121031e2b2864281871f6c0d840c181de0fea037c06f067d02ee3fa80fe81531e1c22a404b805203aa01fc357009600fc05482ff081a2e9c1d280bb196e0f340bf80a507262f8c195879b1956476c58e890d196240b44a792c118ad02ee3ed804b007e11ac0529621045902a617f804b015200fc23587e28153012c64780a900962c1c025803f22720f3448f8807092248bc5f1878b04fe304c5b240a98096) (ReplayFast.packedGroup 6 0x143c480df0b722dfc025857900fe0912002c009009e18f400280170326065c0098025006623440be87851c9100ce02787f7002e001401993b52b6e0dba012c00905620024a7782e7027e078400b80131a8a013c31f87f70c7a1e7401282ed12ca1484ad7840d0ade14d42769301061612d41f140338186056c09a4017801200cc09f8d45002d00ce0198005001206040be8517027a39440c78ea8806700240098789056a266a00bc04f05ce53bc0f081fe800b002400b8033000a004c02786210c7a18fc0d88f5d1eb611640268f4d01b61cf47af87ab0f723d3c09d820f2306151c3c28eb0806700d40198eb1027a3832002c045000a399a026c0170012013c0d882532a1a051475881ff031209847a9400f83060bcc007404b809e002406f8b7f0099005e00480170562002400b85b900c500963ce8009002626ca00bc02500f6002406f81a9029a013c5bf87f700261e2400b94ef009a04342bc804b054a0b2c03fc8e72ab901ee012806380260024027804b276a091c3fb82ed0f3a0ba418585210a0e0b3c29a87850ac256bc98089648097013c12283e30fee56dc11f8202804b011c012929d00960674004804f036209d401b82c31de1012e004804f036209d401b82c31cc1009602382f5253a048400b800905ce004c02780df10124aec0628027004a025c1c080cb06861c6c3ef80bf0e122dfc0618148802f005c01dc07b008d005e004803b101242ca009c0171afa004c3e687cb0012012c4f8804d85d2030c2e0813480971f3c023877f2a1a06a406f804b1a5a06746ab40178f9e011c3e687cb0efe00240278ae102b6056417883a5002e373c0fa814b0baa0a3407c40178f9a1f3c06185ff13e22f543af81a901be22da009c009002637546be8195032235042dc8d6c802700240098199032e064c6b185b91a71004e0048d77033e06846ab85b91a590026004804f11921b3c009877502aa310c34e942b25de141c8d08bed0c82118c1fc87b704f1004e3e682448013013c3fb8009048a080cadb90bb0602004a004c04f002e1904004857315f24ed42838211055617d400940178012013c33c858b0285002614a808700120a546a28413009e19042bc90bb017a022c26a87f70d8606bc01388250aea035ca9b804d058e0c3c00b88a701d9002614a8d45001201fc04080630cfe20fa040d51d258d01fe0278641240616a43fb8789099e013c283824480130a546a28413009e0024114807f0c82480c05e85a90e12091203fc295008e19fc290406381960b84196404f80c216a40d6804f00c61204039c2bd0565013e0d68487009e42ec33c905f23fd018e243920300c5013e0278d4500e6011c206812d275201f44488aca80e716442468023121e0cf417d806d121e06b41e084b91a8a032c133866680c71204098918b0cf242ec096804f820a169a025c0f10f3a0d2c19e8124809303bc985403b869a066a017c001003f00740e040018f9e06140d881b3005e00ec1b8836d035a01240009103294a007c02581011a8a22c4121861b050d012e9df80730c31007e3e087ad05264efa000c03b009206c40d6836d036608dc3e7820b000200443e080d8800308dc105803b009206c40d6836d03661f3c00080d9114a02a42d080b307ea0aca000c315007606c40d6836d005e061411b801f025606ac0008b2a803f06c401d81ad0f9e3514024836d038a00bc0d9804b0b42088c02785cf003e0aba027cd4500920db40e280a5042e0a2c1ea813880970af414580a502720f543da403b805e06cc0d88185046e06b404e804b020235140b78315041616f403f80630b42013c240803b293a034485f9395038e480404088912d01018e0d887cf00960274080816f00fe08dc0d9811d005e098c118870d00c60dec1e08153034620ec493912b051501fea1687ad0655012e04e81b1035a06cc3e7804b0f5a1044134816f065601fa04ec185046e1f3c04e808f02c501fe11b81850456082c0f292190575012e0d881ad036603440d981b1046e1f3c03f81df0152212c30d804b107902a63e7816902d6120429980b30aee0ee413e407f836206cc0c28237119a09ac18a853303d2131c2704073846e1f3c30d822d041201cc95040638ef602a2017c1b1035a06cc0d882370f9e00bc1d7804900c6098407a81df041609aa031c02f0bae06cc0d880eb00fe08dc3e784df00c503ae0178049075e175c0d981b1030a08dc3e780eb035622bc07a820b130200440af40f58bae03d409382c881d7175c0d981b100c601fe368818d093e43f407a406386e206143e788af0462075c3d585af0822168c0b7404986da0dc41d78185046e1f3c12e878902fe1b44024825728d2486403f82410492082c08d4049825e08d40f58241217d00be2eb87cf005e1e240f88116805f175c0d981b1030a08dc089810101d6351402483750376082c07a88e900c604a43d681c70c9240d4126802f262a0c140528f851d7615247c4424d8bae06c40d98113030a04040dd8237041603d429983088377440c4258243093d044e2eb952b01d7175c0d981b1030a08dc3e782bf01d609340dd8163009e096c08940eb8362023c075800c857f0bf42f582ea85770d9ca93423d97d61e2451941f98782199c8318364830f061c0c4836f1c75017613a805c829304d42e085bf029106f61e08666800f))) (q (ReplayFast.packedGroup 6 0xa84ad7817902ee06fc0d380e3035a019c02683df00d6081c1f7816080d70cf4094836303ed0136015840d06a642cca4b856d025209ac4c880ad1421012e0e0804b0099019e36d807680cb0014007817080af1034186829880a700145c880fb2d3a35140c5403b8a4200ea020d681033e2ed201cc601001d007601b801d036100de015817319ae305c290401d805629f460b8173006e0dd40324015802a011c0d8801d05420dd41b687cf0072141c02089c5011e05bc08480648083011c1bb836d0782014a01cc039002a011c0d8836d299a19ec81d8040802b00e40d8804706da094c00a4039808e06c41ba836d294a1f3c02b80670072011c1b683c117f2020c84886370ccd019e01581db28d6271497f80e7253201962d7825480af011c0d8801d05420ddc1b69103294a1f3c373886f0a0e2fb499889c500ae484412f81d90835015ea3294710c6e095201cc03904ca011c1bb836d078218dc029d2bf0ccd00e602381b1003a0a841bb836d07821f3c466839b0c6e199c07d909102de110c0e74029834a04bc22581c48017003c01f86010c0a175c011800b0b3e00a404787ab071d00a6101868f0f9a0f8c01c83150f5616bc01484110d520bb408c4039807202bc0468a4502c9002e007860504061a3c01f86010bae008c1f1800b0172513c0ff8b810856070c0148039011a11dc0dc816480531c4413885d10a8615143d381150fba23d449180f7234a02dc136865901a9002e01483e3001e181410187110c661a3c01f86010bae008c3e6829f06220a241e082710ba25ad40798115124623d446980f7062a1a943508133047a4264136821329e20194005895a80530f8c0078633007e18042eb8023289a015c029808509d607fc05882890052105c1e84053801e18043e6805280af1f3403e8053a83e04b408185ae807f18dc007c1b1000a003ca4887f7007e011c02986950f9a0c54290928f14d242cc06383430b4608a44eb82a707bd00fe00794ef007e001401182850fee014c34a8315297610fc20b805706da4a9a02bc005292251ac7e9836f07c6061c24d8eeb022900fe0028169001e53bc02986950c7e00fc18a8db701d201aa029c00f081a0ac4ada400f8f9a003c2068533008e0bd40028169229e0ca4239848b099616bc264403183ea29f2007c00f000a025401881752aae000c023403fa46a21fc4a884b480630014011800f036a4862007c7f7007e003c01286790f9a014c1b6803111c614ec91a851b01c9014e01f800f0cf2511c00782ba807f003c01286790362190401f94bb0cf21f3418a80530722015c35e95210315015e33c8cd70575014e0128679006e062a01fd4bb001e008c3e6836d0522042c06383df062a56bc2908233295611c41a185a303de0a9c4e98448806f011c5c8805b0dd100c633c8175153619fc07d8308801f00c419c8335289a008c0028101285a4a54320808500fa2ab4a5d87f7001e0f5c023816d214607b411d810b0182077401f810f28cd003e002942d0fee4a54a5d80230c8213dc018807d02020ce419a87cd00a622440ed8cdd120e2d5c0888777016603a41c8870d02ce087c05b835f001e00dc161835b01fd014e3fb83df078251343334031a89a008c3e687f7000a0404a1692950c8201f455694bb006206d4128839118060a1c26f8cdd04ce06aca1d81668063001448382ac804f010c04483248047180c00280270f3a008ca238595090e453c30187cd252a1484176835326ca259494780310a720d0c044836d045218e456f8685029e0a940fe4027804e008c2ca848700ce453c023929502d6511c30187cd29762b7c18a8789037a221a013c60300a6008c06e851103a5008e03386030c8256dc67283150f0e56b40398023260a089c314402380e6019c6728603062a56b43c387f70c82141cadb81db090e461428894bb03620c6c8a787cd004e0e4401182b9013601bc05b872d00ae13d402a8343289a29f44eb896480df518c0fd89c920ba08741ef806e804f180cadb8175004e020c039806719ca180c18a95ad0f0e121c32091850a0e1444a5d81b1229e07340ae8057016e07541f594630a020bec4e4871b0681015e02b8b9903f501ce0338ce50c060c54ad687870ef2190428384672b6e076c2439185297606c418d914f008e335c0e6839100e6054403c807b036e07e419f407ba876518c33981fa80e7144431489910441019e0338073008d019e301807b0b1652ec033407b8c0600140b484870c7e0c54a5d8ce51a123f240e695ad0646163c9de40738c06001420686950c060014a48879d2b6a1fdc24387cd0a424d94947863f006214e41b6810b2d3a019cad783df04660c8a035c047254e163c148805c80cf11b40a6934f15bd018e1f1841b09025b1a004c17100110166078801d009e00242d1853b120e55641a9879d0f9608a40318a69140e0c743f48401039e016403940638f960c844eb87e90559013e3e587eb0fce0c34503879513ae08a2026c6170f96019c08f404b803a1f2c02381710f3a0d4c07882ed000a11ec30987eb2b5a525c1a087950e8a086c6a2822905aa29a405d814f03f90126206806b2b5d00ce23784870c221eac01887b7062a1fdc39887cb0a3a02444e9857b03a2085431a8682804b01249df401785c227a2009c06b0381001600b80130012013c31e87f70c7e) (q (ReplayFast.packedGroup 6 0x3400082e1000e06b40018a7d299a50acb86952b285a0342004c005001606cc0068007035a000453e8069299a548400482a1044a09040f340098002003400381ad001600149478047036600243e78a7d2a425334170859f0fe225240f3861d0a9e1eb4182800f014a3b7c2a38f9e801f00040068007035a002c0028a7d299a123ca90942b00d2034c94782e115120c142c28f88801b002c0028007035a2a1a005c005000e000411487cf01960d4c036810b26ca25b43e0801f05050016004800700020014065822906420c64280834106da01b2002c007035a00140438173188500160048d450009002617a82ed008d00160048005000e0182002c005000e06b400087cd102601f400592a5253a44a402b80c5002d002e0038001008e115c008827a8013001c0d6800102e603ec0048119063e1e542908457081a009c2cf82a900a5002607d817302e2529481d8119063e15041d395af0686198410e40078016001ca488007007e002c00080071b6e53bc00481f5021218fc13b816e8013002ca528001000e36dc173801305ea40ec94784250546006c15882e104de0d0c0fe8009002a07ca004c683206a06c432989da800f002c0008009000e0254a159219004605bc08480fb0061002600580130fee05cc00083d72076032c0fa835326ca525c05383991a8a1f042808099000601c4ad786610cea0a82003c00b002600040068007086e0024319800b000e05cc04380370c81001e005801302e60004003800f00560c0ca368c170a4207d4170801d00e9003e005800f0025003600580131a8a0034007c00f00050036000800b1a8a06c40ab80130fee00ac94a807d19ba092c34d8ac103920e54a8540078016004c00086332a42001a005c0050056000400581b1001a4a740ab80191a8a0054a6d40198002055c00a84a12856290a00ac001024500360008229012610ac543942b289a27a2005c637000900261b280248007000c00388b1004a549c1b68366800f0b2453e400380020254a15816f0cce04040204001801a002c00480132076000c003805d0001001ea4c800380160034009823705ea002481d94af000605cc00386330056007460b85210b5e005495f85a114fa008c0738a170b0e10c40d88141007a059a003c00b001a004c11b8009295e003c0038019257e07e445882ba8033002c0068013001252bc003800f251e05ec4e2818a8027011c0168064801b002c006802f008d003600581730a42002c01781ad0006002c004817100b6103400c93048007002c0048b89008e555c0ba817101e200b4001800f011e02540d6818b1a8a016a005c00900164a94023800d0366004600280b50f2900363fb800b801223dc004800b008e0f7c3ca400b800a002494e80470016004400681c10c6e310a006c00d0e6a002494e804700160044a65879d000a070431b928f24f610ac3ad805104b10036004929d008e004400282a1081a003410c861c80230f743ca400da5de4a74023879d00121f3400680e704be0994448893f051e42141a88378801b4a74023840d25de001400483070c3a1e5494e80470012103402187cd05da00141868331007e0a9c543831f0685002e94e8047000a0024005827f07ba0a8418687cd03c5002e00581a5001207c4097929d008e08cc006820d2c9e0ccc0678beb13d20f9c250400d846600240c28005049e5264621400b801207c494e800d00164bba006c12f060e00a2005c233030a001400485b91886093a004c00b035a0044010800502e600bc02380092aae05d4176800d068e1484024853b00265a7402c80330625008601a802f004100d6023800d068e013c0254021875e08dc09086190382082c30e400b801618dc0058011000a01941b68695075e006c953400b80221fdc0d8802105da0ebc1a980650c6618bcad7802d00160a8401c803502aa0a74a269365068655cc15284ef0e1e015201cc3df01464d94a268a96806b21bc122400bab5e0194743830d00161c24b6984b101564c040018a0729960f7a016c173164605c2010c1b100220e1402f804705ea00ec0078023062a18cc317802d06da335c839816902d61fc42d08db9026e04b43cd87ab00fa42fc8fa8039040a298c0698a8b0042028401a8a25273a0f9455940359ed20ea41f0834f10d644fc11c865d133d00b601d800f0c5e18cc2eb8315008e0bd4011823700be06c43108383005a04dc0ff84eb146a098413392ef0a06536c139820f008a00d42818a1d067a01141078a011d6a3acc76282810536080201ac03502fa3d042a38a92805b011c94e82f51046418c23f8119118e2e9404281cf06b200b43cd84a1092a018c16180fc8077011c02f80110076208c8318147254e0db45dc80050c66418c0238823028e163c0d8808300fa050406284a1009a0a7a01dc1b1002200ec0028acb0c66098427594db009b1cec39e8047253a0d7406680e1045e0b0c2dd810716b900ee02382f500be00441b69073009a023c04a803a809b05bc23e8101013e36e201dceed294a06c43fb8011050e2f9415081cb252a0404561805107ca092c01cc1cf052e277a008c011009a011c01d803900560014093815f06da023c04a82b7050d00ee0268047003e013402381b100c214cc02f8067000200ea033c533008e0db482980c8809b0ebc2068171000a00ac008804b0366) (ReplayFast.packedGroup 0 0x1c002800b251e011c00f8009000a002c94780470366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36632 : (runProg 6 (evenMask 217) (s36632,get4 s36632 0) p36632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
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
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36632 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u124 Z3307 124) 128),Z7773,(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z4499,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),Z5571,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,(R Z6749 u16 16),Z2428,Z2428⟩⟩,⟨⟨(R u68 Z170 68),Z3616,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z4652,Z1135,Z1135⟩,⟨(R u117 Z1905 117),Z5748,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2646,Z6947,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z3837,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R Z5150 u106 106),Z1299,Z1299⟩,⟨Z2052,Z5852,Z2052,Z2052⟩,⟨(R u117 Z2785 117),(R Z7193 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4238,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1498,Z5305,Z1498,Z1498⟩,⟨Z2264,(R Z6298 u16 16),Z2264,Z2264⟩,⟨(R u121 Z2941 121),(R Z7442 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z4538,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,(R Z5667 u106 106),Z1765,Z1765⟩,⟨Z2454,(R Z6788 u16 16),Z2454,Z2454⟩⟩,⟨⟨Z228,Z3691,Z228,Z228⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨Z1957,(R Z5768 u106 106),Z1957,Z1957⟩,⟨(R u124 Z2694 124),Z7028,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u15 Z506 15),Z3883,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1331,Z5182,Z1331,Z1331⟩,⟨Z2078,Z6002,Z2078,Z2078⟩,⟨(R u53 Z2822 53),Z7252,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z725 15),Z4290,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5374 u106 106),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨(R u121 Z2979 121),(R Z7476 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3491,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4576 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨(R Z2502 u110 110),Z6856,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z317,Z3741,Z317,Z317⟩,⟨(R u32 Z1190 32),Z5064,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1995,Z5792,Z1995,Z1995⟩,⟨(R u53 Z2736 53),(R Z7075 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4148,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5228,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u46 Z2143 46),Z6092,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R Z2881 u64 64),(R Z7302 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z864,Z4386,Z864,Z864⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6470,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7594,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3563,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,Z4621,Z1116,Z1116⟩,⟨(R u68 Z1851 68),Z5719,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2599,Z6920,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z366 68),Z3794,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1231,Z5114,Z1231,Z1231⟩,⟨Z2018,Z5826,Z2018,Z2018⟩,⟨Z2753,Z7132,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z607 14),Z4184,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1470,(R Z5270 u106 106),Z1470,Z1470⟩,⟨Z2217,Z6196,Z2217,Z2217⟩,⟨(R u128 Z2905 128),(R Z7399 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z913,Z4419,Z913,Z913⟩,⟨(R u32 Z1607 32),(R Z5546 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2406,Z6654,Z2406,Z2406⟩,⟨(R Z3234 u64 64),Z7661,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z7797,(R u1 Z11 1)⟩,⟨(R u4 Z982 4),Z4510,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1729,Z5583,Z1729,Z1729⟩,⟨Z2433,(R Z6764 u16 16),Z2433,Z2433⟩⟩,⟨⟨(R u68 Z174 68),Z3632,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,Z4660,Z1153,Z1153⟩,⟨(R u117 Z1913 117),(R Z5754 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2661 u123 123),Z6973,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z3866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1308,(R Z5156 u106 106),Z1308,Z1308⟩,⟨Z2059,Z5865,Z2059,Z2059⟩,⟨(R u117 Z2789 117),(R Z7197 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4252,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u32 Z1502 32),Z5312,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2273,(R Z6312 u16 16),Z2273,Z2273⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7448 u16 16),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4550,Z1023,Z1023⟩,⟨Z1782,Z5673,Z1782,Z1782⟩,⟨(R u46 Z2465 46),Z6796,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z257,Z3707,Z257,Z257⟩,⟨Z1174,Z4714,Z1174,Z1174⟩,⟨Z1969,(R Z5773 u106 106),Z1969,Z1969⟩,⟨(R u124 Z2706 124),Z7050,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u91 Z529 91),Z3955,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1338,Z5189,Z1338,Z1338⟩,⟨Z2082,Z6022,Z2082,Z2082⟩,⟨(R u117 Z2836 117),Z7275,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4305,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1518,(R Z5380 u106 106),Z1518,Z1518⟩,⟨(R Z2345 u110 110),Z6394,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3013 57),Z7502,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3505,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z4586 u106 106),Z1088,Z1088⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6884,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z330,Z3760,Z330,Z330⟩,⟨(R u32 Z1200 32),Z5072,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2003,Z5800,Z2003,Z2003⟩,⟨(R u117 Z2740 117),(R Z7080 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4154,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨(R u128 Z2893 128),Z7329,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z885,Z4392,Z885,Z885⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5522 u106 106),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u46 Z2362 46),Z6494,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7633,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3581,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,Z4626,Z1120,Z1120⟩,⟨(R u68 Z1859 68),Z5724,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2606,(R Z6932 u16 16),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z373 68),Z3801,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,Z5130,Z1235,Z1235⟩,⟨Z2023,Z5831,Z2023,Z2023⟩,⟨(R u53 Z2757 53),Z7146,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z644,Z4198,Z644,Z644⟩,⟨Z1474,(R Z5276 u106 106),Z1474,Z1474⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u57 Z2920 57),(R Z7423 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4476 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5551,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u15 Z2410 15),Z6682,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u128 Z3246 128),Z7702,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,Z7818,(R u1 Z17 1)⟩,⟨(R u4 Z989 4),Z4518,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1738,Z5657,Z1738,Z1738⟩,⟨Z2441,(R Z6780 u16 16),Z2441,Z2441⟩⟩,⟨⟨(R u65 Z207 65),Z3642,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,Z4672,Z1158,Z1158⟩,⟨Z1928,(R Z5759 u106 106),Z1928,Z1928⟩,⟨Z2667,Z6989,Z2667,Z2667⟩⟩,⟨⟨Z464,Z3875,Z464,Z464⟩,⟨Z1316,Z5165,Z1316,Z1316⟩,⟨Z2065,Z5958,Z2065,Z2065⟩,⟨(R u53 Z2808 53),Z7212,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z717 15),Z4272,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u14 Z1506 14),Z5352,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u124 Z2278 124),(R Z6324 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2953 57),(R Z7455 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z4558 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1790,Z5679,Z1790,Z1790⟩,⟨Z2487,Z6819,Z2487,Z2487⟩⟩,⟨⟨(R Z276 u78 78),Z3722,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,Z4729,Z1178,Z1178⟩,⟨(R Z1974 u110 110),(R Z5779 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2715,Z7065,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z548 4),Z4126,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1370 91),Z5204,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2095 57),(R Z6044 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),(R Z7294 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4311,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1533,Z5396,Z1533,Z1533⟩,⟨(R u46 Z2350 46),Z6430,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3092 124),Z7520,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3531,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,Z4592,Z1101,Z1101⟩,⟨(R u4 Z1828 4),(R Z5708 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2560,Z6898,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z335 4),Z3776,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,Z5081,Z1211,Z1211⟩,⟨Z2008,Z5812,Z2008,Z2008⟩,⟨(R u117 Z2744 117),Z7108,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z595,Z4166,Z595,Z595⟩,⟨(R u91 Z1423 91),Z5256,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2194,Z6146,Z2194,Z2194⟩,⟨Z2897,Z7353,Z2897,Z2897⟩⟩,⟨⟨Z895,Z4396,Z895,Z895⟩,⟨Z1568,Z5530,Z1568,Z1568⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6562,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3158,Z7644,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,Z4641,Z1124,Z1124⟩,⟨(R u68 Z1864 68),Z5728,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,(R Z6936 u16 16),Z2610,Z2610⟩⟩,⟨⟨Z384,Z3826,Z384,Z384⟩,⟨(R u121 Z1270 121),Z5136,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2027,Z5838,Z2027,Z2027⟩,⟨(R u53 Z2761 53),Z7176,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4214 u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1479,Z5285,Z1479,Z1479⟩,⟨Z2233,(R Z6236 u16 16),Z2233,Z2233⟩,⟨(R u57 Z2928 57),(R Z7429 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z950,Z4484,Z950,Z950⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5559,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u15 Z2414 15),Z6722,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3292 128),Z7720,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7825,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z4526,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,(R Z5663 u106 106),Z1761,Z1761⟩,⟨(R Z2450 u79 79),(R Z6784 u16 16),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z214 65),Z3651,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,Z4679,Z1163,Z1163⟩,⟨(R u46 Z1938 46),(R Z5763 u106 106),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R Z2690 u60 60),Z7006,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3879,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,Z5174,Z1326,Z1326⟩,⟨Z2070,(R Z5972 u16 16),Z2070,Z2070⟩,⟨(R u53 Z2818 53),Z7235,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z721 15),Z4284,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u14 Z1510 14),Z5359,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2299 46),(R Z6338 u16 16),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7462 u16 16),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3465,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4566 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,Z5687,Z1802,Z1802⟩,⟨(R u128 Z2497 128),Z6839,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z281,Z3732,Z281,Z281⟩,⟨Z1182,Z5057,Z1182,Z1182⟩,⟨Z1982,(R Z5788 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2728 53),(R Z7071 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4142,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1379 91),Z5224,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2126 121),Z6068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2859,(R Z7298 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z843 65),Z4378,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1548 u96 96),Z5401,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2354 46),Z6456,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7567,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3540,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1108,Z4614,Z1108,Z1108⟩,⟨(R u4 Z1836 4),(R Z5715 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2581,Z6908,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z347 4),Z3786,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1221,Z5103,Z1221,Z1221⟩,⟨Z2012,Z5818,Z2012,Z2012⟩,⟨(R u117 Z2749 117),Z7113,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4174,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u124 Z1435 124),Z5266,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2210,(R Z6174 u16 16),Z2210,Z2210⟩,⟨Z2901,Z7367,Z2901,Z2901⟩⟩,⟨⟨Z903,Z4408,Z903,Z903⟩,⟨(R u91 Z1592 91),Z5538,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2402,Z6622,Z2402,Z2402⟩,⟨(R Z3209 u110 110),Z7649,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3596,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,Z4646,Z1128,Z1128⟩,⟨(R u53 Z1885 53),Z5734,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2634,(R Z6940 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5141,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2032,Z5845,Z2032,Z2032⟩,⟨(R u117 Z2781 117),(R Z7189 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z657 14),Z4226,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1490,Z5296,Z1490,Z1490⟩,⟨(R Z2240 u123 123),Z6262,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2933 121),(R Z7435 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4491,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,(R Z6733 u16 16),Z2418,Z2418⟩,⟨(R u128 Z3298 128),Z7743,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R Z3314 u96 96) 128),Z7779,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z4505,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1703 65),Z5577,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2429,Z6754,Z2429,Z2429⟩⟩,⟨⟨(R u68 Z171 68),Z3617,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z4654,Z1137,Z1137⟩,⟨(R u117 Z1907 117),Z5749,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z6953,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3841,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R Z5151 u106 106),Z1300,Z1300⟩,⟨Z2053,Z5856,Z2053,Z2053⟩,⟨(R u117 Z2786 117),(R Z7194 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4240,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1499,Z5306,Z1499,Z1499⟩,⟨(R Z2266 u60 60),(R Z6302 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2942 121),(R Z7444 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z4540,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1770,(R Z5668 u106 106),Z1770,Z1770⟩,⟨(R u46 Z2455 46),(R Z6790 u16 16),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u14 Z243 14),Z3692,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1169,Z4702,Z1169,Z1169⟩,⟨Z1962,(R Z5769 u106 106),Z1962,Z1962⟩,⟨(R u124 Z2697 124),(R Z7038 u16 16),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z517 u27 27),Z3884,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1334,Z5183,Z1334,Z1334⟩,⟨Z2079,Z6006,Z2079,Z2079⟩,⟨(R u117 Z2833 117),Z7254,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4294,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u32 Z1515 32),(R Z5375 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2339,Z6362,Z2339,Z2339⟩,⟨(R u121 Z2981 121),(R Z7480 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨(R u117 Z1069 117),(R Z4582 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1815,Z5697,Z1815,Z1815⟩,⟨Z2507,Z6860,Z2507,Z2507⟩⟩,⟨⟨Z323,Z3756,Z323,Z323⟩,⟨(R u32 Z1191 32),Z5065,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1998,Z5794,Z1998,Z1998⟩,⟨(R u117 Z2737 117),(R Z7076 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4149 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5231,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u46 Z2147 46),(R Z6110 u16 16),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z2883 u64 64),(R Z7304 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z873,Z4387,Z873,Z873⟩,⟨(R u32 Z1555 32),Z5413,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2359 46),Z6471,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7602,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3564,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1117,Z4622,Z1117,Z1117⟩,⟨(R u68 Z1853 68),Z5720,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,Z6922,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z367 68),Z3795,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1232 u96 96),Z5127,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2020,Z5827,Z2020,Z2020⟩,⟨(R u53 Z2754 53),Z7134,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z608 14),Z4186,(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1471,(R Z5271 u106 106),Z1471,Z1471⟩,⟨Z2219,Z6200,Z2219,Z2219⟩,⟨Z2908,(R Z7402 u16 16),Z2908,Z2908⟩⟩,⟨⟨Z914,Z4470,Z914,Z914⟩,⟨(R u32 Z1608 32),(R Z5547 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2407,Z6662,Z2407,Z2407⟩,⟨(R Z3235 u64 64),Z7670,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,Z7800,(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4512,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1734,Z5586,Z1734,Z1734⟩,⟨Z2435,Z6769,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z176 1),Z3633,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1154,Z4666,Z1154,Z1154⟩,⟨(R u117 Z1914 117),(R Z5755 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2663 u123 123),Z6976,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z436,Z3868,Z436,Z436⟩,⟨Z1311,Z5157,Z1311,Z1311⟩,⟨Z2061,Z5868,Z2061,Z2061⟩,⟨Z2805,(R Z7199 u16 16),Z2805,Z2805⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4258,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5333,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u124 Z2274 124),(R Z6314 u16 16),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2946,(R Z7450 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z4552,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1787,Z5675,Z1787,Z1787⟩,⟨(R (R Z2479 u16 16) u64 64),Z6800,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨Z264,Z3710,Z264,Z264⟩,⟨Z1175,Z4716,Z1175,Z1175⟩,⟨(R Z1971 u110 110),(R Z5775 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 Z2707 124),(R Z7053 u16 16),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u91 Z535 91),Z3971,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1339,Z5192,Z1339,Z1339⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R u117 Z2843 117),Z7280,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4306,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1519 14),(R Z5381 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2346 u110 110),Z6402,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7504,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3506,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z4587 u106 106),Z1090,Z1090⟩,⟨(R u4 Z1822 4),Z5703,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6886 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z332 u79 79),Z3762,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1202 32),Z5074,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2004,Z5801,Z2004,Z2004⟩,⟨(R u117 Z2741 117),Z7083,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4158,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1405 32),(R Z5248 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u46 Z2154 46),Z6130,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u128 Z2894 128),Z7333,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z887,Z4393,Z887,Z887⟩,⟨(R u32 Z1562 32),Z5523,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6509,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7637,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3585,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1121,Z4628,Z1121,Z1121⟩,⟨(R u68 Z1860 68),Z5725,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,(R Z6933 u16 16),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z377 68),Z3803,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5131,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,Z5833,Z2024,Z2024⟩,⟨(R u53 Z2758 53),Z7155,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z645,Z4206,Z645,Z645⟩,⟨Z1475,Z5278,Z1475,Z1475⟩,⟨Z2226,Z6222,Z2226,Z2226⟩,⟨(R u57 Z2921 57),(R Z7424 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z940,Z4478,Z940,Z940⟩,⟨(R (R u32 Z1628 32) u64 64),Z5552,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u15 Z2411 15),Z6702,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3247 128),Z7706,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7820,(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z4520,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1744,Z5659,Z1744,Z1744⟩,⟨Z2444,(R Z6781 u16 16),Z2444,Z2444⟩⟩,⟨⟨(R u65 Z208 65),Z3644,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,Z4674,Z1160,Z1160⟩,⟨Z1931,(R Z5760 u106 106),Z1931,Z1931⟩,⟨Z2669,Z6992,Z2669,Z2669⟩⟩,⟨⟨(R Z487 u78 78),Z3876,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1319,Z5170,Z1319,Z1319⟩,⟨Z2066,Z5962,Z2066,Z2066⟩,⟨(R u53 Z2809 53),Z7224,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4274 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1507,(R Z5353 u106 106),Z1507,Z1507⟩,⟨(R u124 Z2285 124),(R Z6326 u16 16),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 Z2954 57),(R Z7456 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3451,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4560 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1793,Z5680,Z1793,Z1793⟩,⟨(R u128 Z2488 128),Z6821,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z277,Z3725,Z277,Z277⟩,⟨Z1179,Z4730,Z1179,Z1179⟩,⟨(R Z1975 u110 110),(R Z5782 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2721 53),(R Z7068 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4134,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1372 91),Z5206,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2121 121),Z6050,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),(R Z7295 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4312,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1535,Z5397,Z1535,Z1535⟩,⟨(R u46 Z2351 46),Z6442,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3093 124),Z7522,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3534,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1104,Z4594,Z1104,Z1104⟩,⟨(R u4 Z1831 4),(R Z5709 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2575,Z6901,Z2575,Z2575⟩⟩,⟨⟨(R u4 Z340 4),Z3778,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1212,Z5084,Z1212,Z1212⟩,⟨Z2009,Z5813,Z2009,Z2009⟩,⟨(R u117 Z2745 117),Z7109,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5257,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2196,Z6158,Z2196,Z2196⟩,⟨Z2898,Z7359,Z2898,Z2898⟩⟩,⟨⟨Z897,Z4398,Z897,Z897⟩,⟨(R u15 Z1569 15),Z5531,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6577,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R Z3180 u64 64),Z7645,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z4642,Z1125,Z1125⟩,⟨Z1865,Z5730,Z1865,Z1865⟩,⟨Z2611,(R Z6937 u16 16),Z2611,Z2611⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨(R u121 Z1271 121),Z5137,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2028,Z5841,Z2028,Z2028⟩,⟨(R u53 Z2762 53),Z7178,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4216 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1481,Z5287,Z1481,Z1481⟩,⟨(R Z2236 u123 123),Z6246,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2929 57),(R Z7431 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z952 91),Z4486,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5562,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2415,Z6724,Z2415,Z2415⟩,⟨(R u128 Z3293 128),Z7724,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7834,(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z4528,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1762 u106 106),(R Z5664 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2451 u79 79),(R Z6785 u16 16),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u65 Z218 65),Z3683,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,Z4686,Z1164,Z1164⟩,⟨(R u46 Z1939 46),(R Z5764 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2691 u60 60),Z7009,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3880,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,Z5176,Z1328,Z1328⟩,⟨Z2071,Z5982,Z2071,Z2071⟩,⟨(R u53 Z2819 53),Z7245,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z722 15),Z4286,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1511 32),Z5366,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2321,(R Z6340 u16 16),Z2321,Z2321⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7463 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4570 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1805,Z5689,Z1805,Z1805⟩,⟨Z2498,Z6845,Z2498,Z2498⟩⟩,⟨⟨(R u15 Z301 15),Z3733,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1184 32),Z5059,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1984,Z5789,Z1984,Z1984⟩,⟨(R u53 Z2729 53),(R Z7072 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4143,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),(R Z5225 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2128 121),Z6077,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2875,(R Z7299 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z845 65),Z4380,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5402,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6462,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7568,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3542,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1110,Z4616,Z1110,Z1110⟩,⟨(R u4 Z1837 4),(R Z5716 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,Z6910,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z353 4),Z3787,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1224,(R Z5105 u106 106),Z1224,Z1224⟩,⟨Z2013,Z5819,Z2013,Z2013⟩,⟨(R u117 Z2750 117),Z7115,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4175,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u124 Z1436 124),Z5267,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2212,(R Z6176 u16 16),Z2212,Z2212⟩,⟨(R u128 Z2902 128),Z7385,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z905,Z4414,Z905,Z905⟩,⟨Z1594,Z5541,Z1594,Z1594⟩,⟨Z2403,Z6630,Z2403,Z2403⟩,⟨Z3211,Z7650,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3613,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,Z4647,Z1129,Z1129⟩,⟨(R u53 Z1891 53),Z5736,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2635,(R Z6941 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3831,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5144,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,Z5846,Z2033,Z2033⟩,⟨(R u117 Z2782 117),(R Z7190 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z658 14),Z4228,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1495,Z5297,Z1495,Z1495⟩,⟨(R Z2241 u123 123),Z6270,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2934 121),(R Z7438 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z961 91),Z4494,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2419 15),Z6738,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7749,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z7784,(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4506,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨Z2430,Z6755,Z2430,Z2430⟩⟩,⟨⟨(R u68 Z172 68),Z3619,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1150,Z4656,Z1150,Z1150⟩,⟨(R u117 Z1909 117),Z5752,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,Z6965,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5152 u106 106),Z1302,Z1302⟩,⟨Z2056,Z5862,Z2056,Z2056⟩,⟨(R u117 Z2787 117),(R Z7195 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z669 14),Z4246,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R Z2267 u60 60),(R Z6306 u16 16),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2943 121),(R Z7445 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z4546,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1773,(R Z5670 u106 106),Z1773,Z1773⟩,⟨(R u46 Z2456 46),(R Z6791 u16 16),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u14 Z248 14),Z3694,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1172,Z4704,Z1172,Z1172⟩,⟨Z1963,(R Z5770 u106 106),Z1963,Z1963⟩,⟨(R u124 Z2700 124),Z7043,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u91 Z522 91),Z3885,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1336,Z5186,Z1336,Z1336⟩,⟨Z2080,Z6010,Z2080,Z2080⟩,⟨(R u117 Z2834 117),Z7262,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4298,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5376 u106 106),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R Z2342 u110 110),Z6377,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3010 57),Z7495,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R Z4584 u106 106),Z1070,Z1070⟩,⟨Z1816,Z5698,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6863,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z3758,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1196 32),Z5066,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2000,Z5795,Z2000,Z2000⟩,⟨(R u117 Z2738 117),(R Z7077 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4150 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5233,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u46 Z2148 46),Z6114,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R Z2885 u64 64),(R Z7305 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z879,Z4390,Z879,Z879⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5417,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u46 Z2360 46),Z6474,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7606,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3566,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,Z4623,Z1118,Z1118⟩,⟨(R u68 Z1854 68),Z5721,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,Z6923,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z371 68),Z3799,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1233 u96 96),(R Z5128 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2021,Z5828,Z2021,Z2021⟩,⟨(R u53 Z2755 53),Z7140,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z609 14),Z4187,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1472,(R Z5273 u106 106),Z1472,Z1472⟩,⟨Z2220,Z6206,Z2220,Z2220⟩,⟨(R u57 Z2914 57),(R Z7408 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z915,Z4472,Z915,Z915⟩,⟨(R u32 Z1611 32),(R Z5549 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2408 15),Z6666,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3237,Z7676,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7805,(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4514 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1735,(R Z5653 u106 106),Z1735,Z1735⟩,⟨Z2438,Z6776,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z202 65),Z3637,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,Z4668,Z1155,Z1155⟩,⟨(R u117 Z1917 117),(R Z5756 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2665 u123 123),Z6985,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z440,Z3873,Z440,Z440⟩,⟨Z1313,Z5161,Z1313,Z1313⟩,⟨Z2062,Z5871,Z2062,Z2062⟩,⟨Z2806,(R Z7200 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),Z4266,(R (R u14 Z673 14) u16 16),(R (R u14 Z673 14) u16 16)⟩,⟨(R u32 Z1504 32),Z5338,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2275,(R Z6318 u16 16),Z2275,Z2275⟩,⟨(R u57 Z2951 57),(R Z7451 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z4554 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,Z5676,Z1788,Z1788⟩,⟨Z2485,Z6812,Z2485,Z2485⟩⟩,⟨⟨Z270,Z3719,Z270,Z270⟩,⟨Z1176,Z4718,Z1176,Z1176⟩,⟨(R Z1972 u110 110),(R Z5777 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u124 Z2709 124),Z7058,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z541 u79 79),Z4122,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1368 91),(R Z5198 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2086 57),Z6040,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2844 117),Z7290,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4308,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1520 14),Z5383,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2347,Z6425,Z2347,Z2347⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7506,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3527,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R Z4588 u106 106),Z1098,Z1098⟩,⟨(R u4 Z1825 4),Z5704,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6891,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z333 u79 79),Z3763,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1205,Z5076,Z1205,Z1205⟩,⟨Z2005,Z5802,Z2005,Z2005⟩,⟨(R u117 Z2742 117),Z7085,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4162,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1406 32),Z5251,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2160,Z6138,Z2160,Z2160⟩,⟨Z2895,Z7340,Z2895,Z2895⟩⟩,⟨⟨Z888,Z4394,Z888,Z888⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5525,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6558,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7641,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3586,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,Z4630,Z1122,Z1122⟩,⟨(R u68 Z1862 68),Z5726,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,(R Z6934 u16 16),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z378 68),Z3806,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5133,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2025,Z5834,Z2025,Z2025⟩,⟨(R u53 Z2759 53),Z7160,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4208,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1476,Z5281,Z1476,Z1476⟩,⟨Z2228,Z6224,Z2228,Z2228⟩,⟨(R u57 Z2922 57),(R Z7425 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4480,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5555,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2412,(R Z6716 u16 16),Z2412,Z2412⟩,⟨(R Z3263 u123 123),Z7712,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z7821,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4522,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1750,Z5661,Z1750,Z1750⟩,⟨Z2448,(R Z6782 u16 16),Z2448,Z2448⟩⟩,⟨⟨(R u65 Z212 65),Z3647,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,Z4676,Z1161,Z1161⟩,⟨(R u46 Z1935 46),(R Z5761 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2670,Z6998,Z2670,Z2670⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3877,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1320,Z5171,Z1320,Z1320⟩,⟨Z2067,Z5966,Z2067,Z2067⟩,⟨(R u53 Z2810 53),Z7228,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z719 15),Z4282,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u14 Z1508 14),Z5354,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u124 Z2287 124),(R Z6328 u16 16),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 Z2955 57),(R Z7458 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3460,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4562 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1796,Z5685,Z1796,Z1796⟩,⟨Z2489,Z6823,Z2489,Z2489⟩⟩,⟨⟨(R Z279 u78 78),Z3727,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,Z4731,Z1180,Z1180⟩,⟨(R Z1976 u110 110),(R Z5784 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2725 53),(R Z7069 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4136,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1373 91),Z5207,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),(R Z7296 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z814 1),Z4374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,Z5398,Z1544,Z1544⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6453,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u124 Z3094 124),Z7536,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3536,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1105,Z4596,Z1105,Z1105⟩,⟨(R u4 Z1833 4),(R Z5710 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,(R Z6902 u16 16),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z341 4),Z3780,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1215,Z5086,Z1215,Z1215⟩,⟨Z2010,Z5816,Z2010,Z2010⟩,⟨(R u117 Z2747 117),Z7110,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4170,(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5260,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨(R u128 Z2899 128),Z7362,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z899,Z4402,Z899,Z899⟩,⟨(R u15 Z1573 15),Z5534,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6592,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u128 Z3197 128),Z7646,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,Z4644,Z1126,Z1126⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨Z2613,(R Z6938 u16 16),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5138 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2029,Z5842,Z2029,Z2029⟩,⟨(R u53 Z2763 53),Z7179,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4222,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1485,Z5290,Z1485,Z1485⟩,⟨(R Z2238 u123 123),Z6256,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2931 121),(R Z7432 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4488,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2416 15),Z6725,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7733,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7835,(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z4530,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1763 u106 106),(R Z5665 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2452 u79 79),(R Z6786 u16 16),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z219 65),Z3684,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,Z4690,Z1165,Z1165⟩,⟨(R u46 Z1942 46),(R Z5766 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2692 u60 60),Z7010,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,⟨Z1329,Z5177,Z1329,Z1329⟩,⟨Z2072,Z5994,Z2072,Z2072⟩,⟨(R u53 Z2820 53),Z7248,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z723 15),Z4288,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5369,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2332,(R Z6342 u16 16),Z2332,Z2332⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7471 u16 16),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4572 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1808,Z5691,Z1808,Z1808⟩,⟨(R u128 Z2499 128),Z6850,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z304,Z3735,Z304,Z304⟩,⟨Z1186,Z5061,Z1186,Z1186⟩,⟨Z1986,Z5790,Z1986,Z1986⟩,⟨(R u53 Z2732 53),(R Z7073 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4144,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),Z5226,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2131 u106 106),Z6078,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2878,(R Z7300 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z849 65),(R Z4382 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5407,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2356 46),Z6466,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3098 124),Z7576,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3546,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,Z4618,Z1113,Z1113⟩,⟨(R u4 Z1838 4),Z5717,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2585,Z6914,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z361 68),Z3789,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),Z5108,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2014,Z5821,Z2014,Z2014⟩,⟨(R u117 Z2751 117),Z7129,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z605 14),Z4176,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1447,(R Z5268 u106 106),Z1447,Z1447⟩,⟨Z2215,Z6186,Z2215,Z2215⟩,⟨(R u128 Z2903 128),Z7389,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z908,Z4416,Z908,Z908⟩,⟨(R u91 Z1597 91),(R Z5543 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z6634,Z2404,Z2404⟩,⟨(R Z3232 u64 64),Z7655,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3614,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1130,Z4648,Z1130,Z1130⟩,⟨(R u117 Z1900 117),Z5737,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2639,(R Z6943 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5148 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z5848,Z2038,Z2038⟩,⟨(R u117 Z2783 117),(R Z7191 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4230,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1496,Z5302,Z1496,Z1496⟩,⟨Z2242,Z6284,Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R Z7439 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z966,Z4496,Z966,Z966⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2420 15),Z6742,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7751,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3331,Z7788,(R u1 Z10 1)⟩,⟨(R u4 Z980 4),Z4508,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5582,Z1712,Z1712⟩,⟨Z2432,Z6761,Z2432,Z2432⟩⟩,⟨⟨(R u68 Z173 68),Z3620,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,Z4658,Z1151,Z1151⟩,⟨(R u117 Z1911 117),(R Z5753 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2660 u123 123),Z6972,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R Z5153 u106 106),Z1305,Z1305⟩,⟨Z2058,Z5864,Z2058,Z2058⟩,⟨(R u117 Z2788 117),(R Z7196 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4250,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u32 Z1501 32),Z5309,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2268 u60 60),(R Z6310 u16 16),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z2944 121),(R Z7447 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z4548,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1776,(R Z5671 u106 106),Z1776,Z1776⟩,⟨Z2459,Z6794,Z2459,Z2459⟩⟩,⟨⟨Z251,Z3696,Z251,Z251⟩,⟨Z1173,Z4713,Z1173,Z1173⟩,⟨Z1966,(R Z5772 u106 106),Z1966,Z1966⟩,⟨(R u124 Z2703 124),Z7044,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,⟨Z1337,Z5188,Z1337,Z1337⟩,⟨Z2081,Z6018,Z2081,Z2081⟩,⟨(R u117 Z2835 117),Z7269,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4300,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u14 Z1517 14),(R Z5378 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2344 u110 110),Z6382,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3011 57),Z7501,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3501,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z4585 u106 106),Z1076,Z1076⟩,⟨Z1817,Z5700,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6871,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z329 u79 79),Z3759,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1197 32),Z5071,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2001,Z5798,Z2001,Z2001⟩,⟨(R u117 Z2739 117),(R Z7079 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4151 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5234,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u46 Z2149 46),Z6122,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u128 Z2890 128),Z7317,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z882,Z4391,Z882,Z882⟩,⟨(R u32 Z1557 32),Z5521,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6486,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7615,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3568,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,Z4624,Z1119,Z1119⟩,⟨(R u68 Z1857 68),Z5723,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,Z6929,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z372 68),Z3800,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),Z5129,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2022,Z5830,Z2022,Z2022⟩,⟨(R u53 Z2756 53),Z7142,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4190,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1473,(R Z5275 u106 106),Z1473,Z1473⟩,⟨Z2222,Z6210,Z2222,Z2222⟩,⟨(R u57 Z2918 57),(R Z7420 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z917,(R Z4474 u106 106),Z917,Z917⟩,⟨(R u32 Z1617 32),(R Z5550 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2409,Z6678,Z2409,Z2409⟩,⟨(R u128 Z3245 128),Z7679,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7806,(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z4516 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1736,Z5655,Z1736,Z1736⟩,⟨Z2439,(R Z6779 u16 16),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z206 65),Z3641,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,Z4670,Z1157,Z1157⟩,⟨Z1924,(R Z5757 u106 106),Z1924,Z1924⟩,⟨Z2666,Z6986,Z2666,Z2666⟩⟩,⟨⟨(R u14 Z459 14),Z3874,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1314,Z5164,Z1314,Z1314⟩,⟨Z2064,Z5954,Z2064,Z2064⟩,⟨(R u53 Z2807 53),Z7209,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z716 15),Z4270,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1505,Z5339,Z1505,Z1505⟩,⟨(R u124 Z2276 124),(R Z6322 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z2952 57),(R Z7454 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R Z4556 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R u128 Z2486 128),Z6815,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3721,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,Z4720,Z1177,Z1177⟩,⟨Z1973,(R Z5778 u106 106),Z1973,Z1973⟩,⟨(R u124 Z2710 124),Z7059,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,⟨(R u91 Z1369 91),Z5201,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2089 57),(R Z6042 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2845 117),(R Z7293 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4310,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1531,Z5390,Z1531,Z1531⟩,⟨(R u46 Z2349 46),Z6426,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7510,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3530,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,Z4590,Z1100,Z1100⟩,⟨(R u4 Z1827 4),Z5707,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6892,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z334,Z3775,Z334,Z334⟩,⟨Z1209,(R Z5078 u106 106),Z1209,Z1209⟩,⟨Z2007,Z5807,Z2007,Z2007⟩,⟨(R u117 Z2743 117),Z7104,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4164,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5254,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2189,Z6145,Z2189,Z2189⟩,⟨(R u128 Z2896 128),Z7350,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z890,Z4395,Z890,Z890⟩,⟨(R u15 Z1567 15),Z5528,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u46 Z2365 46),Z6560,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7643,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,Z4634,Z1123,Z1123⟩,⟨(R u68 Z1863 68),Z5727,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,(R Z6935 u16 16),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z379 68),Z3823,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z5134,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2026,Z5837,Z2026,Z2026⟩,⟨(R u53 Z2760 53),(R Z7173 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4210,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1478,Z5283,Z1478,Z1478⟩,⟨Z2230,(R Z6234 u16 16),Z2230,Z2230⟩,⟨(R u57 Z2927 57),(R Z7428 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z948 91),Z4482,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5558,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2413,Z6721,Z2413,Z2413⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7715,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7824,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z4524,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1760 u106 106),Z5662,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2449 u79 79),(R Z6783 u16 16),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u65 Z213 65),Z3649,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,Z4678,Z1162,Z1162⟩,⟨Z1937,(R Z5762 u106 106),Z1937,Z1937⟩,⟨Z2672,Z7001,Z2672,Z2672⟩⟩,⟨⟨(R Z490 u106 106),Z3878,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,Z5172,Z1325,Z1325⟩,⟨Z2068,(R Z5970 u16 16),Z2068,Z2068⟩,⟨(R u53 Z2817 53),Z7229,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z720 15),Z4283,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1509,Z5356,Z1509,Z1509⟩,⟨(R Z2290 u106 106),(R Z6330 u16 16),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R Z7459 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3462,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4564 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1797,Z5686,Z1797,Z1797⟩,⟨(R u128 Z2490 128),Z6833,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3729,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨Z1977,(R Z5785 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2726 53),(R Z7070 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4141,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),Z5223,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2125 121),Z6062,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2857,(R Z7297 u16 16),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z840 65),Z4376,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5399,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2353 46),Z6454,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7540,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3538,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1107,Z4602,Z1107,Z1107⟩,⟨(R u4 Z1834 4),(R Z5713 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2579,Z6907,Z2579,Z2579⟩⟩,⟨⟨(R u4 Z346 4),Z3783,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,Z5087,Z1218,Z1218⟩,⟨Z2011,Z5817,Z2011,Z2011⟩,⟨(R u117 Z2748 117),Z7112,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4171,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5261,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2207,Z6172,Z2207,Z2207⟩,⟨(R u128 Z2900 128),Z7363,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z901,Z4406,Z901,Z901⟩,⟨(R u91 Z1590 91),Z5535,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,Z6618,Z2401,Z2401⟩,⟨(R u128 Z3199 128),Z7647,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3595,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,Z4645,Z1127,Z1127⟩,⟨(R u53 Z1874 53),Z5732,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2623,(R Z6939 u16 16),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5139,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨(R u117 Z2780 117),Z7185,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4223,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1487,Z5294,Z1487,Z1487⟩,⟨(R Z2239 u123 123),Z6260,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2932 121),(R Z7434 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z956,Z4490,Z956,Z956⟩,⟨(R u1 Z1668 1),Z5565,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u15 Z2417 15),Z6728,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7739,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z4534,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1764 u106 106),(R Z5666 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2453 u79 79),(R Z6787 u16 16),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨Z225,Z3686,Z225,Z225⟩,⟨Z1166,Z4692,Z1166,Z1166⟩,⟨Z1954,(R Z5767 u106 106),Z1954,Z1954⟩,⟨Z2693,Z7013,Z2693,Z2693⟩⟩,⟨⟨(R u15 Z500 15),Z3882,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1330,Z5181,Z1330,Z1330⟩,⟨Z2077,Z5998,Z2077,Z2077⟩,⟨(R u53 Z2821 53),Z7250,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z724 15),Z4289,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1513 32),Z5372,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2334,Z6350,Z2334,Z2334⟩,⟨(R u121 Z2977 121),(R Z7474 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3489,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4574 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1813,Z5692,Z1813,Z1813⟩,⟨(R u128 Z2500 128),Z6853,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z310,Z3739,Z310,Z310⟩,⟨(R u32 Z1187 32),(R Z5063 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1992,Z5791,Z1992,Z1992⟩,⟨(R u53 Z2735 53),(R Z7074 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4146,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5227,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u46 Z2141 46),Z6082,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z2880 u64 64),(R Z7301 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z859,(R Z4384 u106 106),Z859,Z859⟩,⟨(R (R Z1552 u78 78) u96 96),Z5408,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6469,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7586,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u68 Z1848 68),Z5718,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2598,(R Z6917 u16 16),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z365 68),Z3791,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),Z5113,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2016,Z5822,Z2016,Z2016⟩,⟨(R u117 Z2752 117),Z7131,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z606 14),Z4182,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1469,(R Z5269 u106 106),Z1469,Z1469⟩,⟨Z2216,Z6194,Z2216,Z2216⟩,⟨Z2904,Z7395,Z2904,Z2904⟩⟩,⟨⟨Z911,Z4418,Z911,Z911⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5544 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u15 Z2405 15),Z6642,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3233 u64 64),Z7657,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3615,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1132,Z4650,Z1132,Z1132⟩,⟨(R u117 Z1903 117),Z5743,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2645,(R Z6944 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z3835,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5149 u106 106),Z1288,Z1288⟩,⟨Z2044,Z5849,Z2044,Z2044⟩,⟨(R u117 Z2784 117),(R Z7192 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z660 14),Z4234,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1497,Z5303,Z1497,Z1497⟩,⟨Z2243,(R Z6294 u16 16),Z2243,Z2243⟩,⟨(R u121 Z2940 121),(R Z7441 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z970,Z4498,Z970,Z970⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2421 15),Z6745,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u128 Z3304 128),Z7760,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36632 ok36632)
