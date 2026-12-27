import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30971 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 12148056227) (lf 138547391594616) (lf 12148056227) (lf 12148056227)) (node (lf 5973352521) (lf 981897976518230094) (lf 5973352521) (lf 5973352521)) (node (lf 141302345375905) (lf 1153029267484344352) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1812062219) (lf 3514795) (lf 1812062219) (lf 1812062219)) (node (lf 792728653582860428) (lf 1080958476622889004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300559) (lf 1130517865209397262) (lf 114912858300559) (lf 114912858300559)) (node (lf 1126030764565676202) (lf 1153049059767681072) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14161191059) (lf 94566926450732) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 8264979114614571089974) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762089264516544363790356) (lf 1153029266142167052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 679987)) (node (node (lf 10403094669) (lf 1035940073541779532) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 9371873833230728282170) (lf 1564735) (lf 1564735)) (node (lf 139103053766861) (lf 1153040261795479572) (lf 139103053766861) (lf 139103053766861)) (lf 9445881521099734106334))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 7600878308063751618604) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107553867) (lf 1080983764853276756) (lf 6107553867) (lf 6107553867)) (node (lf 134155989450916) (lf 1153025969217847332) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040386703) (lf 8043618184630142189620) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192783) (lf 990893079735795768) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 1153040264211398712) (lf 15906480301) (lf 15906480301))) (node (node (lf 1252030384766599174) (lf 1008905281503756340) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015777091751) (lf 8043708257722201391158) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716375) (lf 1153009475066789902) (lf 16577716375) (lf 16577716375)) (lf 8121131061)) (node (node (lf 10805764239) (lf 113258758340686) (lf 10805764239) (lf 10805764239)) (node (lf 516129) (lf 1008908579166224442) (lf 516129) (lf 516129)) (node (lf 123710025195727) (lf 1153022669743390742) (lf 123710025195727) (lf 123710025195727)) (lf 3416479))) (node (node (node (lf 319495) (lf 3359055) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 837764096744439852) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 139646433427540) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1153018272770555942) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3441021) (lf 13892706443) (lf 13892706443)) (node (lf 16174686353) (lf 8265069185507607035956) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573265) (lf 140754334498910) (lf 123709085573265) (lf 123709085573265)) (node (lf 2089199) (lf 1153042464039993412) (lf 2089199) (lf 2089199))) (node (node (lf 10805780631) (lf 1008906381149601846) (lf 10805780631) (lf 10805780631)) (node (lf 8120639543) (lf 9298140897932261146678) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 8191345238716696985614) (lf 15101272265) (lf 15101272265)) (lf 17114783927)) (node (node (lf 855771900466610318) (lf 139646903238740) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 945866985711370435) (lf 9371873843126332932172) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 17114587343) (lf 1153018271965249562) (lf 17114587343) (lf 17114587343)) (lf 3162383))) (node (node (node (lf 1384583) (lf 3293529) (lf 1384583) (lf 1384583)) (node (lf 1400971) (lf 1008900880974118956) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132676) (lf 9298240000213807661152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909387) (lf 7969849220534656024624) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 819749699107340332) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 8855446060660679245876) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 6789140486433576091660) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 1153042465382170712) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 1008908580172857402) (lf 1269907) (lf 1269907)) (node (lf 94905178124557991190806554) (lf 7600977394952135344186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 8117306064141126238228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056411)) (node (node (lf 2617548835) (lf 123154362990688) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 9371954907919625748556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 12986944727638820388896) (lf 7231916398394055458848) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326231)))) (node (node (node (node (lf 548875) (lf 3375413) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1144052852743716988) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 9298167932724164952142) (lf 14027399367) (lf 14027399367)) (node (lf 9445746397715736690848) (lf 1153035864554209312) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10403029131) (lf 3228009) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 9372080991117006307372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 140754333909014) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 8117423177522647384120) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 1135001673158066220) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9297996782744185028662) (lf 1499191) (lf 1499191)) (node (lf 14967054547) (lf 8191327223218675843084) (lf 14967054547) (lf 14967054547)) (lf 2007251)) (node (node (lf 14832378005) (lf 1135019265209892940) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705591) (lf 1080966172667183162) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 1153006177068728342) (lf 15101305037) (lf 15101305037)) (lf 9408965512754617893054))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 8486322023603420708908) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 1035951066443415636) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798918) (lf 8191237164420267802660) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13758472331) (lf 3252619) (lf 13758472331) (lf 13758472331)) (node (lf 1071953479747289230) (lf 837768494790950964) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553310987325458780586000) (lf 1130517868430622782) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 8117459209618201296958) (lf 7584211023) (lf 7584211023))) (node (node (lf 1499287) (lf 1080962875676033076) (lf 1499287) (lf 1499287)) (node (lf 135802102669479) (lf 9298086854736732602422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621060246) (lf 8191147080333092323342) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2072821)) (node (node (lf 14966595727) (lf 119855693643860) (lf 14966595727) (lf 14966595727)) (node (lf 466993) (lf 1035930176930496570) (lf 466993) (lf 466993)) (node (lf 17114603743) (lf 8191246163922941165590) (lf 17114603743) (lf 17114603743)) (lf 3178761))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 8043699245025388494892) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 9371954915616207143002) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960348811304) (lf 1153030367398641702) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 981883680853753908) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1152999579327774732) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 1153035867104346182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877013) (lf 1135007170581987382) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974297) (lf 9298167919530025418806) (lf 101717107974297) (lf 101717107974297)) (node (lf 52233044189211) (lf 5903633724897170210836) (lf 52233044189211) (lf 52233044189211)) (lf 66527500640313)) (node (node (lf 999903581619536014) (lf 1035947770123173978) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 97926090784102505085681668) (lf 1080976068271833164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690051105) (lf 1153029267081691162) (lf 53332690051105) (lf 53332690051105)) (lf 3326223))) (node (node (node (lf 1384581) (lf 3440987) (lf 1384581) (lf 1384581)) (node (lf 26941055131661) (lf 1144008871808499756) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1080990362460094566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 614443) (lf 1153025970023153712) (lf 614443) (lf 614443))) (node (node (lf 14027071633) (lf 837764092583575559) (lf 14027071633) (lf 14027071633)) (node (lf 3825639445) (lf 9298194940028278063156) (lf 3825639445) (lf 3825639445)) (node (lf 1794259) (lf 8117306059743079727116) (lf 1794259) (lf 1794259)) (node (lf 141303419117745) (lf 1153049062720471132) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 8486421110491804434490) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057755) (lf 1153018271562596372) (lf 68725987057755) (lf 68725987057755)) (lf 9445872513900345131228)) (node (node (lf 11476967587) (lf 1144037459580928096) (lf 11476967587) (lf 11476967587)) (node (lf 13893165251) (lf 9298239989218691383372) (lf 13893165251) (lf 13893165251)) (node (lf 123710025179345) (lf 1153018272367902752) (lf 123710025179345) (lf 123710025179345)) (lf 3277083)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 810742496564248620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 9371981930616901648462) (lf 14564270277) (lf 14564270277)) (node (lf 811043) (lf 1153043561135718432) (lf 811043) (lf 811043))) (node (node (lf 11476787339) (lf 3391851) (lf 11476787339) (lf 11476787339)) (node (lf 11879669903) (lf 8043600170231632674868) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125297806) (lf 1130507970812559392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 8117450199120411656248) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182981059645284720644) (lf 837768490630152199) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638307680295) (lf 8043699250522946633782) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716441) (lf 1153043559793541132) (lf 16577716441) (lf 16577716441)) (lf 2023603)) (node (node (lf 990879889287708812) (lf 113258623828046) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325179) (lf 8265123232001670463546) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1153009475603660822) (lf 1826911) (lf 1826911)) (lf 141304224686305))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 9371765739143089799212) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1144037459110920276) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288199) (lf 8191291207615796346916) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 918833285667848244) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1130524466708447312) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 8191345265104976052286) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893719) (lf 1135006071204577332) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 1035927976699134006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1153025967741452302) (lf 1777753) (lf 1777753)) (lf 8523817079)) (node (node (lf 14966546583) (lf 131950321729620) (lf 14966546583) (lf 14966546583)) (node (lf 1441185969377509408) (lf 9298239979323086733370) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 14967070927) (lf 1153040261929697302) (lf 14967070927) (lf 14967070927)) (lf 3293449))) (node (node (node (lf 204817) (lf 3375445) (lf 204817) (lf 204817)) (node (lf 3020251147) (lf 9298077842039919706156) (lf 3020251147) (lf 3020251147)) (node (lf 121509793849485) (lf 9298239996915272777818) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404841) (lf 1153040263003439142) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 1135006070466052148) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353681) (lf 1153002877862707212) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363561) (lf 1153043563685855302) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822190145161576596) (lf 918836587625283642) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 833265998702641304) (lf 9298194941127789690934) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584816600607743361050) (lf 6493974571253223391252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 13872496543862660726840)) (node (node (lf 6509830161) (lf 1135026961791287386) (lf 6509830161) (lf 6509830161)) (node (lf 13758931139) (lf 8265123241897275113548) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800657) (lf 1153042461221421082) (lf 53332555800657) (lf 53332555800657)) (lf 3277077))) (node (node (node (lf 1646737) (lf 3342685) (lf 1646737) (lf 1646737)) (node (lf 3288702989) (lf 981879284820557868) (lf 3288702989) (lf 3288702989)) (node (lf 44535523106831) (lf 9372081023002843512934) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 8191291214212866113584) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 94566926155820) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 9372026952319524274228) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 7674638245168773726220) (lf 14698569875) (lf 14698569875)) (lf 9445818464107209818288)) (node (node (lf 14698373275) (lf 1135009369739460666) (lf 14698373275) (lf 14698373275)) (node (lf 1024059) (lf 9371864826031473524794) (lf 1024059) (lf 1024059)) (node (lf 53332555767885) (lf 8117396136133673811988) (lf 53332555767885) (lf 53332555767885)) (lf 1139548161054703836)) (node (node (lf 801734203301724323) (lf 1135033558995271782) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1646665) (lf 981897974504915022) (lf 1646665) (lf 1646665)) (node (lf 141302345474265) (lf 7231979448788838760480) (lf 141302345474265) (lf 141302345474265)) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 9297969755648862617644) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 1144027563506466894) (lf 15638143177) (lf 15638143177)) (node (lf 16443285669) (lf 7231952429390097743908) (lf 16443285669) (lf 16443285669))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468623) (lf 9371765743541136310324) (lf 16040468623) (lf 16040468623)) (node (lf 44535523156041) (lf 140749300326448) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941709) (lf 8117504242315940200504) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 98961684070407) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 918834387595395126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577667223) (lf 1153006176531857422) (lf 16577667223) (lf 16577667223)) (lf 1126035163149123762)) (node (node (lf 10805797015) (lf 1008919575289135182) (lf 10805797015) (lf 10805797015)) (node (lf 17114325175) (lf 9298140900131284402234) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451407) (lf 7674638250666331865110) (lf 69825364451407) (lf 69825364451407)) (lf 141304291786976))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 8043618180232095678508) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 1144040757645852756) (lf 51132727140421) (lf 51132727140421)) (node (lf 1108016365787996326) (lf 1153040262869221412) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1216014781350232070) (lf 3219847) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11879686313) (lf 9298077846437966217268) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 140754334384208) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 1153035866970128452) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 918834388602028086) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 8117504219226196017166) (lf 66526963769417) (lf 66526963769417)) (lf 8523800631)) (node (node (lf 12819030159) (lf 9060679764) (lf 12819030159) (lf 12819030159)) (node (lf 13624713411) (lf 9372080998813587701818) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 6493974574551758274586) (lf 17114587355) (lf 17114587355)) (lf 3244301))) (node (node (node (lf 598057) (lf 3178841) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 927836089292013612) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 9372081016405773746266) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 8117396151526836600880) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 8926461959) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 981883682867068980) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 6493974566855176880140) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 8191345275000580702288) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1270046982567772170) (lf 102260219002887) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228341803) (lf 9372026953419035902006) (lf 4228341803) (lf 4228341803)) (node (lf 9224371956933029675210) (lf 1153009475469443092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007707)) (node (node (lf 1843361) (lf 1035951068658057312) (lf 1843361) (lf 1843361)) (node (lf 56630151012419) (lf 9371927886321861476428) (lf 56630151012419) (lf 56630151012419)) (node (lf 12986944728738600517712) (lf 7010501426313609642016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211543))) (node (node (node (lf 7379454317793767374980) (lf 3375457) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 1008900882584829996) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1144052852273938552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 1153040263674527792) (lf 1958059) (lf 1958059))) (node (node (lf 3422773267) (lf 1008900883457245228) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 7527109351664846848054) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076821) (lf 1153022669072302092) (lf 51133264076821) (lf 51133264076821)) (lf 958547)) (node (node (lf 14698373275) (lf 927853682484691020) (lf 14698373275) (lf 14698373275)) (node (lf 434221) (lf 8486430117691059191866) (lf 434221) (lf 434221)) (node (lf 12839492374438441861204) (lf 8191237155624174780436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 14093884496544902398014)) (node (node (lf 10773132748219717271556) (lf 1135039056419192944) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028807) (lf 1135020364117213262) (lf 7047028807) (lf 7047028807)) (node (lf 141302345474209) (lf 8117423164328507850784) (lf 141302345474209) (lf 141302345474209)) (lf 3227941))))) (node (node (node (node (node (lf 548871) (lf 3227943) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 138547525812344) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094345) (lf 9298140911126400680014) (lf 7047094345) (lf 7047094345)) (node (lf 8302034753247350751392) (lf 8191246169420499304480) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2885804043) (lf 3359079) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907620) (lf 9372026947921477763116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609573945543) (lf 140754333843470) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389533805) (lf 7305766438277950718008) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 94567060668460) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 8486340043499488362550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1153030365653811212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 111830139851395718072385586)) (node (node (lf 14832328853) (lf 1080976069815566412) (lf 14832328853) (lf 14832328853)) (node (lf 4228341815) (lf 981886979388637242) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 8191345242015231868948) (lf 14832853197) (lf 14832853197)) (lf 9445881521099734106302))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 819749695819005996) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 119854821228628) (lf 13893214411) (lf 13893214411)) (node (lf 134156257886372) (lf 7674728330355460833316) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 9887797121270128132100) (lf 3391859) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583311) (lf 8264979113515059462196) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192781) (lf 140749837197368) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1153042463234687032) (lf 1957999) (lf 1957999))) (node (node (lf 1253527) (lf 1008905279020367879) (lf 1253527) (lf 1253527)) (node (lf 105015777091735) (lf 8265069186607118663734) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577519767) (lf 1153011674090078222) (lf 16577519767) (lf 16577519767)) (lf 8389566549)) (node (node (lf 12819112087) (lf 1135020364721520718) (lf 12819112087) (lf 12819112087)) (node (lf 4228325425) (lf 9298167921729048674362) (lf 4228325425) (lf 4228325425)) (node (lf 140202833862875) (lf 8117423158830949711894) (lf 140202833862875) (lf 140202833862875)) (lf 3514795))) (node (node (node (lf 581639) (lf 3457359) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 9297996777246626889772) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 1144052852273938516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 1153022670817132582) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695887) (lf 3473789) (lf 1695887) (lf 1695887)) (node (lf 132503030833321) (lf 927840487338524724) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 140754334580840) (lf 132505178595473) (lf 132505178595473)) (node (lf 1958095) (lf 1153043563551637572) (lf 1958095) (lf 1958095))) (node (node (lf 12416393367) (lf 1035927978913873974) (lf 12416393367) (lf 12416393367)) (node (lf 8120639541) (lf 9371927874227233570870) (lf 8120639541) (lf 8120639541)) (node (lf 15101272217) (lf 1153042460416114702) (lf 15101272217) (lf 15101272217)) (lf 2023655)) (node (node (lf 999887088542466190) (lf 139647037456468) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1613893) (lf 981896874993287244) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 8191183115727181119514) (lf 1843297) (lf 1843297)) (lf 3211535))) (node (node (node (lf 1646727) (lf 3342681) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 1035922479140995116) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 1135030259722158176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909355) (lf 8117423173124600873008) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 819749693805658119) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1008905280631341108) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 7010501415318493364236) (lf 5704933395) (lf 5704933395)) (node (lf 141303419314385) (lf 1153043564893814872) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269899) (lf 1035930175722176517) (lf 1269899) (lf 1269899)) (node (lf 1126004372998078634) (lf 918836584202731578) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 8191093040436098662420) (lf 1810525) (lf 1810525)) (lf 2056379)) (node (node (lf 2886000675) (lf 1135030260326170720) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1035940072535146572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025212121) (lf 7674638256163890004000) (lf 123710025212121) (lf 123710025212121)) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 1144052852877934716) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270279) (lf 9371954909019137376334) (lf 14564270279) (lf 14564270279)) (node (lf 9445746396616225063072) (lf 1153040262600785952) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 11476770955) (lf 3260777) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693858444) (lf 6863008549512073887796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 1130517866014703642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 8191210153817619808312) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836929063844724740) (lf 1144008872412823596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 9371783759039157452854) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564352199) (lf 1153040261258608652) (lf 14564352199) (lf 14564352199)) (lf 2007219)) (node (node (lf 14832377997) (lf 1135019265344110668) (lf 14832377997) (lf 14832377997)) (node (lf 12819325111) (lf 102262635135034) (lf 12819325111) (lf 12819325111)) (node (lf 16980386013) (lf 6493974572352735019030) (lf 16980386013) (lf 16980386013)) (lf 141304359002353))) (node (node (node (lf 106501) (lf 3260741) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 8855256905078282829868) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 1080987063388209236) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798886) (lf 1153029267752779812) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11611021453) (lf 3375481) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176731369614) (lf 9297996781644673400884) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901283135817486237712) (lf 140750239850558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 1153030369009254462) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 98964099989511) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669463) (lf 9371873831031705026614) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004269683425430) (lf 1153018271159943182) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16980549813)) (node (node (lf 14966841505) (lf 119855827861588) (lf 14966841505) (lf 14966841505)) (node (lf 466977) (lf 9298194943326812946490) (lf 466977) (lf 466977)) (node (lf 1843423) (lf 1153030366324899862) (lf 1843423) (lf 1843423)) (lf 3211529))) (node (node (node (lf 1630343) (lf 3244369) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 8265060173910305767468) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 1035947769116541018) (lf 121510062301387) (lf 121510062301387)) (node (lf 13282196222757367775272) (lf 8191291208715307974694) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 1008905279020630068) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 6051198665889813790732) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 1153040265150922822) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 1135007170716205110) (lf 12416458905) (lf 12416458905)) (node (lf 833265998702641304) (lf 9371954895824997842998) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608357357961290) (lf 7969669061156398088212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 13872496543863466164312)) (node (node (lf 999903581216882830) (lf 1080983766396960858) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 11953832472922519257092) (lf 112158239785036) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 1153030366593335322) (lf 53332690018385) (lf 53332690018385)) (lf 3178773))) (node (node (node (lf 1646725) (lf 3473755) (lf 1646725) (lf 1646725)) (node (lf 3020251149) (lf 8265123224305089069100) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898083468) (lf 9298240003512342544486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133264657432618) (lf 1153029268558086192) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027202705) (lf 837764097751072812) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 9371981916323250487348) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 8191093036038052151308) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 1153049062854688862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14698111123) (lf 1080966174210916410) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 8855355991966666555450) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 7231952420594004721684) (lf 51133398294605) (lf 51133398294605)) (lf 1153060609606975724)) (node (node (lf 12013838499) (lf 1144037459715145824) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1135019264605880396) (lf 15503777987) (lf 15503777987)) (node (lf 141302345490641) (lf 7010591498306157215776) (lf 141302345490641) (lf 141302345490641)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8043591158634331406380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012101) (lf 1080977168320561230) (lf 15638012101) (lf 15638012101)) (node (lf 16443580613) (lf 7010555471708161441828) (lf 16443580613) (lf 16443580613))) (node (node (lf 13624270987) (lf 3457387) (lf 13624270987) (lf 13624270987)) (node (lf 12819243175) (lf 8264961099116549947444) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125265038) (lf 140754333990944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177933) (lf 1153029269094957112) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147925139) (lf 837768495797583924) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 8265060179407863906358) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054487) (lf 1153002877996924942) (lf 14967054487) (lf 14967054487)) (lf 2056403)) (node (node (lf 120957017735316) (lf 113258758045774) (lf 120957017735316) (lf 120957017735316)) (node (lf 17114325179) (lf 8486484160886587736122) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034767) (lf 1153011674626949142) (lf 53332690034767) (lf 53332690034767)) (lf 141304291885296))) (node (node (node (lf 1155205) (lf 3211591) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 7527109346167288709164) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 1080990361923141716) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288167) (lf 1153035864822644772) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1215980696489771014) (lf 3473785) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 7583703085) (lf 8043699249423435006004) (lf 7583703085) (lf 7583703085)) (node (lf 114912858317001) (lf 1130525566220091472) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114734831) (lf 1153042463637340222) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797333) (lf 1144013270325116980) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 100063611879478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 1153029266276384782) (lf 66526963769429) (lf 66526963769429)) (lf 8121147495)) (node (node (lf 12819062927) (lf 131950455947348) (lf 12819062927) (lf 12819062927)) (node (lf 1597507) (lf 9372026955618059157562) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 8191345243114743496726) (lf 17114587355) (lf 17114587355)) (lf 3326217))) (node (node (node (lf 335889) (lf 3391829) (lf 335889) (lf 335889)) (node (lf 10994520700901422022666) (lf 9371864818334892130348) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301381) (lf 9372026973210245202010) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145161) (lf 8191345251910836518950) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1144013269855010868) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966728) (lf 6493929530858903093260) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074449) (lf 1153049061244076102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 927843786880041018) (lf 1269787) (lf 1269787)) (node (lf 101717040758936) (lf 9371981917422762115126) (lf 101717040758936) (lf 101717040758936)) (node (lf 104576584825607806998102042) (lf 7010483405318030360596) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 13872496542763149099064)) (node (node (lf 1297089471455625232) (lf 1135026961925505114) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 918844288368394372) (lf 8855419052257054507084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800609) (lf 1153043560733065242) (lf 53332555800609) (lf 53332555800609)) (lf 3293461))) (node (node (node (lf 1384601) (lf 3244383) (lf 1384601) (lf 1384601)) (node (lf 3020201997) (lf 9298140892434703007788) (lf 3020201997) (lf 3020201997)) (node (lf 61029271347279) (lf 1135039055815180400) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941675) (lf 1153035865627951152) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 94567060373548) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1135006070466347060) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995624981) (lf 7969786150348663422988) (lf 51132995624981) (lf 51132995624981)) (lf 9445818464106941382832)) (node (node (lf 12550627475) (lf 1144016568860000314) (lf 12550627475) (lf 12550627475)) (node (lf 3959857197) (lf 927843783457488954) (lf 3959857197) (lf 3959857197)) (node (lf 68725987057749) (lf 1153022669609173012) (lf 68725987057749) (lf 68725987057749)) (lf 2089087)) (node (node (lf 1351717) (lf 1144040758250029158) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1008919572671791182) (lf 4899528773) (lf 4899528773)) (node (lf 123709890961569) (lf 7305766425083811184672) (lf 123709890961569) (lf 123709890961569)) (lf 3326241)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 9371756731943835041836) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 134156258181316) (lf 7674674287159932289060) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 11476983951) (lf 7527109350565335220276) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412365) (lf 140749300523056) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941677) (lf 8191291218610912624696) (lf 1941677) (lf 1941677))) (node (node (lf 10256632912558071889926) (lf 98965106884660) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730988573316399126) (lf 9298077847537477845046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967005335) (lf 7010483402019495477262) (lf 14967005335) (lf 14967005335)) (lf 2007157)) (node (node (lf 10805797007) (lf 1035941173053407310) (lf 10805797007) (lf 10805797007)) (node (lf 2089151) (lf 9371927876426256826426) (lf 2089151) (lf 2089151)) (node (lf 1576312652513886286) (lf 7969786155846221561878) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 141304157569248))) (node (node (node (lf 1105927) (lf 3375437) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 8264979109117012951084) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 131949449314388) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071984270166769830) (lf 8191345250811324891172) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1187983) (lf 3375485) (lf 1187983) (lf 1187983)) (node (lf 11879686289) (lf 9371864822732938641460) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 140752253116508) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 8117540277710028996676) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959257) (lf 927841587856785462) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 8486484158687564480566) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 8191291195521168441358) (lf 66526963769369) (lf 66526963769369)) (lf 7986798647)) (node (node (lf 14966513807) (lf 138547391594580) (lf 14966513807) (lf 14966513807)) (node (lf 14161584323) (lf 927853679062138956) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 7010483408616565243930) (lf 17114587343) (lf 17114587343)) (lf 3260685))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 9298086849239174463532) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1035951067651424352) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 1153022671488221232) (lf 893027) (lf 893027))) (node (node (lf 10805715087) (lf 810742499852582956) (lf 10805715087) (lf 10805715087)) (node (lf 12550856883) (lf 9298140896832749518900) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 7010483400919983849484) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347177) (lf 1153042464845299792) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1270064574753816586) (lf 102263641767994) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228341787) (lf 1135007169977974838) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029675162) (lf 6789140490831622602772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007675)) (node (node (lf 15100813465) (lf 1080987064797626464) (lf 15100813465) (lf 15100813465)) (node (lf 12027628456416746422278) (lf 8486511192379956658252) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 12986944728738600517664) (lf 7010510433512864399392) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227927))) (node (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9298167914032467279916) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 828739303894351884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056395) (lf 8191345257408394657840) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 7600896327959819272246) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 8117423153333391573004) (lf 48933972254741) (lf 48933972254741)) (lf 958515)) (node (node (lf 10805797013) (lf 112159246417996) (lf 10805797013) (lf 10805797013)) (node (lf 1024053) (lf 8855364999165921312826) (lf 1024053) (lf 1024053)) (node (lf 123709890977997) (lf 1153029266679037972) (lf 123709890977997) (lf 123709890977997)) (lf 14093884496544365527102)) (node (node (lf 10773132750418941878276) (lf 1135039056553410672) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 5436416069) (lf 1144027563506171982) (lf 5436416069) (lf 5436416069)) (node (lf 141302345441489) (lf 8191210140623480274976) (lf 141302345441489) (lf 141302345441489)) (lf 3260709))))) (node (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 139646903238776) (lf 12148121765) (lf 12148121765)) (node (lf 7047159881) (lf 9371927887421373104206) (lf 7047159881) (lf 7047159881)) (node (lf 9445746397716005191840) (lf 1153030366995988512) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 2885902347) (lf 3424615) (lf 2885902347) (lf 2885902347)) (node (lf 8707655931444491223180) (lf 1135001672419835948) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 140754333892628) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 7674701319752812838968) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 1135001672419213317) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 8855274924974350483510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726246480931749908) (lf 1153035863212032012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023669)) (node (node (lf 14832328845) (lf 112159112495180) (lf 14832328845) (lf 14832328845)) (node (lf 8523341883) (lf 1008908577555513402) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 1153042460818767892) (lf 16980353243) (lf 16980353243)) (lf 9445881521099733975230))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 8043600165833586163756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 1135026961187029076) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 7969876235535350530084) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 855780697633505422) (lf 8486340042399976734772) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843418129) (lf 140749837393976) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211047) (lf 1153043562746331192) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282175639) (lf 1008905281637974068) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 8855364996966898057270) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568621060294) (lf 8191102044336818536462) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 8389566517)) (node (node (lf 14966595735) (lf 1135020364855738446) (lf 14966595735) (lf 14966595735)) (node (lf 4228325409) (lf 9371954898024021098554) (lf 4228325409) (lf 4228325409)) (node (lf 15101321435) (lf 1153025968278323222) (lf 15101321435) (lf 15101321435)) (lf 3547567))) (node (node (node (lf 1171591) (lf 3490127) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 9371783753541599313964) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 1008926171352268890) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243913) (lf 1153025969352065062) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1140973581) (lf 3506557) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 9298086853637220974644) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556937) (lf 5903597691702104670220) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 8117504250012521594950) (lf 1974385) (lf 1974385))) (node (node (lf 14563877015) (lf 1080963975187660854) (lf 14563877015) (lf 14563877015)) (node (lf 8120639529) (lf 8486511180285328752694) (lf 8120639529) (lf 8120639529)) (node (lf 123159866572952) (lf 1153043559927758862) (lf 123159866572952) (lf 123159866572952)) (lf 16577781943)) (node (node (lf 999903581619568790) (lf 1008926172224684122) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 46734412128323) (lf 1008918473160163404) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690051161) (lf 1153022670011826202) (lf 53332690051161) (lf 53332690051161)) (lf 3244303))) (node (node (node (lf 1187973) (lf 3359067) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 94566053740588) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1144037459111116896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811083) (lf 8191210149419573297200) (lf 811083) (lf 811083))) (node (node (lf 14026940557) (lf 837764092583575557) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 7231862344203410636812) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314353) (lf 1153049062452035672) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1532059) (lf 1035930177802911802) (lf 1532059) (lf 1532059)) (node (lf 1126004372998078618) (lf 8043699252721969889338) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555817045) (lf 7010555462912068419604) (lf 53332555817045) (lf 53332555817045)) (lf 2072701)) (node (node (lf 3422904355) (lf 1135030259721961479) (lf 3422904355) (lf 3422904355)) (node (lf 13893181639) (lf 9371981929517390020684) (lf 13893181639) (lf 13893181639)) (node (lf 123710025212113) (lf 7969786161343779700768) (lf 123710025212113) (lf 123710025212113)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 10846928731713944436742) (lf 6862999537914772619308) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638012103) (lf 1035941172046774350) (lf 15638012103) (lf 15638012103)) (node (lf 843875) (lf 8191345248612301635616) (lf 843875) (lf 843875))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 11879669927) (lf 7600878312461798129716) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 140754333941786) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 1153025970560024632) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981044251920580612) (lf 819754097288069172) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 7600977392753112088630) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564352151) (lf 8191345237617185357836) (lf 14564352151) (lf 14564352151)) (lf 2056439)) (node (node (lf 14832279693) (lf 1144026464464650316) (lf 14832279693) (lf 14832279693)) (node (lf 12819325111) (lf 1135009369000935482) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 7010483406417541988374) (lf 16980353229) (lf 16980353229)) (lf 141304359002337))) (node (node (node (lf 172037) (lf 3293509) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 819749698234925100) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 123153356161108) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563297027211302) (lf 7969930278730879074340) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758734477) (lf 3408249) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176731336846) (lf 9371783757939645825076) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298487312) (lf 140754334236734) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449927759) (lf 1153035866567475262) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 1135006070465789957) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 981884780365381686) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568620961942) (lf 1153022669206519822) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2007221)) (node (node (lf 10403111055) (lf 123154362794068) (lf 10403111055) (lf 10403111055)) (node (lf 401441) (lf 9371981919621785370682) (lf 401441) (lf 401441)) (node (lf 15101321423) (lf 8191291199919214952470) (lf 15101321423) (lf 15101321423)) (lf 3227913))) (node (node (node (lf 204807) (lf 3260753) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 8486421102795223040044) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9298194960918998990938) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 1153035864956862502) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1035926877187506228) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 6789068428839538032652) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488242360368) (lf 8191345269503022563398) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563942553) (lf 1144014369836744758) (lf 14563942553) (lf 14563942553)) (node (lf 101717040857256) (lf 8855473083357955145782) (lf 101717040857256) (lf 101717040857256)) (node (lf 104576584825608357357961242) (lf 1153003977911222292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 13872496543863466164280)) (node (node (lf 1318945) (lf 119855828107354) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 1135019264605585484) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332690018337) (lf 1153035864151556122) (lf 53332690018337) (lf 53332690018337)) (lf 3195157))) (node (node (node (lf 1253521) (lf 3490139) (lf 1253521) (lf 1253521)) (node (lf 3288703013) (lf 8486484153190006341676) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1135033558257041510) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 8191246178216592326704) (lf 1958125) (lf 1958125))) (node (node (lf 7674638256168252850316) (lf 927836090298646572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3557072917) (lf 1080962874669400116) (lf 3557072917) (lf 3557072917)) (node (lf 1728659) (lf 1153011673955860492) (lf 1728659) (lf 1728659)) (lf 9445818464107210014896)) (node (node (lf 12550627467) (lf 102263642062906) (lf 12550627467) (lf 12550627467)) (node (lf 483381) (lf 918836586618650682) (lf 483381) (lf 483381)) (node (lf 68725718605909) (lf 7674674278363839266836) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609606975708)) (node (node (lf 12013854883) (lf 126452763656294) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 1144026463994839116) (lf 15503843527) (lf 15503843527)) (node (lf 123710025113761) (lf 8117396142730743578656) (lf 123710025113761) (lf 123710025113761)) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 8264952087519248678956) (lf 11342766243) (lf 11342766243)) (node (lf 14564335817) (lf 9298239990318203011150) (lf 14564335817) (lf 14564335817)) (node (lf 16443580581) (lf 7969786163542802956324) (lf 16443580581) (lf 16443580581))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 12819243151) (lf 8486322028001467220020) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 140754334040102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177901) (lf 8191246182614638837816) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147957909) (lf 918833289090400308) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 8486421108292781178934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667271) (lf 8191029986742780477454) (lf 16577667271) (lf 16577667271)) (lf 2056371)) (node (node (lf 120957017735308) (lf 981897977524863054) (lf 120957017735308) (lf 120957017735308)) (node (lf 1564855) (lf 8855419042361449857082) (lf 1564855) (lf 1564855)) (node (lf 69825498701915) (lf 7231916392896497319958) (lf 69825498701915) (lf 69825498701915)) (lf 141304291885280))) (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 7600896322462261133356) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 126451891093588) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608413863) (lf 8117540260117842952228) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703081) (lf 8265060178308352278580) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573325) (lf 140751447810128) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194319) (lf 1153043563148984382) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410069) (lf 1144013270459334708) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 1135007169977679926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 8117459183229922230286) (lf 66526426865737) (lf 66526426865737)) (lf 8121147447)) (node (node (lf 14966546575) (lf 8926462036) (lf 14966546575) (lf 14966546575)) (node (lf 4765294659) (lf 1135009369001230394) (lf 4765294659) (lf 4765294659)) (node (lf 1827035) (lf 1153042460952985622) (lf 1827035) (lf 1827035)) (lf 3178765))) (node (node (node (lf 598033) (lf 3424597) (lf 598033) (lf 598033)) (node (lf 1417387) (lf 8043708252224643252268) (lf 1417387) (lf 1417387)) (node (lf 130306155323589) (lf 1135026961187274842) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145129) (lf 1153042462026727462) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436088337) (lf 9060384773) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 8265123228703135580212) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1153003977374351372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074417) (lf 8117540284307098763344) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738707987) (lf 102260219002885) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716906541208) (lf 1080963974181027894) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610379350219) (lf 7969714097152671875092) (lf 122610379350219) (lf 122610379350219)) (lf 1024123)) (node (node (lf 1319065) (lf 1144034161046044762) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 981896877006602316) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 1153049058291286042) (lf 53332555735073) (lf 53332555735073)) (lf 3326229))) (node (node (node (lf 1646745) (lf 3318163) (lf 1646745) (lf 1646745)) (node (lf 97318390292645) (lf 9371927868729675431980) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 1144046255204139120) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056431) (lf 8117540266714912718896) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 981879285692973100) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 1144013269855305780) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1153018271025725452) (lf 46734814781461) (lf 46734814781461)) (lf 9445818463007429755056)) (node (node (lf 14698111123) (lf 1144016568389681159) (lf 14698111123) (lf 14698111123)) (node (lf 8389091381) (lf 8043708259921224646714) (lf 8389091381) (lf 8389091381)) (node (lf 68725987057741) (lf 8117423157731438084116) (lf 68725987057741) (lf 68725987057741)) (lf 14093884496544902529118)) (node (node (lf 88253503491431971867082756) (lf 131950321795184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 1080977167783460942) (lf 5436416071) (lf 5436416071)) (node (lf 141302345474257) (lf 7674701306558673305632) (lf 141302345474257) (lf 141302345474257)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 6863008545114027376684) (lf 12282290339) (lf 12282290339)) (node (lf 5302231115) (lf 1008926169741606996) (lf 5302231115) (lf 5302231115)) (node (lf 134156258181284) (lf 7969822192339821985828) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819193999) (lf 7600896326860307644468) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434573) (lf 140754334122032) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 1153035866164822072) (lf 16980484301) (lf 16980484301))) (node (node (lf 1252013892092182534) (lf 981883683873701940) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105015777091763) (lf 9371864823832450269238) (lf 105015777091763) (lf 105015777091763)) (node (lf 14161600663) (lf 7674566188674247294990) (lf 14161600663) (lf 14161600663)) (lf 8389599349)) (node (node (lf 12819112091) (lf 1080977169192976462) (lf 12819112091) (lf 12819112091)) (node (lf 516153) (lf 8486511182484352008250) (lf 516153) (lf 516153)) (node (lf 1576329145255452762) (lf 8191147084731138834454) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3195139))) (node (node (node (lf 122887) (lf 3391821) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 8486340038001930223660) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1135039055815114836) (lf 51132727140365) (lf 51132727140365)) (node (lf 1108013067185733798) (lf 1153042461892509732) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 16174686381) (lf 927840484922605620) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595529) (lf 140754334482524) (lf 132505178595529) (lf 132505178595529)) (node (lf 1958119) (lf 1153040265016705092) (lf 1958119) (lf 1958119))) (node (node (lf 5973155865) (lf 100064618512438) (lf 5973155865) (lf 5973155865)) (node (lf 3825655861) (lf 8855419040162426601526) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 1153035863346249742) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17114783975)) (node (node (lf 14966841495) (lf 138546787287047) (lf 14966841495) (lf 14966841495)) (node (lf 13624729795) (lf 927853681478058060) (lf 13624729795) (lf 13624729795)) (node (lf 1827023) (lf 1153009475872096282) (lf 1827023) (lf 1827023)) (lf 3293453))) (node (node (node (lf 1187975) (lf 3227993) (lf 1187975) (lf 1187975)) (node (lf 1400995) (lf 9371873825534146887724) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 9298194964217533874272) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 7305766433879904206896) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 810742499986800684) (lf 11879456911) (lf 11879456911)) (node (lf 12282388643) (lf 9371927873127721943092) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 7674566187574735667212) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856721) (lf 8560289163674697580624) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1270064576834265106) (lf 981886982408585274) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3959840795) (lf 1144014369366933558) (lf 3959840795) (lf 3959840795)) (node (lf 9224371956933029609626) (lf 7231862348601457147924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2072827)) (node (node (lf 15100813465) (lf 1080987064931844192) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 1008918474770874444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600452128) (lf 6789194540624220913696) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277079))) (node (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 9371954890327439704108) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1130517865075179532) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056363) (lf 1153042462697816112) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 1035922481355735084) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 837769591886659638) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51132995510293) (lf 1153025967607234572) (lf 51132995510293) (lf 51132995510293)) (lf 974931)) (node (node (lf 10805797005) (lf 981896878013235276) (lf 10805797005) (lf 10805797005)) (node (lf 1024045) (lf 927843785873408058) (lf 1024045) (lf 1024045)) (node (lf 139103322218715) (lf 1153030366190682132) (lf 139103322218715) (lf 139103322218715)) (lf 115457101795695841518534718)) (node (node (lf 99517413499043) (lf 1144046255673950320) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 8486484171881704013902) (lf 5973286981) (lf 5973286981)) (node (lf 123709622460577) (lf 8560145022098342395936) (lf 123709622460577) (lf 123709622460577)) (lf 3309861))))) (node (node (node (node (node (lf 286731) (lf 3244331) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 139647037456504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 1008919574282502222) (lf 13490512069) (lf 13490512069)) (node (lf 9445746397716005126304) (lf 8191291205416773091360) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9597722763) (lf 3457383) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907596) (lf 1144008871808794668) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131406606508239) (lf 1130517865746268182) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194605) (lf 7969849224932702535736) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 1135001673023848492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 837769594302578742) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400518164) (lf 8117540246923703418892) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2056437)) (node (node (lf 10805747853) (lf 112159246712908) (lf 10805747853) (lf 10805747853)) (node (lf 8523341879) (lf 1035930175722389562) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218701) (lf 1153043560330412052) (lf 139103322218701) (lf 139103322218701)) (lf 9445881521099197104318))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 8264961094718503436332) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 1144034160575987796) (lf 14698520779) (lf 14698520779)) (node (lf 57731273252903) (lf 8117450188125295378468) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988683) (lf 3473779) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176731369638) (lf 8855274923874838855732) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553901350691461298487368) (lf 140754334187576) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8523751535) (lf 1153029269497610302) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237139) (lf 1035926879402246196) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 927841586850152502) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878626533526) (lf 1153012773601722382) (lf 999917878626533526) (lf 999917878626533526)) (lf 7852433461)) (node (node (lf 12819112079) (lf 1144027564110495822) (lf 12819112079) (lf 12819112079)) (node (lf 4228259873) (lf 8855473085556978401338) (lf 4228259873) (lf 4228259873)) (node (lf 15101321423) (lf 1153029266813255702) (lf 15101321423) (lf 15101321423)) (lf 3383707))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 918828887621337132) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 9298167939321234718810) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755017) (lf 8191246172719034187814) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 1080961228892078224) (lf 9371873829932193398836) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579145) (lf 7674485122781442850828) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 8191291226307494019142) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393365) (lf 100064484589622) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 1008906380142968886) (lf 101717107974313) (lf 101717107974313)) (node (lf 1794139) (lf 1153049057485979662) (lf 1794139) (lf 1794139)) (lf 2023607)) (node (node (lf 999903581619568782) (lf 1008926172358901850) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 46734412161093) (lf 1035940071327039564) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051153) (lf 1153025968546758682) (lf 53332690051153) (lf 53332690051153)) (lf 3260687))) (node (node (node (lf 1253509) (lf 3391835) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 1135001672419541036) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 9372081019704308629600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811051) (lf 8560145030894435418160) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 837764097616855084) (lf 11879587985) (lf 11879587985)) (node (lf 3557187605) (lf 9371954894725486215220) (lf 3557187605) (lf 3557187605)) (node (lf 6107586579) (lf 7969732107153134878732) (lf 6107586579) (lf 6107586579)) (node (lf 132506789224625) (lf 1153043565162250332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1794203) (lf 1035930175722176519) (lf 1794203) (lf 1794203)) (node (lf 1126004372998013082) (lf 8265060181606887161914) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555817037) (lf 8191147083631627206676) (lf 53332555817037) (lf 53332555817037)) (lf 14020088513050675347548)) (node (node (lf 11208532131) (lf 1135030260460388448) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 1080976068808933452) (lf 15503794375) (lf 15503794375)) (node (lf 141302345490653) (lf 8117360113933724549152) (lf 141302345490653) (lf 141302345490653)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 7527082324569524437036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 9298194954321929224270) (lf 14027399365) (lf 14027399365)) (node (lf 811075) (lf 1153042461624074272) (lf 811075) (lf 811075))) (node (node (lf 10403045515) (lf 3359083) (lf 10403045515) (lf 10403045515)) (node (lf 12819243179) (lf 819754093865517108) (lf 12819243179) (lf 12819243179)) (node (lf 8781587041621250719886) (lf 1130500274231050272) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974509) (lf 7969876246530466807864) (lf 1974509) (lf 1974509))) (node (node (lf 83418980840614172431630340) (lf 837768495663366196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 918834385179476022) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967054535) (lf 1153042460281896972) (lf 14967054535) (lf 14967054535)) (lf 2023635)) (node (node (lf 87971266199692) (lf 1144026464598868044) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564859) (lf 1144016568389894202) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520908) (lf 7969714098252183502870) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141304358904033))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 9297978762848117375020) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 1135030259721961556) (lf 13893197963) (lf 13893197963)) (node (lf 131407277777095) (lf 8117504231320823922724) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176328683662) (lf 7600977391653600460852) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461298454544) (lf 140754334302278) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735119) (lf 1153040264614051902) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410071) (lf 1135006071070359604) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 1008906378532257846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568218308758) (lf 8117423154432903200782) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 2023543)) (node (node (lf 12819062935) (lf 126452897726548) (lf 12819062935) (lf 12819062935)) (node (lf 3825606689) (lf 1080966173204283450) (lf 3825606689) (lf 3825606689)) (node (lf 17114603743) (lf 1153035863883120662) (lf 17114603743) (lf 17114603743)) (lf 3260681))) (node (node (node (lf 598023) (lf 3342673) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 918828890037256236) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 1080983765390327898) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 8560262118987189125158) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 98964100251700) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353737) (lf 8191020978444014092300) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 1153042464174211142) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14564139161) (lf 1144014369970962486) (lf 14564139161) (lf 14564139161)) (node (lf 101717040857240) (lf 1035927977907241014) (lf 101717040857240) (lf 101717040857240)) (node (lf 104576584825608357357895706) (lf 1153006176934510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 13872496543863466033208)) (node (node (lf 6509830169) (lf 1135026961187028997) (lf 6509830169) (lf 6509830169)) (node (lf 13490495683) (lf 1144026463994544204) (lf 13490495683) (lf 13490495683)) (node (lf 53332689952801) (lf 1153040262198132762) (lf 53332689952801) (lf 53332689952801)) (lf 3227925))) (node (node (node (lf 1384593) (lf 3539291) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 8855419034664868462636) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 1144040757646000230) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056429) (lf 1153030368069730352) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 94563637493765) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 9298239976024551850036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569923) (lf 7010555458514021908492) (lf 14698569923) (lf 14698569923)) (lf 8892402629997261095088)) (node (node (lf 14698111115) (lf 1135009369605242938) (lf 14698111115) (lf 14698111115)) (node (lf 483373) (lf 9298077849736501100602) (lf 483373) (lf 483373)) (node (lf 68725718605901) (lf 7969822183543728963604) (lf 68725718605901) (lf 68725718605901)) (lf 1153060609606910172)) (node (node (lf 12013887651) (lf 126452897874022) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 9372081008709192351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961617) (lf 1153022670414479392) (lf 123709890961617) (lf 123709890961617)) (lf 3244321)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 12282306727) (lf 810742498980167724) (lf 12282306727) (lf 12282306727)) (node (lf 15638077641) (lf 1135020364117508174) (lf 15638077641) (lf 15638077641)) (node (lf 15637979301) (lf 1153018272636338212) (lf 15637979301) (lf 15637979301))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 16040583345) (lf 9297978767246163886132) (lf 16040583345) (lf 16040583345)) (node (lf 1712209) (lf 1130507971886301232) (lf 1712209) (lf 1712209)) (node (lf 2072813) (lf 1153030368606601272) (lf 2072813) (lf 2072813))) (node (node (lf 810731505810817156) (lf 927840484519739399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 8855355989767643299894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564253847) (lf 1153003977508569102) (lf 14564253847) (lf 14564253847)) (lf 1728691)) (node (node (lf 120957017686156) (lf 1008919575154917454) (lf 120957017686156) (lf 120957017686156)) (node (lf 17114325175) (lf 981886981401952314) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701903) (lf 7305703369191469744150) (lf 69825498701903) (lf 69825498701903)) (lf 1157564759124345056))) (node (node (node (lf 1351813) (lf 3260743) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 837764094328520748) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1135033558256894036) (lf 1679437) (lf 1679437)) (node (lf 1108016365787996358) (lf 8191327236412815376420) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1216014781417381894) (lf 3187075) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 7583703057) (lf 918833288083767348) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595533) (lf 140751448006736) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974511) (lf 1153049060707205182) (lf 1974511) (lf 1974511))) (node (node (lf 5972893717) (lf 837769595309211702) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 1144014369366638646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 1153030365788028942) (lf 66526426865689) (lf 66526426865689)) (lf 8523800679)) (node (node (lf 14966841499) (lf 8053751815) (lf 14966841499) (lf 14966841499)) (node (lf 13356277955) (lf 1144016568390189114) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 1153043560464629782) (lf 14967070927) (lf 14967070927)) (lf 3195149))) (node (node (node (lf 598041) (lf 3473749) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 8265069181109560524844) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1144034160576233562) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110232232) (lf 7010591507102250238000) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219409) (lf 8926167047) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 8855419039062914973748) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1153006176397639692) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419363537) (lf 1153040265822011472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 50031738707979) (lf 102263507550266) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 9298239977124063477814) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 8191075026037589147668) (lf 122610379350171) (lf 122610379350171)) (lf 1040507)) (node (node (lf 1319057) (lf 1144034161180262490) (lf 1319057) (lf 1319057)) (node (lf 56630151028807) (lf 9298140910026889052236) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332287299617) (lf 6493992592248802672672) (lf 53332287299617) (lf 53332287299617)) (lf 3162391))) (node (node (node (lf 1646761) (lf 3342687) (lf 1646761) (lf 1646761)) (node (lf 97318390292621) (lf 8486511174787770613804) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 9372081028500401651824) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 8560262124484747264048) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 981879285827190828) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 7231952416195958210572) (lf 51133264076869) (lf 51133264076869)) (lf 974965)) (node (node (lf 14698111115) (lf 1144016568994218042) (lf 14698111115) (lf 14698111115)) (node (lf 8389091373) (lf 8265069188806141919290) (lf 8389091373) (lf 8389091373)) (node (lf 68725718556749) (lf 1153025968144105492) (lf 68725718556749) (lf 68725718556749)) (lf 14093884496544902529086)) (node (node (lf 10773096719422698307588) (lf 131950456012912) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5973286983) (lf 113257751412814) (lf 5973286983) (lf 5973286983)) (node (lf 123709890896033) (lf 7969849211738563002400) (lf 123709890896033) (lf 123709890896033)) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 7527091331768779194412) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 1035947767908483156) (lf 6107537483) (lf 6107537483)) (node (lf 129757942939812) (lf 8117396144929766834212) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819161231) (lf 837768492375031860) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412361) (lf 972878681226281016) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 8117540271112959230008) (lf 16980484269) (lf 16980484269))) (node (node (lf 1252030384833748998) (lf 1008905279020367877) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 101717107957927) (lf 927841584434233398) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 8191075022739054264334) (lf 14966907031) (lf 14966907031)) (lf 8121131093)) (node (node (lf 14966595739) (lf 1080977169327194190) (lf 14966595739) (lf 14966595739)) (node (lf 516145) (lf 8855446063959214129210) (lf 516145) (lf 516145)) (node (lf 15101321435) (lf 1153018271696814102) (lf 15101321435) (lf 15101321435)) (lf 3260675))) (node (node (node (lf 188423) (lf 3457357) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 8855274919476792344620) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 138546787582036) (lf 51132458639373) (lf 51132458639373)) (node (lf 1108016365720617126) (lf 7969786164642314584102) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171595) (lf 3416479) (lf 1171595) (lf 1171595)) (node (lf 16174686377) (lf 8043708256622689763380) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353743) (lf 140752387334238) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 8191345268403510935620) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893333) (lf 981884783385329718) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 981884782378696758) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987383320) (lf 1153040261392826382) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2089207)) (node (node (lf 14966841487) (lf 138547525812308) (lf 14966841487) (lf 14966841487)) (node (lf 14161633475) (lf 9298086866831360507980) (lf 14161633475) (lf 14161633475)) (node (lf 2089183) (lf 7010555466210603302938) (lf 2089183) (lf 2089183)) (lf 3326221))) (node (node (node (lf 1253511) (lf 3277145) (lf 1253511) (lf 1253511)) (node (lf 1532075) (lf 981879282807242796) (lf 1532075) (lf 1532075)) (node (lf 130306960629901) (lf 9371981940512506298464) (lf 130306960629901) (lf 130306960629901)) (node (lf 909411) (lf 7674701315354766327856) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 819749693805658117) (lf 14026940559) (lf 14026940559)) (node (lf 12282388627) (lf 8486511179185817124916) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1153009474932572172) (lf 1728595) (lf 1728595)) (node (lf 141303419347153) (lf 1153043564356943952) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1270064576834265098) (lf 1008908580038639674) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3959775259) (lf 9372080996614564446262) (lf 3959775259) (lf 3959775259)) (node (lf 9224362949183415074970) (lf 7674584206371291693076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089211)) (node (node (lf 1335331) (lf 123154228772960) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 9298167931624653324364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738332016672) (lf 7010555469509138186272) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293463))) (node (node (node (lf 1812045835) (lf 3490145) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 9298194935630231552044) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945547) (lf 140754333827084) (lf 122609573945547) (lf 122609573945547)) (node (lf 1663147) (lf 1153043562209460272) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 1080958477629521964) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 8043618185729653817398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632900) (lf 8191237151226128269324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 811059)) (node (node (lf 14832378011) (lf 1008918475777507404) (lf 14832378011) (lf 14832378011)) (node (lf 1423205655862738988) (lf 9298086856935755857978) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 15101305051) (lf 1153035863748902932) (lf 15101305051) (lf 15101305051)) (lf 141304358756543)) (node (node (lf 11611185315) (lf 1144046255808168048) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 8855419053356566134862) (lf 7047028805) (lf 7047028805)) (node (lf 141302345441441) (lf 1153025968949411872) (lf 141302345441441) (lf 141302345441441)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p30971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc52825c6790de1229645884df114940c602d90310149412635b825f07160aba823c6b30f05411635886389f8f16fc7e3486590ca232443c85d8a08716b430440b7807a02da820c6ab0c511eb645487ad00b51fce42781d3103a1fca803d00700b5402602d900903e940fe0a18078a07b143c28b81c890b321643ebc8b70fad40ee0a58cae914722fc4518702a07315a47c747af8f5e016a81bc1d3203340643ed503590b61f3645c87cca06715bc5f05031a02a1eaa815c569205540be2b7856912fd40b660e857717a140ae2b7856d178940a6078811c8f6f1edc8148bdf0ad630ba814c5650ace2f323dbcc4717ae15c4612415d82ba1eda813c4d100f1409602280490551408e18b88cd102322c4408502191622296452870290bb22a442e501f8fd61f0645b87c0a03b074c80dc85d203322a43f75017870a0e1c584501591721eda661c14d195f039c03c4c95998632543138caea0270dbc1b68909040a24c2808c7b711721f62807c03f0fb20472806c3c309fd402e02d81f720131fdc3d547af8f5e043444a87d09eab016c7aa885ea00f1eb4454884aa00b011415747f991521fe2801c0df00f1400616080789fff053c03c4ffd857a3fee35b82aa9ff33bf4391865d0ecd3fde2af868109e213bc12d8ff584ae00a27f9c1651e093fc617182e108513e563af86c11f293fbe3af873d0d721e0a7f6c75b0712231a79acf3510c93fae7d48aa891032204422482381d601e240cc82310313fa62df8af4910f227c4434fe78bf6149a7f2c87b0bb53f8e36482b1054d3f7e7ef8af31fc33ea41b88aa89fbf3ea4554869f06de285a7eec8bf10f5210646488409fb71cdc35587749fb3097c7d3c7631f4d3f5e12383549fab12dc2474fd3884611827e8c41300f10da63b18ef506d23bdc17082e31f113f3e34887989f9b1fac3f1c8b70fc53f2e7aa805a9deb1d8c33f826304ca3bd27e4c34d1d491e9e35387a691271a9c3ba466b912619aa7e3c6b30f013f1635b82a69f8715f43b687090ab13f0639f87809f0f1d8c38b82e105c63e1c2b04fbf8ec615fc0b8855d0ab619fc38b836a8f431e8445e4fbd893a1b2a7bac759083e1a247ba4fbb84be1a027dcc4290d013e0606184908f4f1d6443f87a71f013ede0b28fa49f6b097c7d9c6a1015a0a1a3d3c8650eea1e9c37b88bb0ecd3ec63b183910d821cfc3c44faf919221927c0c7590a9e15343308f808ef71d5c3bd4fad87da3bc27d5c6af0ef5231e39c877890ff1d5446388cb0f4e1e8445d88671f551e8e3d1887e9f57153c2a6865d0df21d9a7d4c76304be05947d3c38f06cd3e963b182db071a0d921c9c76307261e227d1c763071e0daa7d0c74702520ce2296c215055d149e296870f0a4d3e7e35a86809f3b10bc21580289f371d5c3b38f590eef1d5c39b86ab0eed18b6306862c9f331aec7cbc3ed0e8618fa7cac3910f053e4e1cb8782911f1e9c447866a90db1e8c4364f918d1215bc7c7c5990eae3e343b388bb0f4e21944638f149f1b166421086af0eae1bdc37c877509b2152a7c5c8bf10cd3e262198f87886200a2214c429084a00a27c2c77509b313644334f638d423d8a7c1c2b30d91221644288cc9f031bf43ba4f7f89d216d42b0483f913e20fa7bec5870d3a1dba7bdcefb112d3de63508f4a9eef13842b5854a9eeb232c3d08867118e1e9c45d856f0ece1be42a54f738d4e3dc63ab87769edf0acc3654f6d8e521a5c30e4f5d8ec63d727b5c0c304be0e3c1554f698e8e04a41994f599eb2231a7b3c7170a5d22164588884869f0d3c3354f658cd621ac44f88929ec702b41444f6189d21d1c2da81290a5d1dd63ab87749ebf15ac567483b8a96110c43288c910753d760b2836a9eb721947acc8c911753d5e07d81169eab22543d74307876e0fba17ec2fd0e160c1a0afc7cd02bb22e43f6410182be00140ae40ff820203fc38c436385aa0d8a778c7451de13d4e38887170a493d4601a814700f13d3e6f983f91bf93d3611d823905053d2e3b182590d013d1612a8f4484ff00cc13f845b015d3d26024823d00f13d1e37184dc9e8b1af41544f438096103403c4f4182f60c123fbc8b90fed004e02480129e7f08e402481e70449004e112801300f120c645b8830898b131403c4f3d8eba1a5c394876a9e77105c03c41778d8612520bac17502ee00a2780c4e90ec23c042b0843107dd3ce63ab82cf0e720d8478687769e6f3c4c2ec4f35919221e226cc7a11195134e269807109b13cce09481ca9e63126c20e84429de73bcc2b04f2f87d200a2796c49b0bb93cae06182aa9e5308141424f27825214a2790c7610b063c82792c2d506093c8e0e2829503853c7e2c281670eba3c7a790c1671e3f16d478ec4e90ab53c6e3ed88a90f893c663a387189e2f030c0e54f158eae1abc21087750dfa152a410c7611e011e963d288209e273bec43c4f118ec213a42d8842d0ab13c3e3b084e90b6210b42b04f0d9196204e45f88129e17126c2ec4f098826195a783c75710ca219c3d387a11176232c3b386590ee93c1612c83669e0719043a64f01885a13a42b048918cd6232c1a7c8bf11210d361a7807306993bfe39083430e9d3bf63ac84e10ada152a77dc8c9118d3be63d188d09def157c38b83689deb157c779c4ef09e200a2778c6bd044618fa777c7410f113bb60368073058d) (ReplayFast.packedGroup 6 0x1cc485b511d8e561daa453c7410d82229a88dc7332041446612a8286a22f095415551158e5a1c62889c2550d01444606680a4a21f0814182510d85aa434283bc2d520ee0d8a885c3410e9d44267ce8680a12b1cb484a4f598ece3d643bc5107a0ee3e8a882c7430e31430635d90c0a2071cb430d51018cca152a87fc68b0ecd43f616a8fa2a1f7081430e50f98e8618e239dc60d0e76408287bc2d506c943d61328366a1e721c43a750f180ee01cc2a250ef8e3a4212876c67f050d43ae0a58352a1d301b426e50e785aa0c02872c73f0f11438e102869b0c45438632e8766a1bf05c41b450dd884e42f286dc17121a9436634f8770a1af1b0c34050d5884e160c2af50d385aa1c62868c25f1f45433e2018237200f401c25550cd90da23443bc4f078e621c7478350cb91961e843b350c98b1a1dc2863c25906c543160fe8282a187138485b457b884e15ea860c3ed091521ee43d85daa17f0eec1e950bd8d4202b42334f079e0e152c32e86610ece3d643ba50bb8e4e408285bc7230ada3be4783854b119642da43dc87b10f21e8477d87670cb21dd285ccefb0a9642de3308774a16b19041ea8636900f21b42a647ab8f56201c32450b38d7a18da844c587211142c67048e0508e23482857c4fb1b0d42b6391908480b70f24417805aa1571a5c3b750a9910622aa853c8a31195429612f82aea1171a5c84550a38f4222b2850c14f0a89427e12c8fa29fcb3be47f2509d900a083284dc5630a95426611787aca0d341a473f50978ad6404c4455095840a0bfa849c8cb1f16222a848c5890c15423e11b822d115d3be67c587a11df1423608d87d70f3d422e394861aa1131a743b450878d823f02820c56720811e1e3608786a10b15d4841c6890ecd42067ad8766a077108481d8efca0ff1afc7e0507d8a6615942ec507b8b1a1a743b750718d3a16343b45041883e152a2bdc57b0ab140ee435884308f540c627090298842152a809c4ff10aa21a27fcc71f0a661d2a7fbc6890aea3e6a7e3c59f1f8713a42ac42758c36187c383872d04821a0413a82069f27092432b47818d7e1e02246c67709193dde72886271d953ce6436854a9117107c4454f27805640c278ac7611fed20ee3ac883a9e03090c1a84ef98eaa3fe2779c7611de53bde3b08fc291930dc480948c780963c0245fc7631ded22e62cc8f14916f0e2479c48b1889641c2457c60d1df122a63a38f26914f1d7c7c948a1807e40a244fc60d208122763af8fc6912b091c81d452d84ba14b2446c757118d222e3ac8f76821700b408546298c1a18a20fbc02f03ed07e601781f883eb00bc0fa43cb80620f2a1e4c03107910f3601883cc814300ac05040a38056028a04ec02b0139027e015809e814b00ac052411d807e0472090c03f0241047e01f811e823700fc08d410f805a043a059c03d016502d601e80b4817300f405c420f8082083a108c04104210836020820c842701041094111805a04420fdc02f03f50436016810c87bb010c1ee43df80860f7a1edc04307b50f8e02183e287c3010c1f047798eae1de2315c60d0c5520f645f883c90a722fc42947b191921ec2441c8c911052036464880c801f2254007482b912a20aa3fdc8950ff51eee44a87ba9113225444547c7912a1f1a426c895109920de44a883690ef22a44444829915220a2401c8a910051f6e45487da8f9f22a43e74835915220d2335c89f0cd521d644f889c90e322c4457480b9162202a42ac8b110a9207640e887690c72074438482f903a20ba427c81d10c520e640e884e904f207441c480790ea2232402c87510091ff643a87fc8f3b22e43ce47ff9172209a3f2c8b90fc91ece45b87fe8e07229c38147b191421c0a129c80704a5016e3d9805a8f571ec402d47a98f56016a3cfc7a900b5003e3cf800e8f3b1e740074867919622fc43385529f571d5c7d543618eb60d823b3c7550ecd1df63ab877c8a9f1d642a745538eb2154a2a5c7590a9515363ac854c8aa31d642a843bd80960ef27eec6951fb9411e3af9046a0bf12dc82f505b8d26416a782c7631e093fce3b18ff29ffb09547fe4fc18ebe3f027abc0351ead0c1e02583069ed71b0c7b54f7d8eba3df27bfc7611efd3c763b08f1c86c71d8c1b1427f81ca09fa112c04904490fbe02583ee8f0b1d7c3c247838ebe1e0a3c3c75f0f0d1e063af87808f131d7c3c44eef8ebe3bba2aec7610ab9156e3b0855a86d71d8c1b545618ec215822acc7610ab1157e3b0855e8edb1d743b640af806602ba08bc035022d081e01b820687a700e41e943658ec60d921b3c76306cd1dc63ae87708edf1d743b7476b8eba1daa3b4c75d0ed141be3aa906ea09f1a54827507984e209b4676409381261a0283bc26504c61c6483ac4eb09da00a2839c19703260224057507188fe179426a4ef98d5618aa422c7570d5e11ec3be8ef910890ef623e83bd07dd0e3616d838d1f4141be3ac875718b141b60258526a0d7107424d847a9fbb0b147ee50699d4a0ebc7084f278b563c9a832d06520cf165c2ca8c02a0cb30242cc8c46a0c710bc830c0c10131417e35a84230921417602380490671416e35a84b70de13f7635a84c30de122f67ee88bca0b3108477e50578d6a12fc24950558fc60562829c6b5097e1bc2421c89f108541462858718a09f00cc01b82bd04aa0a12826c2cb067a)) (q (ReplayFast.packedGroup 6 0x84604e91330219024602b805500b2101420083fd1bfa37d46f880911b1a084406f80e501d6346c66d8ddf00fa18c4241861708da376413780b50f8a1f6c3fc811d001607da318c4011bea08440728cdb01be346c0758ddf07fa37c41fb8df3076e10146fe83f1086e12e41f786250c6a376c400918503c218c2400c26f0c63185c6ec4211812236341fe8df107ee37cc1db804b080237d42028dfd001a015c02c83f11fa208fc122824b0492376c6ec8deb1bbe078418781ef086e115c66d826f0c62346c24283ef0c4a084440287df023d18c602a805900fa20041064483880a37f41fe8df107ee37cc1db83f10c2e37642008df500b20fbc8c986250c6a03940758ddb19b646246ef4091812237e41fe8df107e20fdc6f983b7080237d422983d281230fdc6f9804b07fa37c42008df5080a37f4006805507e20244183846d090a346c241843708ae12e466d8fd100fa09141248dd91bbe09bc8bf91730141120e1fb8df307fa37c41f881ee8123158c2008df507ee37cc1fe8df10a3e012c2028dfd0a62003402c86250c5e18d46ed84830c0a1b8c318809101ca03ac66d8ddf0c2e37648c4c1e104de1156107918703ed02461f883f71be60ff46f883b70072012c2008df5080a37f40068c911fa2135c1228249086e115c22484551bb2377c66d868103c209bc8c28d1b012209740938028a30b015402c807d041e20060509015100118c6260864f1fa1120e1fb8df3080a37f4318862f07fa37c428f87890096003424191851fa219443cc8dfea30b10046fa83f71be612142028dfd0c6a18bc8c2448387ee37cc2028dfd0c5e0fc42008df507fa37c431a804b001a120c06f918581d60ab2241cfd10ca2136a006c00d1bee0ff46f884011bea0fc403684051bfa0fdc6f983b7231e46742418485039200346fb83f71be610146fe91850c6a376c1fe8df10c2e37640f084011bea0fc4036918f2336114c6fc8143027e37ac6a982eb09f246228c2c00d1bee0ff46f883f71be60edc2008df5080a37f403983f1060e46141e9519d87de193426d519b8c9a13728ccc7d9232f1f3408651958a9245da8c9c3ef0c9a135a8c7c00d1bee0ff46f883f71be60edc2008df5080a37f402b805500b20fc41e98437096a115c30b83ef19b6376431286351bb607848c78d53027e051c6c68deb061e08444008805202a1f7c08d9191800a027a8c7c00d1bee0fdc6f984051bfa0fc41fe8df1076e0fbc31a8ddb03c210046fa84531bf2015c27c918905d637ac0a1918d9b1a462e078810d0f961f5c450518980ae01640fc91830221461e3d987f4a3071ff43e951818f6608428bac07d22e945ce80a87c2a27b354c02b8055086e115c66d807d021a44cc04f4831821644f408e400d80da0fc42a1800d230613546fa83f507f637cc6f881ef876e0f4a006c1451b1a05246a980f1029e37ac039805700aa10dc8c38df122e607bc6fa845719b600347a784851a3601f46dd88a0801b12dc236805700b20fc48c286571be6189430b8dd905d6042c3e587d110621fec1f1800d03f107be8b98423230e37c40a2805f00ce01cc1f88c9107ea100c6f98dfd0a16145428783b707da184c34c86570e321ad482f8681012207bc0148103038945ce8c38df1028a36340a48d5301e2053c6f5805700b20fc48b98df507ea100c6f98dfd060e18d430b8ddb1bb20c3c0f082eb023607e43fe87dea2e7461c6f88543028a01b41f8844909b646047a785150a1e0edc18391730d6218e414d81c8a30f150c036807307e20ffc1f983fb1bfa37cc6fa91852302136a8c2c3ed096e195a8c1c3f1230e46148c18df4a30b0fc41fa83fb230a37ca8c3c3f11bfa3d3c1ff918587d20f4c6f8518389ba46063718dfea2ff01f405a517d88da11642298cdb1be20fcc6f984851a3610dc8bdc07d00aa45d605a91750f8545e62fd8dfea2ef03dc0ad811d0fb61f9a8b9c3f11922136c26a86930d021b4c35883ef1e9d077e23683f5080237cc6fb850f1bf611d40ef8d1a9b7745d43ec41df99220fd46f984011bee0fc41db850b080637f418386310c261c6428b8d8d0c5e18d4025803900ae01648bb8dbb011e040c01481df04ba45cc153880501ba09243ef8079114205246a9517787ea37cc2008df70a1e145c0a981c4a2eb405404f517387e20fd42018df31bfa0c1c3128635041e376a8b8c42d0b6e1582797d075229a14940938f2ea2773e7489d516f825a12b407b916d8f8a1f6c08e4fd180723f428b4c763228a1d8c3ae916922d72aac1b78a18a2d31d8c3ae916786f20db45214087810e02ba8b2c42322c7162485e516189fe214c456515190e21d328a7d14f22a1457e51d837d1745457632c8f70a2b71ec445544ad810202d2253c4a700aa12b28acc1470609455e27c810ca2ab050c1a95153a29e2a148a8c3711481453e1be836f1769453683a8528913f1cdc3bb8885113d452e03a8352a29321c4466514783c207d28a2c37d06e20dec5065143807200cc23251418ef63c4c2ee513f8d76088431f513d8f9a1f6289dc6bb0d0144e612f8362a26f08c47e5513582160274899c7bb0fa1111620f8444a2631cc43bc512f82a63e8a896c223067144ae37e86610a9544a612c8f5ca24f2344462877b0ef2196437b8766a24b1cc47ac51238d761d0c1f68636a2430b2c810511f89c2) (ReplayFast.packedGroup 6 0x8f469583af1a593d5e09f8f5683cf079c1034f5d85c2098c7ae42458c46091430d51cf8d320f4431151cd8d420a228e5c1710b060da28bcc5330e6245e42ed51c98dc21b6434041cb808e01140e54f8782f23bcc0bc826506d53bce38b8f8684cb19fc13182651de543ce1c3888d068243cc46650b789c2166485b51c78e723dc28e2c423096e43028bdd17b1155470e2138558a38305142a251bf8f8e1fa28dec5690a663f9237ac8ab0e9d1bce37a866d0de546ee3b38f5b205141f643290289e6b3cd483e50a38ece428c3a551b991361b1a8dbc3d5092e122a441c883117546d646188750d8d3e1e2b084331f0d46ce1f687430a4946c620e8478a15f3b0c8578ee2a35f15b47c751ad8b3e3c728d5c78b0ed546a61c38f708af7167c2bd51a78b7a04a429351a58e9a226e438889aa3471d0c31b51a185b63d727c1c6871f05467e32686b10dd546760ed85430c11466e3598fc08e0719ac3815193a2923dc28c7c2cb0f61463671384f91c4946261698718a30b1c4417f5183840a1a6c1415151a2a223328bfcefb1ee145f616c8113060145ee77d8774a2f33c4c3ba514b82ca427a89ec6271dd143ee0b890d589d2435286ec69b21f541de3b19076a0173dec3634fef8ae61c8c3b34f779eee3fbc52f856914cd3fbe2b2857314e53dde5308a6b0ada29ea7b3c4230d8618ba3e4c8270f9111ae35e82a688c711ac338846288bf117c22886809e9f0b841318fa29bfb0fcc1da810d0c2a0f226f9c627041d37c60a1823d064e0d426ddc7d702351ebe066802b007e03c43d74d8d8ce619fc2334d1b85ee045a4d4c72d0c45124e41387e0891b123424944a78bae3b8a22ac22f008207842538454905f20bc3df499180ee452a41ccf771dc91f4e07284da8f7b046c005820c8c9f059c2ad46458b064372318c66d0cee119a317c6a12225185641787d48a1739f40c48d68894f00bc322900a88fb090414443e387f21eb219bc74702523d9c7d0432f8e8a1af4111863885f719c433f828284231a7c0f5c72b0ee1077e226845b0d01024619b8711065d023e078811a801b0fc40478ddf001a03ac6fa83f507f637cc6f883b707a610dc0478ddf001a03ac6fa83fb1be2038c66d80dd1a36077c8bd400d811e377c00683f103d637c41ff83f307f637f46f98df504921b9c7a180330422024426d847d22fa1a642344091842200340f58df107e637cc1ff8dfd011e377c1248f43006a354c00a83fb1bea02446fb83f10bf612d42f487bd07de37ec2858fef0af627044c88599135108460f58df107fe37f40478ddf07f637d437380911bee0fc48bc84dc83d7023c6ef800d0072129c6fa83f5080637cc6fe82491e8503b62f78544811f0fc40488df7011e37cc1fa8df5001a0f8a047c08f19b602446fb83f103d6143c07680e501b237d41fd8df1076e0f4c183844f03df1b0c24840ed801a023c66d80ed00661f4c7a141eb811e336c07686350c5e003401981eb0c9e3d0a0f5c2b101b20ab2043c0d9010d03b61f88dfd1e9e100c1ff8df51be2115c0f7408f812237dc00683f11922026c0768dd9006e08446a982fb1bfa3d3c20183ff009637d46f883b707a6186421b84530a2a142c38c81eb0c62346c30a8029011e0642318c05500fa36ec0488df700ae145c4508d8c85f703b46ec82fb0c2e37c217dc21107e637cc6a980911bee00341f885450f7a0bea081c1030e31185600c80df090a01e418386bd0432145431c448381e2043217dc0911bee015c28b918c842303b46ec80911bee003464882111be20ffc1f98dfd1be61454241811705f60bd482844838c2a03fa108c21101da376404d800d07e20ea46f582f7022e065401283d30c2e114c6fe84031be908460768dd9001a03f408b82f70c6103b641c826f01da08446a984830fa7092c318c3a91bd5120e01a800d07e201e40248ddb03c218c2108c83901da09bc0488df7001a0fc424181e10422376c024823f1fa237c43de8544890720e4076826f012237dc00683f1090607d41758deb049615143de8df10c623f423dec0911bee0fec27e8df50bde37e20fac05700aa01640fa87fd0fa61ef4899c10b000a0272318c05500b2011468d807d0c61120e084883901da09bc00683f12266120c6f983f507e637d46f88fd1008e011400e8d8d1a360f4c078913c8423015c02a800700160842241c26f012237dc02b917f0fa2120c086517f80b21fec0fb513380ae016411f824b1bb637ac0f082eb0222460c0fa48399bfa100c6fa84a7812237dc00683f107c745e42a240ed812237dc00683f101da37f47a7840307fe37d46f883b707c60f4a241c0f10a2e3632076c0ed1be20fec6fa80df1a3601f489980ed1be20fec6fa83f31be601bc0488df7001a0fc40f08ddb0c6a1514268865681db09bc02a805907e203b4003807d1a36037c6fa83f51be60edc1e9843703ee1fe43dc80a487c7132c2a240ed80de09bc02a805907e203b421b80a10f721efc3fc883903ee07846ed84830b86132c6fa83f503be129c6f986c50c6a195a076c3f107a60edc6f980ed07ea346c06f8df481db0fc41e983b71be60ecc037809b056202446fb800d00aa02c407685450bd213446fd84770cae18941f188350f8a02d2899c26f00aa016431848018ffa1ef2318c1f70ff21ee404e4483812237dc00683f10a89))) (q (q (ReplayFast.packedGroup 6 0x468612c91a0a2cb095434a8680a1bf12d48b24ef78afe437a2bdc4e90af5168e2be85a30ede19c477b51a5a34a1b22813c4cf204d49ae19f87350e993cbe2de8f2ea20f1d8c88348918eae2242865c6832195016e1f9805a814708a405142f9828e0be2879c73121e547be09991ee9fcb15947f2483b883e20ea7c9c4091f2545be07b916ea40303dc900521b81ee486a934c12d03a51ebe09687aea29f1d948a7509789c2425a8e3c6a7238d491e09a92468913032c244502b819640aa1eec3ff07b9495e098811ca3bb08a48ee48d78d2a235a8bac0c522e937ce1178df2a33b16ac8ce4ef98ada3be28cfc0e324ad451e11491469a37051c68d513f8d1e467a871c745227d423e39b908e915f1cdc45748a18256228244ec73f1139000601e8000880f1cb487143bd88120ef2183c407060d499e36180c3055d48fe3268798912318344488776a197432c8e3503585b248fa7f8c4291fe205a47d1444f86821d32142c62f089e0a127fac78b1e790f4609b903482d702b42138f1508d21a040b5816f07a23fd288cc2bd223149961b88c2ea4c7075c0ea8078a39f1cb41028f63239e096c12b802905b2044c1825261884e160c2ae4637876e18da92fc5990a9d49762c6832ca4b71d1431f5259883215127ffc2471ffd495e120827b058d49561208206a4a7228c4078314a4a3100406b879ea2071d0c31e482fa206081a038c07700e21adc16342a18b7a149a029c05900a6029441783ca80130f6c00480b4812709841508092a49f1ad4377867109214936361848ea2af03cc09b9156a4971a5437752498cf219fc24a4f938a3e0fb47c9524785d60442922c01d07a5041607281049e77092479d5243812e0254340524181d213727c9c6e71f2548fe16b8028a47b037c26a523b8d6a108c3498680a4731a2420f856f088148de39f9046a1a71d8c86947838d820e6c3c1523585ae0b647ce520d8b1a07aa156c4ad01ee4832152c2ad0cf20a92447c60d0d4a223a919cb0b1de22eb2196c697065948c634982490dce3f442304fc38b6a3f0a917c15b0fc61f2a047c0f1011d48b61fd83b508de0f6a241c12b0905217e7e5885f0a7d48ae1e983b70772122a914d0152405489e347861c820b115c0574103820a040a04fc07d018a027a84ed09d0fbd48962e385490b35488e0f0820ca44300c41fd8fcaa2df0204063812d22de45dc2c99200a43f102c03c521d8bae074a244c0810911486e01580d5025a00fc907d20f0f3d4866193835282bb057404f5217881e115c1e952159f961fc40e952138d8a134a908c43707a536ee0858dbb0f950a2e2f9814d0a890a0614086730515483e3eb811c87bf124c1ef520d9e36046a070c14d01c147ce0a791f2a4170634143520980fa02ca88ac2d322290ede1db840707a5481e22b84d4a40b1f8c0ad520380fe027a8fbc13323ed48060969037023947fe1258078811f04ac8cc808ea3fb01f406280b4a3f71a3c37651f9829e0d4a8fbc0f123dd47d61da83daa3e7092c1aa43e380860f8a008c011002e01e2899d015226541fe21f809ea05b01b4038854480b7010c1da805a9e8f105c2fa8f4685f3045c17982f90e31023635d86388117022c0468680a05711d405a41e78472079a244c47101690f761da862707b9038601980e100f1120624084890d012006361848a8b7716ec83f47b790021edc81685730aea2f0a400d02b0f6d028e0518801228d406e0e9901b0a7940d608690350a7907e611481e103f147c612582430c39462e095918aa3df074c0af810c9e7703ac79d51ed810202ca8f5c0c722dd41f6270907ca3d33bec3bc51e78876034405251e580c6017c2a251e385d204d408551e18256023a8efc4150a8947761769146a3b700dc0198288a3b303348ebc07f013947560a48544a2b30d348ac8352a013078480451d3a2921dda899c7cd226547460a7840b0a8945563ee811ca1bb01bc03683549eab01d403b8354995f04c408e88590a7926f60628fca936f033403f809d02bb05740e9492b86822a4a48cc12d0239236680a809c91af0b0c12586ec9043103c072845709b91d268538f708c33039426a4613857a1bb228fc4170dce0f9e07584da865b1ca43b8410f8d4e1cc47b8404f8e5a4372000c03f0002345a026cf550a79000e34d861a80030cb40218d370a2e34fc46c8d13000234cc396861307ce351a000c8d91a261d240218d370a2e34fc28f8d45065a010469384fb11ae000448c8619008e17342e58d211a7a050407480791e9208e469682eb1a45000627d8d4500060004026804f05ca1cac08789bd0fa21f54415884f079214f421b85750b8617342e58d431a4234f42c780e909aa05fc41048d98c6a0cb23a4c0431a6e145c69f851f1a8a0cb420484071a7a34cc2e5861909f6344c31ac72d1ead1866001804d009e14f41e6882b10bd0f9e19680411a4e37c46968749136e24ac27d82eb1a661864691432d808634dc28b91551a42050469f80411a4e010c69b8047065a474c31a8d4707ce068c69891d121d634b41d187491a56236465751d38082349c0218d37190614740d181ed1a6208948e8c23b047a34ac1d18d2c865b010469380431a6e320c196851ca2ab010c69b8c8322aa147628e85230e3145560208d2723a20cb48e991551a59474e1d783a51a560a4c69851d18476) (ReplayFast.packedGroup 6 0x441c30e816d040241d29abc255256524ae1a1892aa6ab164c81853178c82448a360c73f0b7e1b0498b500d8e3e215443887530e9e190437e900d0c354d4e1409351831a0bf2885c73522154d3e7aa90a0a69b4d342b8856b17214d365b3856516c94d262998534a60b15fc98251638992458a2d7c5af0afe4d248d6534b85a642529a4c1670b5d4cf60a38116a67705c48865163884e458a541c60d0d5a108433545af95060dc42d753398c9a0cba88dc60d22354bbe99d84fe935308144d492ef221d16be99c933d0b5d4d16326804e8b5f16bc3c78a83268a0dec55653458b5e1e3c541934506fa29129a2c97712e6473a99ed33d26714d0602590750a3a041a99ec5af15061e3c954933d04b20af47d95339a68a16bc3c793391f6e2dc299cc5af0f1e4d1499c8fb717354ce654187230b5e1e3c9a086890ece22ec7d7934511164aec2c8815326714d0e02786e5015514d629a9342a68b16bc3c7934515064a8c9a0872306f64cf457a8aad15322b7455d86950e6a1a243b388c1117621c47d7874d0e9e222c95d86410a6216440a9909f0e163d4c9a3c3b70c354d1654185af0f1e4d0439192a9176e2dc458586890ece2304438844f06fa19040278a44a68714dc90a53418aee15b45ec45af95061d942d7533f85b21c6242fc40510bd0b6616b82d8a56b16b495a49b7827626da72cd2ff1cb14a862b692a0a67b0dec1be8a1aa67719041e1861aa673076497cc39525f144a616d838b22514ad625a92b4a66f0e3c94653358c06064c298930ca6674aa456e53318092012c31f52bd8d4a4af2997c2551d1d4cb68e78be6a5b3138496c532b883e110a994c0c309194bfe97f8e628c571a9432187330c554c9e0278a9ca25b0f0c89653258d36187a991c57f02e246b2223c0310056111a990c0b5203f407c0e9415d80fe03340ae531f87460ebc6fc531d81e6042a552c04f1549057e0af81d2a63700b40188504a633190c399874c962b190c58a531787361e2298ac49708814c4e130825d00514c462168f808b5f16bc3c9530f872a3a7a986c1090a054c2e1ca8f68a5ff0e946f3455b82c2156a541ca830b164c2a97ec00f0fb94b7e95d8153072a4bea8c1c255057a460a0a8c349022a04940a84a839f5216bc96f92fd26162a0c97f530b8b5e4c0e7d492df25fa4bfc2d78fa925be4bf41b78a890f260af4981530998e24b7445652ff86da4bfa983c4e90e314c160b391ac888b076430144138ad61112055c72d080e013c102910f212a47c4209828101563d42541c79104220dbc54153039f5216bc96f92fd06de2a24980c25523054bfe57b879115e14bf65dc879117654bee2d592f98252071297bc2df0051226e44d8f828c7b1d1431e52dd8e3e4b72976c6a925d94bd6361842d0d014bce1ca8338a5e3054c2ae4ed58d3a4832683ced50876341a977c3c302121412976c49d0d8d4bae2b1832ca5d309547d952e786de2c2a972c23d05494b8e35e90f8a5c33bb4958486f90de4aea96fc5af0d8a4a743c946318b1202b46b88630a5bb18343999292a4fb162493e52db8c82013a938c2d724e116be2d790e58d820e6c87240fd81fa045a437c75b10d221bc81088190cce0d8295dc56b25753a3e8e792b29ae3077408a92c09adf3a3c6b78d70a5b310842a846318d4219e431891cd23b6080c262527184ae49c296bc6710cfe0a2296ac3bb259d0a1612a92b30d420954203820505094ace34d840725664b3a969c03700660a02966c6c1072f0e5c777461d93524b3430e52d1880e013c88a83bb25994b3e203804f259b104c1e952cb86de29ca887c72d221d4b261d6839f1bf1448639a9120a58f1d0c82252c581c602ba961c1fd05113a3e6b884f909fa3a3a6b7cd6b09ee35ba960c589015a065a7dec6a91f794afe037806d06a54af632186c8a51f4a3c579833d16b54a3e1a0928e84cb09947798fa2a577138495d4fa784b23e9a95dc41f0aa14ae603e809d22e647f272bce57075a37aa95bc80d11554ad62118f80a5670ee434052b1848e0d4a957cfb706994ab61008028a5570ee41e952a9871e44e2951d2a315ea0cf45ae52a780960fac01452a58cee1582896c49708c511ae111846a9d3f1d148964d719d3e35c427d8e90a5470d0c1a08a98a54313842a8440d808e01140e44245876e186c2068244a53f03ac163529d8b160cb2319c1e70c661872802c0492009091612286570c354a6e12f929982ca0d9a854c7330d4a190c31590a90e994a5e2318467007210a294ac14306a94a4e3ac84e111454a46227874d251f0d0c54b4fb18b5e3ec244dc89b0e950c0e1a98302a51b16b406181c6a517188c12282069f031b0c7c05289870e471a943c6950de14a16710827319f946163829184a18b095c86241f185a607f40f85281a5024a0e1c28383166d4a065c7838715f902f605e848ca4ff16a4843527d815a07640ca41f184ba08740f84f898e621ce459942d98e2e0b647c48560a4f7169493cc57f09e1156e34a8589099202b47b1846703fa10a2278c4ef02ea156c2ae84f1086600a2277c4ef0862156293bc427015a1a84234444f8e6a113a93ac03700d200d4033835305f949ce8ac82fea4e307f40f8526f8e8a04a41f690c10a5e438c2768f9ca4db0594265c2d5213d131626584c4a2a345440874fe38d7a0cbc11186411fc5)) (q (ReplayFast.packedGroup 6 0x2a8c1aec69b1351024e1df8f3d06de0e341df89e5149615ac1b683850e621dcc38f879901260d74491891f152624ac16784b310de2b7c0ab81551242197c7da4921859e13841c287310eae1c7c7b888cd26c220448108537062e183c30892fc86bb1dcc3cc8691149627943ae872b06ba1a8c35586af0ee61e641469357051a29dc3a1892086bb15ac27083850e623dc446688cb10aa21c47c591e925760d7425987730f320a3438f8bdb0e2224840278641247e113c5a2492194ae29dc35a863681270e343b9879906de0efc52589e50ad60db41c287310126248449290951ee2232c7c591e92576222c560835d0b2212cc7e08adea12b1aac99c8ade9f83448c371926e97b726a452b8b1314ed024e14687730f320b4c52589e5070a1cc45ed86ab01263cce11183951f41024e0498a7697b715ac7b888cb1f1647a495d888b02a616440498a5701862f461ca8f329627193489146378c9a18dc30d4a4b9e7a0db456a87730f320dbc1948a6a93cb3cf41468bd106da2ad41c287730f32279458982cf09662f6c1b7934514953ed63a18fc093cb0a341b68ab50ee61e641b78a4b01270b4c3958092877f0e3414687b70b1e447c38f828d0e621dcc3ca8cbd070a3acc65d87571816207c1b883bf1ee2043c3518c61072a27921dfc4e1119a232c810835d21c10e367da86c1174a0efc84a876b0e560e3284ac69f06de29f21dfc36f14fa0e343cc83298eba0a1615e86b70509024e84a86910eba0e5415e86b72226095488b82a70126030c1948435077e1c6287dc2d3261540ee436888a9f6b1b0481d8ba4994f302c9bb49e5a2ca0af417d8e7d04060ea41d68ea321d6383a4f1cd851dc213ec760481fa702457a2c0c5811f850a3692e828c8a6b1a742c687710e16452a146c28d21f64dd2146c9e3051a4df45a48387051a278c5a4892b0d821e541a68a15015a33e401593751f6a0ac49be87311946329438f8ca713ca311c57284e105964da48c79253103e22ac1d89291019a14d2653c9e3142a4df4398828d12561b043ca834d194e0dec56a90b71ece2b025a4ca9306f62d229bec9e30d822b9c1bd8c66a6eb278c9ba937795460dec5d1537593c6302a8f4c599206114d6117853493c74aa44f1517f8d5e3dc2880d0211f1644027e0c4e106821cc43ab871f2526494c45682091f82113a7e1c4271f85278e76a89e312c2257c5d1837d239e28ea4f1c3711daa4e0476a89e313ce473a88fc371188d40ee1b88c669f731a1c7b74fa5a3d222aa7a1c423096e3e0262fc7452089265e0b88fa491f345fc45d428d9e420a32292c79920f512e626c9028851b497414644b38eee4b74465438d86da2b9a146cfb70d820a341c68395096612e45d1838518cd12e6146838d072a12cc25c838506f62a8a25cc38d0d822e941ba8ae689671b043ca871f195612cc6238ba315ca319c1668731021e4a4c46544b386e24dda1c6cfb702520b4c14686c10e3e0e341c08fa11ed2082419d90a909663a7c5ce44b387020e144cb438d85a60a3438f838d0a4a1b043ca85bd08460b4c3a383950d863e0482e8cad1f423da431784b3097208f41a4807906fa23e2292c6c10a4a447a4cbce9f18bd1496169828d0e3e0dc41c6c129072a3e847b48e9f04120cec8548c5c851b0a341c68c6106f62b821c6c28d0d82265c292838d00921d8c34986b71f4a097c10e81731f71149629284230d82302c88f45259e861492605c37106da2b92292c6c1223e1a4c3ca839518160dc42924c0b8d6e4e0415e8ffd04aa1bc423580b126fa125c1c28c671892302c62f86ad2075285650a8ae506f229ea50ac37b06fa28528a1c7c1016d0a368a1828d1f6e2e7a7ddc6b71f750a363609143051a108c7db911f97222e9488f92318b322dda146c6c1132e450c3ca812905a61d1c1ca8fa11ed2417410b83492552447c2c893750519447e5c88ba3223e2e92292d06518cd0a3635b86930dd61bc492c82c1051a14949185143a2860dc463040a180fa031405053898d6e45929c3c4110a894e16384852ea70714a429384eb07dd4dd626384cd0a8a41b403c5313815a06528a1d37327013d0e25b89e98b7a3e024cbc693007200cc9ba8996938b14a4293871309da13ac0259312932f27a44f189c5132e1cc485b45258d26450c3758f431fa21494232871308bd4e061b8937f86de29ea9beccad0d010e5e2dc8396a6f716fc3c24f958e7e3e52823caa322422c023c1c73f0f053f0632090449deb05c477a47418b663f021ccc7410732411a64fcc9f26d14de632686eea6ef0dec7db8aa2a4c3059c9305313a6261a028b0c71f22c2442a9bac4b7084611929b9c2bd25d14dc625b842321793bbe1cc85bf1ddd43862708f8b0f424aec2a890e117bd36ee078812b1b7547c68f89158a6df0f0c203536d840e0b7419c5369a6d2442a79ac4a10b263cd49aa536b86de284a9b4c8ab231f1cd48c753678eb60b3c39a915b22154d562b29354a6cb0b4c08a83490601444e34f9112a6c705540ab936090cb15c4432536189c21c7c1c182cf0e6a442c45688ab10a64a4c406931b0a06183c3088315062e01049b052fda5fa04729b0c79d0256403a44dc6a50c861ccc44d535f8e521a5c311535d8b7e1e22437c4e110dd219624d859310ca222a9adc039006e188a956d2ad0c394d6686982d509d6) (ReplayFast.packedGroup 6 0x1adc3094fc991a61e944668871119e21d41c487351f920d041b78a7325664c0402782b1057a19041d88c510ea2175c35386cca5670db456d4fc99e422334438836f09d21d842da81671e1e158433f867727661dcc2e187950612299c5fc83412566165c7e452f584aa1a6c97a53b38a661c7c885539986124e62247c6b5091d4ec625086caa75f128c34286caa75b1a9c36353ab89422fa2796c5971e5946c624d91b0a6f31ac49bc4b49915a22ac3d08efb1691442635a9108a753473c5e6431b808200fc18d53a78c824b8a9d2c56b19764a4a9d1c20b0f39205639a871f10294746395876c916f16f48d948a58e4249aa40ac2cf0eb615942ca84e123a115661c482cf0eb60d8445b8559102a197c45251a38eba468a1b3c1af06cd4dd61048f9689734dd42cc84b8a74315ac4df539f808e048c81350b58d6242d29cec69f22394e3e361938ea73703dc7468ea5037e34b448c8f1b9e3647b29ccc34d06823a320fbc1e103ed4e5e20287aca72b0d0418b53938cfe0aa29c8c59520814e3e06182a8a0a7058401447fd8d221e4482941f78ffa07da496c04f12594e362998092a717165c785537d87da14ba9bbc597094217629bac6af0b321df29b0c25505514d5e33886770dd94d4e17b81968c771ac431d534d8b12132430353479eae070a99ac163017e071a786c161024e0712570d335032a125c78642d18c220b443d8474195c21d0299dc68f103f1cb440f465b89c2196a8d1c6c32225459635e91a29de7006499d4ac18d623bca32dc56d0cb523e610293528cb7459432d865f11f21d9a0b5cac102d54c4e2c19312a68b1a0c3b3533b80be045a97ec2471ea1432634e90c88aa33e2c27085510cca4a4a97bc3e907814ab60238045038118ce3828632a16b1a3c32690b4a20b15142954f0d8136110a2afc4e9220915661c482cf0ab2157c2c881531e1a1de285ad3470c7511e620e86c7216a11e2491c6910e52248a185c8c31182221c4389319061618aa948c12324b149de8c786f49de71a3c779526f882e1352865c6a7219548ae0b38f0ea3a33fb487088cd0cbe40828c4c54906c13c367868360a2cb1d544519021119623045a446298c8618a28aec731112544063959076a1c31d643ba88cd2202232a840d02110d2152a82ccf810cfe0aaa7acc4bd00f13bce32686ec981719e41434c098b06470a5edc68f0c3510c638b8283086215825a4d15d0ecd05be0b784330ac12b0633c8fb28c5b1aac3164393a10241621b3c52923a214ba146c58324ed024e605809322ca2f6c870922b125645943ca834d18160e4c049828d0e3e05c48c48f0f16921cd41b384d31d3a2b041bd8ae797be302424e8c6095832b0455a436784b20d9c1c082e31e9e1d8434a91db15ce0dec4f38fc11f752b9e4928ab515ca2b9c77986890aee3d62915c3931816024c16d918982e2427a8b2c39318160964049817107220d9a8afc25525e9302e0498f1f21c2302c9bb514b8e8e13a409485b50a5144be2bb90829817024c78f90e118150b7606491ec83ff1a7c0ff428385ba4bda0ffc1ff0f3216143b741ff8d3e1d8412a86b7057a444c81282830d3e1d8439481ff0e320b7c7e0511f8d36095435b82bd0de21bb414386530c314386146839301261d840b38f7f0cfe19dc959509590e2424e96d844ea08f158c7ecc1671f093f3e06381d29f8319fc218843323b600a278bc58504212b8633b8f1695832b8424e8ac09f4f16e4843455d885a16dc2ae4f858b6a3c7256fc38f1d19207e9ad92ac8f0b1e1456f87888727024c40f8f8507262f6e2c28bdb0e160efa7c2c81f01264cec50a4f598b223d6278bc4e90b6615821c9c81f012605c4274873f0b66158433b839297b716145ed8709077d2f6e0b885851f4619fc2af4b7781860fb40bb4b67806e00d41824b458e56462240fc81f1e3e024a56fc6b30f352a4e18b81190a51024e04981651fb2024a53bc6ab1121295e849877892432314841491f8126247c360892114fa292e0b28fa692471ac431b492186f22b9a48fd2a901250efe3b68fcf0ee10e362708759118222ec8108faf059244bc95d4093877e247c049892114760efc1468b91071a292c551834314ae1a9c35586af12462e7a52bc69f16ce138439887570e3e3dc44af88cd0b3221c45bb874d0e9e1ca432085310c36448c1db8b9d234e18348234a4b8d3e1d7414687310ee61cac3b5879914961a8c9ab4a4b96ce257c2c8859916ee279635a92cf080e013c1e786e3245524861df8921123f1ca41df828d01262d9c5c8838d0e621dcc4f28799173e1db4353891e93cb024c1c6838716020efc1468b6717221cc43488771123e1aac3578b9d1f5a2dda48fc38716020e04094895f0b2216645bb80c3123e05fc0e4495f9f0a222a490c09312420de45514921877e0e3404989e50d221d745c8828d269a1cac4af87311ee2232c7c591e916ee233443888cf107e0a345b3841f0d1a1c7c4908b011626113c5ce86411122186c13583c3082527963b989a98f323cf24afc6ab0d5e248e5ce8b1316ed248635a895f12c21d1c88a863709d613b45ce861d112208041269108877f024c5c884e1051a2d9c9a6838d0e621dcc3ab871f0b1e1e545d18cbb0d121d9c460902105920efa48fc381070e2c040948f16877f2e8c344876711822154270881f06f6)))) (q (q (q (ReplayFast.packedGroup 6 0x199a1e7c55902aa198c33385590f2614dc1c183410e3e055439a82cf0eb60c241b884e118ee306c1b6836f0d5210842c48af715122fbc4378685093a0d7c38192cf080e328c65a83cf257e135a331c55902aa198c333c37118b1198e2ac87930e3e13840ec85ab07060b3c302853122164d9c4568667197632fc40991888ab315640aa866306da0dbc360879911de16141df872b0edd156633181550b5e156448245a38a4e10249c145598b46162c2ac490582aa16bc331876d86da0dbc477857d0ede1db4395c69f0e56286a331c34102aa0c242a38551123e0d9e2d7858b06cd14de29b86630f3616ec331809306de0dc42a8853702aa3164544876125e9198e33188158afe3c42331c6630a6e0dc40aa85af0b763162331c1550b5e16ec270871f0cc6158c1b881550b5e14dc63b836f0b1207642d68a8917de107c342836d15ee101c02783c30c82458422785311166182441f93148cc705542d785bb06e205542d7853706821c7c39a82cf06120dbc54490df17de4e942b588ad1d464edc227453782aa14dc049836f0aa20db433188150b0a16ec477ca75273a2b7240ac5370ac1198e2b08f110ab1158636087988aa34ecc456853306821c7c39a82cf0aca4d8c2a845378a6e10b42be8fc68a6f162c29b81550b5e15663b7876d0d3e1cac1b6936a8a6f162c0aa85af06820c241b3cf7d0ede1db434f872b069a3a8c2b5836d06de283a18dc15315c105560aa929d0635055629b871f06ce05547f6859107121cd47b886a30cbe1ddc1678093102a14cc2ac856106824ecc9b388ab09be20341b78317062a0464104866310c31d0c9be466394da030c31bc255057a0aa22b0c537012620541b3831b0712055408787730f320db42b0939d15ad15660aa8537012620541b3831b07121cd47b886af0d461ddc0878bff17fa0db43488743157e1cac76a86368a6f0c6c1c4873502aa3dc435187771fda043c29b85590cc61a443c8858b0edd198e2c88c33136626c4061874307da448c31f848d092a105c11f821f098210bc03c85431e5d15861b3838902aa043c1b78a6e8ab314dc1b3838902aa1ddc7f6810f0ab215845898c288ac316545898c1e8ab330842ca8c2a8a6f0c6c2ac858b0712055408787351ee21abc18d85590a6e2fd22acc36702aa3fb41c487351ee21abc5f8859517e50d9e78f831b86e20d9c18d871f07121cd40aa8f710d5e1a8c32f8777021e0b3c3ad83410ac2198c2ac92cb09c2494c1b782091f2e29fa331c389059e1d6c6288c6b09c24dd49294559859e0e240aa810f0eee1cd47b8865f0d5e0c6c1b3871f0ac2156425f83410cc6216e34a82bd26f1198e1c482cf0eb631342708255057a494c104938e8ac3300c6078fb5182915661c48155021e3fb43bb831b06ce024c832879d102a2c4c626436786e20d9c2bf831b0e3e05547f6859107121cd47b886af0cbe198c0878773059e1e5404993b30a6622b49b3881309be0d841b781530ac210b42138c15223e296a1b3c31b06da0d0438f81551fda16441c487351ee21abc3318777021e1564338842d084e303c60a8bbf158a0d9c42d836f14b5216e4d189a50c230af4862927886cf16443b98795012615c478e84e90e863a8c1b38eb28ab34bc42ac431b86e2184418d81551fda216c1b893810b2a4b2a42dc3890e6a05547b886af06e248ac5fc479d98c21654628431b86360dc4308c1551fda0e2439a8f710d5e1ddc0878591186e30f45fc84bf07da4ca218dc37107121cd40aa8f710d5e3fb4087831b185e1654612431b8ec230f45fc81f78d2a457a0abc2bd24950556466815510e2055c9d9929d0125055e0aa929d02aa184486488cd10220e24167873506820c54104831711960dbc0fb831b1f1621c43b983bf0ac6161452f88ef14c2291c9c88595083e153c37c84e709ca055c227910b0c8204c408e92e30fb24e8c531461186de07dc0aa872b06da284229bc6910f221dba0fbc1550d3e1dcc0fb8211223a162c3cc804f0dca4c020fbc1550d3e232c7c581f70e361be438f872121921dc455885850b162b249c88aca83ef2334438844f0c8220441c482cf0e6a0d0418a853706120d340aa869f0ee61ca479e832d24ba186c2c583b70f320db40fb8641041218ec1c48acb159a16543138e831d2a095435b82bd037e0aa2307c36d159114de29b88cd10e20554196858b06da2b249d98ad48a6f3c7c0aa41f7a766024a0aac3711f920b3c39a8389119a204418d88cb102621c41a0836f062e04640fb82e510b61c7c949844f2216199c30786110c8214dc1b0815702aa04743ec879d125a241242dc3410e6a0c244dd89bf14ce424c38d8205009e473c203869b0c824b3c1db8751077614c4295871123e246120fbc8cd10220e24167873506820c541048fc910e207dc38f84b306da113c9d38ae883ef216c0fb8ad090b73f2446688710b2a20549cc836f14ce424c4df89bb11963e2c37c9041275107de46688711022202c1c48735059e0cfc390837324d60c5c18a874f080a08bc098853d10c2216c3e6848303ee0bba9ccc7730b861e547e48595119a20441c48735059e0c241a6939906820c5c75281b7035637146f781d127353f2646688711f920dbc5398c250e3e0db422792db15b53f267e49305012630ba9dbc641009e0d329dacea31d3a17546f746138d2a) (ReplayFast.packedGroup 6 0x25944b4849102c23e7210ac1750d822eb43578b79018616f4351896512d21d1c1ca812903920c641f28215092219fc21782ab1986453210ac6c1175a1abc5bc896912ca030c0ba81290b7a0e540e4831907ca1d1c0f686a309860ef403c871b029a0aac37089c482eb07b40a986c1175a1abc5bc80c30b7a417c5b486a30cc225944b482bf0a4612fc5ce871b271e0aac10a838102ea2e4c2ca85670a9e3e2c10b88cb111a2c0a0bac0c30b7a10b40ba83e902ed1c6e3608bad0d5e2de406185bd12ca25a4130825d24920fa482941ed8d822eb43578b79018616f43518bd1160607b41138523092e12fc5fa8b9c8a470afc0618491249e19fc11f938e83db1b045d686af16f216f4061896912ca417c5b481ed03860c641f2852303ae01e2291c0c30b7a070c3608bad17a22c0c39c83871e1e2e4c0ed8b9d0b2a295c5c343198b7a0a842468415029a130c03c41ed8d822eb43578b79018616f44b28969024607b424684c31eb107b6093812302321b045d686af16f216f40618bd116061ce44b489650d460e1c1f2852300f21244160867b0cfe3e74927938f0c8208240f6851d0e362ea41a0844f256e0c62296c52d20020aaa291c5170d822eb43578b7907ca148c0948b030246030c351896512d2125c25f84c3173a01e411382bf17ea06bc29682ab04c23cba5fac6c1175a1ce43578b79018616f482f8b690cc219644b389631e1e2e4c2ca8567070e1de446788cb11a220fc7c587a3125a1104820854f0bba1764066807f07fa139c09d90550f3d2f0637786f30d221e525a2c22920112bc63ed88030f792b5e73c8d6909f639aa55dce011c1613ec6ac4a93871a2b4a504c3a71d19263607182c6901f1a4c37786ed09921e52404c4e109fd1606320861e871b1c7c184834d068221bc2c089351012024c6528ca30a664ecc1c69369116a0dec26f84e10f462ee45048a0b18b2436c0b8836917de3c3c13285631836164478548098b0224d438f8309069a0d044378735194a328c1c682cb06f60de45dc8a0914162a2412c8ef718b21384949912126d2463c40788690a6220244c68bef0b123d8c75181f309f20bba4c6d2bb1116054c2c8909f1e0a1c4438b8381152524d62d78794871b160457b8935126621bc556871f06120d341a08735131a024c2d78ef719462b741be856d14363a8c12c858915760e34477498d8b022bdc4378aad0ec624d449993b3115a3e2c3d0837d21de3fbc50d8abb0d0609648e58af124762b749aa8ac68b0321bc2c08fa9155916064c685811e7a1e6404993b3115a14cc165886f065a16147d48b9b10ca4b745c08b13175926362d78f3c8b030c241a68b450b02024c2d78ad70b161ec41bc8a528b030b2c38f834110de1cd42e193b3115a3e2c2c08b71131a263c3338bd925264b749aa8ca317ca2fd45e04581a76622b42e182cb0e3e0d0439a869d0b1a1dbc3cc8c2b0aca0de42c08c289857170c34e876f0f3232841bc92931f8630a69b98a7497eb2c4c3cc4b4590de2ab455d8933126a199c34e907b0b1a2b5c56e8799012613849d985650a66458445683c31f164d545638ae9884612dc2304ad78b5e3df2333c6670b0a3bd2007c00f0fd2056253fc25f21ad2486436892094df0ff420092388c733db40f3863894db162c3cc486f86e221ba531c7631f7529863ae8b4493ab1a3c9bc455f8ec2157a316c7370c59241639f937a91df1c8c89748bf8eba444a459c5b72621199e2c281711f461c2c33388be90df055448288b3020e0554477939d10dd24b620f8567088522ce0838155125a21bc0838155065222ca496c155020e1e64477858b042221ba48fc6930dd924160838c4291df041c0aa88b386de29a2437c36d15a520c63a189229027105426a47b18d3e1dba3c7c58b215513c6299871f114613c23b6c69726b505ae96987610b0605aa395c4f71af51c0e06181768ccf19c43b846118ae22fba29bc6a50c8614da2efc55910d116a604091768ab31a5c39485330e3e215443884ee8aa30f0c320908a86cf1e3c1b34537a3723fe2278c7b1115a2144277d2ef1ff1138e09584ee820f1b0408343cf82ce070a1b3c5a92335041e1e783830682055439a82cf06ce024c9d9855111560db41b8836f101a0c5c18a81190412138c57b8a091416316454492710d2a13a42da81671efe0b647e08113020d13be078883089c73c7c1e786910eba0b3c39a838306820d9c04993b31156203418b88b50f4622b4429836f06da1544299871f02aa2b7453a920d03d62f642b184ef09c614dc24d84f1180914de53a8add0bc224640e787d90f9a042c9b7850689e3275c4ea86b5265d13be9b784fe86cf05541e7834106120db41b8836f06ce2bdc5048a0b15121a542778c590b4a1842277c3cf02aa0b3c38f804f0c821934984844e86cf16bc1b3876c879f14dc2ac83cf09de024c3cd85332766154445a87a31f4e0dbc1b8879b2566300c62889d313a229cc25090870b2217648e787b689df05542d7927f079f156429b8155079e13c40498533276622cc45a837106de21d43d18c7718362a2425085df0b2213bc2b185830bc22fbc1d686638d0a3ef22efc5df0bb207342b88bef02ce4c4a278c3cf0afe0f3c2ac815506e20dbc54485a509df0db457b8a0b141213bc278825703fa3d8c96743cf8ab205541e780930aa2)) (q (ReplayFast.packedGroup 6 0xcc40d7833493c31afc24a48af870e3edc5aa455f911a1ddc7d58b5518d23eb460941ef884607ba219c8c70abe3dfc2198430910b1ddc44288ae93bf1cb43b084e90b661cfc99f48b78e6e1df2110c22124b50b861708c45175a3c7c631474989c242ea170cc2d05c21b046328599180e16445d68c630eba27844ef874918b61d0c5bb83ed0d7622dc338867f0c7e13b410f913a8e933ea45d082e10d8231942cc8c0717ba40045a38bad18c6183435587490e4e2b8c79e879923060dbc53c47499f522e8416784e10d8231941c2875b0e9140064f089df01292f763608c650b32301c2c889e113be1cdc39c8c5b168e0fb487186bb116e41d4060c42f01821252170cbad18c60b844368c2d11162f747d48ba106da400282ac6890ade4caa5fac389238d0b861708bad18c50b8636082e10f323ea45d0836d06de2b8c9ce8a7886d70ac433142e1975a318c1b5869511a23ea45d0836d15c6447478b878b188a31941c282e10eee166462d8b13180d2eb67d48bf486d729e47d4836f17410b867d48ba1070a2eb2131c2e104c60daa829c6c10f29402646587272525400676a8ae292d310944b44fed847a45627e4c72d077d2eb67d58fdb111a2eb22a6c54f0a9a198437e877c9f87108492f4fc1a19a153a7dec761260d3eee362879886071cb40348037006a019c18140ab8d3602aa7dacb57020e2ec25a2c041168932be07b8cae9f4f1e6c2dd4f978d2a4462376c6eb0dda03ac26a4f619772041c5af48c7a2963d8420588c69efb2c840aa8b749ec72e647adc15516812c0e1ca8b029eb30e1c8e9844e9e6f165c5ba4b2f970a05545974f2fa5522e0a552c87515493c2e1b88b749dfb3bf42fd85fd1c213bf676f85ff1c0d3bde5bf815516513bd67d790b89d3f2d5c0aa8bb09d2b4d54741c4d912c9255e4ab895b012a2dca6c6c15307024a326bdc387111922de2de88b699770e1c3bb8174994b15b477e886d224d218643092912245328e26490908ab702b4264927d0b1236342ad4ca18e121c142d5852e986716b42464c2b8b323eaa4f4c42313d130a61b88b96981316d46044bf586e22e825d6cc07168e3eb462d4bab8e7212e25d4c6a70ef52e76270856d23751e061b88bb68b8317043c04789973a1e225d3c5af0f352e760b392a49727054c5bc4b878d063fba45bd123116e4a444304b79a5762da67ad88ee96073a7c28b8ef08c5b010c020862c954b0ea43644a3d87d214ba4e2d0550f9525a63498a6292cf041c0ba48838e661a0c32190a28c571a0c31588830ecd259635785990ee9258e0ec860690371fec40d48bda2ba128c79b487b8ae61c8c299873110f51ff62c18f108f57159c7ba91270ef221b437e939081cf039c163471b88e236ba37fc41723fd1a8e1a187210e99127e2168702848b0acc331422582ce45c20f6c4a10d06176445e876682eb05d45ce86c1175a2ea439881ed093e2e4c2cc8b87044a2eac2c590ab048a1e445d3422589c20894783465d8e621dd224fc175260a2e7210ac6910ed105d63608bad175207b40ba85970e621dd44658f8b093e08545c9449f893e3c7c5d5449f97521b045d681ed0b2e05d44b389630e621c743ba88cd11a221c43d18b870a6615cc8bc8ff90e9e17649bb80d5046e04e424f87aa83db2de40f6922b17250c662ca90c2842f0b2c39388a283db2e1c10b8b790b7a05d4351831903da2e742b2842309c22c0c39c83870b2a148c7b88bab119e232c43a8f8b0a96197406191a31f02417c51e84971ede2e9a351c1ed170e2da43518b9d042e2c0c0ba8739070e3dc446587a111de2eac37f8791174e09145d446ff96d22e1c3518b9d042e2c0c1c381750e723dc446587a111de1e3c5d546a3842e2c0c0ba81ed0e7214b62ca895e842f085c5bc45238b2a09ae3bd8ef91195085e4b48965012b04a43a385bd0d86030c1ca8bd1039209ac291821d042e14b48a691a70a5202541f2871705562254199452d829a01e420584150919148e1ca85bd066e3e8493383e904c20a0a135c0c30d8603a40739058848b1b14135810f22ba0e042c885950b322e745bc852d070e2c0c0618129039217fc30088a9234e3e043848671048909ae35386c50e3e4bac2708757119e2334465883f102221c42918f8b0a6214cc8f48b9d16f2169c2c38b690d0a107c34b8729048a149c8d3811916060d041c3844f062e190437f82cb21162a941a783c3147a09ac20945878b0e0cb2296d15d0b320c62291c71f10aa21c427f85510e95130e39c91a886334ad45bc42258aee15b45b4857b172508569aa8b8682eb05d45d386a703db1b045d6417583da05d40b38b9282eb07b40a986c1175a1abc5bc80c30b7a417c5b486a30cc225944b4821504ba05d410e8b0306320e1c1128b9d097e076424681c907ca048c296431996061ce43578b790186417c5b4866107020a4c1128b9d097e1ff49278bab0c8215bc5d4871d1692113a0bac21504ba05d40f681530d822eb43578b79018616f482f8b690d4619844b28969271e0abc16082bd07020e5451e8b03044a2e7425f848d07ca01e48ce879106fa2eaa112c5950ace153c26c888c842b05d40f681530d822eb43578b79018616f482f8b690d46198410a8b03044a1ce418c84bf173a1c6c2ca8567055e153c1c090cc863307b43608bad0d5e2de406185bd0d46) (ReplayFast.packedGroup 6 0x1a41a8894d19c138be01f908c86070b541814e27a7163c4c32e4e238dfa224a683c5970cb9188e347862296cf2d9c7138e3b087617a47174b67806e00e421f843d1c5217a47114a0596ce49d24b9c7230d062e72499c5e30a890cce19986c11e8225cc5b3836d126525be019803912dd270601e87dc92df15c46838eba87232524083896e86670ccc1c8929a929b2524497833f14010cce7db89c1129a2814199838c9e8325344e08a05020e25ca1f7c07d018a43349044333940a2534181886f05aa25ca00ad13b00f23d042c88015072a04a41998b6706a90cce3a3833301221c5c11183ef0a5d3d0609483950b22030c0e481d90b22030c5e883950252072489d8079006e1d1c09485450a521c2438b8f4106aa3da28afc747025214a49c18717261d3ef63a3872d05a63ef23b6c7290ed92d9e39682d316cd456602480470e2e1c3c19c51518092011433f8677055d44ee0258049008e16443a3852f0e2e4bca4dec0df137944be0b982e321a126f6204848509ad00f6015803d1379449e891817483db15cc0f6512182aa2a7a88fc7310e462d243a6408f89f6023a05cc08101710f7e1ef88a09be720146f9509da13a046a88cc0f323dd444e1fa8fcaa1df0fe47e550e3a4521ea27e8c24b1fa10c9e15783270381436e80f91eca1af09cc05150cda2e60272862c5ab0c0542ee2e181d2a17303349005093808e012c295509181ee0472841c5c924d141de0a491de8a7b14f49c6853ea0b31f2c3e0904d818e47b2819c07f019e0272801c07d013940060a58fd69f7f03cc7df4fd582864ac27e4c0c524113f1e06a81d29f7f04cc0854fa784e6451a7c3c22d061e08327bcc37116152a4e5498af49ec33d846214f198bf61512775cb8f1dbb2cdc4378c40963b2c745e78bed020e2dc276cc36f176d3b4e80a91109d9b0db45dc4ec786f60dc45564ca19892319a63aca8906de2ee2639c5730aea2f3a634c56718b13126624856920653126624857517b1319635286a91821316e62d82e098c71cb45b3907698b7024c6184c4f8b56149a622c415204e151261dc4152005301e3418f8e974f024c1704b779c1e3b6c2e78ee69503383c77085d71db5278673e8eb3074e383a4b2c5d50ba63b5a37ac7310b2a159438f938d1dea1bd2441d38d0e9d1cf61418f188d731a2438e8643236a420a32bc7050e12276a10ac4d70bde08522bec96d11062ddc4b0873d0096011c298895b0e3e25944a986570d7225dc4ae857d09d23f1c29786710e0a1d0c3a3876902ea24dc3c8896b0c863d624b2c88316ee258439e804b008a12342fd85ef21551ae64b6871f1502195c4bb86af12ca1664466895f10e225443a78ed50686244a32bc96d0096011403080630f1a1ae41b381750cae25ac3218eeb1a8e11dc769488396ee258439e804b008a14c44b889e1174e254c2bd896d12b62574540871d0ada42dc4bb86b906ce05d4441896a97bb3b646a084711d992e9e25a848c93c325c44a889e112ee2e9c5bb8961008a1cf40258953091a17f42f785fb008e3c444ae856f1a8636d470791eb16f2256a5d3cc0712d6254439e805d00c611b424e84d7174e30ec76f4ba79f2225745bb89610e7a011402385ff079d27864b88c0712d6254402e80630ee62f744f0895309ae127461d8ba712b530ee0258045185b34f423b8ec893c31ae40ba8c0712d6254439e804b008a14c44f0895d0ade25b4609c71d11052f7635c8175180e25ac4a88b7712c21cf402e804b00920114030806317ba254c24689e10bf617bc4ae856f1dcd2f76236849d09ae2f72603c95100962ddc4b0801d008e018c2988ca112da256c1e98a810e3a23bc46088710e9619045ed4be79dbe3b442388d4497bb3b1c72586270cae3b725d7c4e923852eb62b8895a97431cfc27489da93c310b44f04b9f8d7e108c24a4b778b8647925aacfdb02e92bb635a804b008a108c7ea4aa592c215cc4ad4a818e621ccc4bb86b902e91cf62d591e48cbb1abc32e46b98d721cf4998447f8d6a19c423f86ea94f3102c20a848a93fb1c7434186a70e6227f41ce839f234927f638e86830d4e1cc40879151154a233a4fac739070e41324edc047009614ba4cec99f133a00a23c4c9fd0f1216444ed838f13e9276e4fe81790b2229e40e58f871e1e26742cb8fbf13b529e61c789fd8f122ecc9828b9f0b2e48ac5bd478987361e224fbc1671efd1e262c884e90e7e1e224facbb313fe27f47c348af80fa4c82453c43d08ea45d2333c13122ed157e025921e8a9f157c5d7854f189e27dc4fa866716ed157e453854f1e3e313a2a7ca790a9e1b0463a85951502163461d8be7111621b446888af0abd2a0653c86c10a9e170c5768a810f321ec2576c54f0d8229e42e18fc906f22bb22a7ca790b86153c2ca859318ea3e9c609454f8a9e2bb41bd8c72915f22bc1c28bae8a9f31cc2a7837d1501153e2a7815309962ebc453c37118e5153e639854f0702431c5d788a7070a31d2453cc730a9e0e048638baf14f2170c1c1879b114e2d522a7c371175e2e8453c856910fe157c63a8bad0a9e21b44628fef18752eb620d841f08422f9c60986bf1ef12e864fb89f50d124cb253cc2e114f22dde6398fa906e22eba53ccfa9175e162c1b6836f14f12246355824f0d1a22425a3c34d1d192b8e2b7908294f32a041088aec8663))) (q (q (ReplayFast.packedGroup 6 0x31124efc03313bd360e01992628abf00cc2af473d80661cf2219c0330865025601980948ab700cc2ad4d79806644226b7c033273d09960198264850700cc1414431806610c26b6c033220135ae01993409ac700cc9ac4d6180664a9a262c0330989357e0198e8e85b300cc16c4d5d806649ea6adc033204d347e0198ff09a1b00cc91a4d098066473a67fc033206933de0198ffe99d700cc8834ce980664532672c03320e933860199072998700cc661489580662252667c0331e290da60198368999b00cc7ce4429806610a20edc0331e9100a6019802880f300cc03c401380661ad425f85ab018202547c080c30cfe0aac1579057057e0b041f2801303b6048c0e44823806610544114ccb825e046a37ac5c30de9268e02189a289eb100427a47498eb21d2264fc0cd2105318e16a8c62968b00bc5a24b2f81262cba3d5c5950f5531ee39a9394973b1c8c5ce476d81a21db2060c5bd018129fe3b18a7e918f16d4463462b8e3a18aa4d8c12b13612e8607991e296d30fcc8fa4501885e14025b3c72d1e4916de1149222893f16dc24f4a0989d64bda502c72d26c9280639690e693f31cb486949ed8e5a45f217fc72d05fd0c16396830486031cb418045b38b662e82383c7070e121c1417c45378e6614da0b5c69902d5196e391865a93a31a3c9a1461d8e5a18724ddd31f25fd016e018805a849300cc20c8249198526d681585cf203d26c6078810a934703548894997825603c4004915489eb172c27a4989885a49324c2c743266125be0258045129125364a685690aca26fa4a6c9ab0ae6274a4a4c4232499251e02f804b008e018c3828709220924ce27e80f1025637f2497c13b02721d3a487cda908e236b2483c04b008a381c68f84711c05240680e853c91eb09c481946ff80661bfa478c5f10f29239e01590e291c3031c88c48db818e436a004c7c7106e00221e6c3b507e60f3245ec23d028e0bcc1a5476d887a09cc052470382924e1a295c747025214aa31fc0331e761b9c776459f81861b0c1c790a4818300cc361874307da18fc38180c1043e3e7483a81270a5d1606066920288f31aa443a8843093a11e21d1c5811bfe0e8c6f74581875e2822283c02f226d1406130906089ef141c37c850089eb04dc29e885911410e460198047207d0d460658471016d0cce18691e086071c949a2426f99ea09cc70b406b88423d949aa40698e621d3a033cb691115019627084b880731a9c36440358d4e3e0a019c03506fa00ca01bc387219500ce01c8037066600d4019873100ce0194034806b04de00541b890c311ce265c47a426f806a00e401b803311c2041c473830306f6236a01cc2550d36476a01bc033006a0ccc01b803911e2413c4d889fd0c824c92019c03500660df44804033806a26d4019803704aa09bc47791cd130909be01a904f0a9e1a0c19986a704aa019c032806900d6230c45d88751df64a244a380151fb62ea44f683811fc500d63b6826f006a00cc01b8989120e09548e6426f86f228141b78fa9121d00d63b6806700ca00d401c806900d626ec1a8801504de160427a839113a215fc2cf84f709f235e22cfc0350072360c27d8ebe872328044dd839100d2019c032806b06a200544998333111621b4468915d13f2413c2cf4581872201a4033806500d60d4400a89331376280438f85810b3f09cc483458186661cc401b8039209e27e48ae88cd10e21a6c2c0874a84df0e44034806700ca01ac1a8801512660ccc50089bb086e1dcc01a8039174e15149c685711c4e22f44d189f9209e241c137859f0b1e16dc3ca90ae8b3f15c401a803912de278c3748e748723019c0358a0113760ccc3b98033072215149c687951a150e46034806700ca01ac1a88015137600d40198039072213d466784fb19fd13d6034806700ca01ac1a880150666280439889bb0b4e167c4d189d10d5e257a1c8c06900ce01940358351002a26ec500871f006600e41c88cff212e167c4e8439180d2019c032806b06a200544dd803500660e4427a856b09fa27442cf8cce89eb00cc2d58d0c872300cc1c88d090bce342a1c8c0330be2178c68843519376280438f83330e621d5c0338035006600e4034894907220c0c4978351129a327c5b38cf7199a31ec27a84fb24ed327e199877300ce01ac2a2938d0f2a3a825b3c9bb14020e44181894d00d2019c1a8803916ce327c748856b2646274264fc035007235bc21f843b1d3217ec7514b67937628041c88303129a01a40338351125e252449983330eae2d9c665843b006a327c6b685f51ae5327e38f84f509f6327a665c03500720bb46b54b67807217c42f78e9308763a72499ca011376019c01a8037007201a4035893307220c0c1a8894d19c2356c70c84fb09fa10ec70e8e1f01da386a499ca01137610dc199806700ca00dc01c806900d600544998b67174e15149c6857119ca389445e8e39087627e4716868f1e8e187a5b3c06900ce01940358015006e00e46658b6719cb00d401b8ce5087e358427d8e3499cb00d401b8039231a3572665c06900ce01940358015006e00e46658e290bce38aa665cccb006a00dc21d8ce50bca38b427d8d5e99cb00d401b8e3709f6358a665c0370072178c2f78e29087638c2499c067006a00cc01b803900d6332c6728ceb09f613f4673893319d133860338033006e) (ReplayFast.packedGroup 6 0x21bc51840399ee63dec01c4ec585760ae403c4d3b81aa031c69d44d7882a135a69ccd391d8930b65bf836d15892f9e80d8c2d17cd3a3e065902681af032c06b8d2a9b4f3a3c6d344d781be135a83cc133025a353269cc4771a71118e20a8462a0eb031c0668cc8a0e70fbc69e50619b82236c6955035825604d46d048c59d0239043138e6e819303244624fcd86260c3c7464f7d87563a8a662c97f1316159c4e9497f92fe279c2b789c6990f321c6624f6f8baa48527b4c41509b9056e7e6815a811302240574e899eba05cc81a4e5986e22a7a678ce5913760e9c744427d848233c213bc27704fa1a027a0cf3f05f5302e33890ec8cdb19b46054b27867a2c9a3a9c6a108cd1d463a886f70ea531963538c649e1745148b34ab595722acc2b48ab49bc704a41a6426984d20fba6c7c24306a9337634b928a81a3337406980d099bb034406b80cf19b924ae49582e082db05b4014423b809208ec03c4d4b9b2a10ec6cc44a79e82129a68ec67304ba095441746cd81aa1b32678c0451edd004600880ae998f012403c4cc59bd20eac72d42fd8482091c17e40d181a2033406a8cf081a333640688de282ef33340bb4cc39986331c06880cb1989331e66e80c51a39330e06680d5018e331a65ec39b03911b3e02280d900f11b360638d3c820b103c08246598d9e19643664cb38baa39ca658ce5b1bd20e9473448e19a5637a46b488e11b8104160728104995315a47734c8b8d7a4cc2643c3ad075237ba63ec13318f932066c085d31b09057e099815f022131f609b812b1b1d2ba6096813b1a950416008810493b7010c87747158d262ba223ec0f70fb62462090c5c30eba1d7c090879520c10a262ca859702973df46004099813200a2090cc7d0242052c0c4812102960a240d08129031611f48758715060245a4133867d99060fbc63f447d8e2a19f433789db0602320423e916893b71c541218e2d060a45a2144c12118fa052c38687130a5e14a420589db0e2a19f4337818903160a241438c8122d20c141218d82990319f433782870e2a0c048b44289824231f40a5818b03121c34389852f0a52102c4ed87150cfa19bc44a8cc304820c04144916898fb170c3af875d0f29052e0a58cbc85570ba4271414b8b8e3302090cf0b061232cc0a58ca9034606740d38c871916320407b81210fba1f1c15585930a9247f4658818b18f90aae0a58ca90346321c7858309033a322c07b81210fb21f940d38c810102056a0a5cf0b0e1a1c541c0905d0e2619f433a8f6902523e840a5852f0a5208f4205855f1986036c1554f0b99663c2c33d8f809e173c2c2c985970ebe1d845a18763173621bc62b4f0b9966170c3b087630eba41cc83285951e1541ce3af87630eba306c831c3711701418665c8c930b9e33023e4c47109121f245b4504f84e20fba81fc27b258940ee0ef80ae8c2b18541e65035a1ea00a237ac4e10de9201e2708806a05711dc4cb502787ea11bc4cb427988ee09e280ecd2b08e239ba80dcbe708ea11bc69b4d03999211c4681426fa0f209ba32fc65f21c13c4e7898d068aa31a1443a883f088215443634ff78e4a3fda34dc2550d361a02802c567013d00ce022803284f303144cb41e984f207a41034fff81ee1004657938d10b13fc6072840f240d3fbe09d901a936f175c4db47bf904e1efa7f1c0eb0dce105c26b4fa381e22462277c71f09dd3e7616682cf15313e262eb8dcc9f07175c6bf4f6f81ba01e27b2c8790bb53d2626084bb00f13d1e338866d008a012c24a44a7894e3b7a7a0c5cf0b9a3b5a79dc6730cda4012796c73906293cae2f788129e4b2a7c1658afc9e2b2c2c1658aac9e2723443d18f2c9d7f1cc43514ebb8b561812171c6c31e5505ce171817306c9220e38f8882867f0cfc39a874e9d331a1425186ce9d2301d48744e8f9b5e10ec66a4e7599be380421d8e089c771a347b74e37a66227ba71ac64d17b538c603f81589c5b091c12182809c5703148eb4e298056033c7e54e2782620fdc29e4859826214fc42c92569c4b03449014e1f8b2e389a6bccfa31e9e0b8c6bc492f81aa1d3c3a5892f219d197e330865f2101317e07b815a900f22342ca8806986b22342ca903a981b165c3bd4bf78b2a22343bc877b10da44aa578c2d305fd23161158af10f8a02cc0028007213922de186811e8efb031480f8fc88ccb030c0e142178e72223443685950eae1594270854b0cc219943be8217119512162048485247922365fb859511a244c444688b718da387c3bd86af18bd22362ca88d1226223142b4888c97ef0cb4606859511a244c445b8c351f561de45fb8fad1f11223645b8fab0ef21dec44686f70cb21d9c7144e1f8b2a23444464c0d8b2a234489888b7118a387c7d5888d1c5223442ca87790e5e22347d58e25181a16344914c0d8b2a44c445b8c0d13de02545a74e2998be31b2712c8d10b2a44c45d4854e9c3f148c32c8fee98bf2d6c7d68c16916f1aac45b44ef8a6613ba328c08b015d086e10d865118bd387612d80a702c6418a70dc41709b9109605692d721790f0621283c09c330e1c25c4e078d6e1baa701c3870eed37f69c9924c90af162430344f7806200b49c684f688271c8c2b684e12636215c41f802b00621a242094dad86f60dc454d4da981ee056261dd1dd05da1fec3e889b0806700cc61d4c458066)) (q (ReplayFast.packedGroup 6 0x37f63618dfca54b018c02e84dca3571a448d552a39ef62a1a803c471200d4a6e75685d71d5d2d765ae8383176d48a69148b8c9f133e246e752918812425a7e6ce451f9a3692945c45909a5425e22c8618890f121c84b5179a2f22fba19ac747066905b60b68e88a3271cc48c9874ea4cf499c5cd5221845e276a63ec73518f939de9c68e0a964f03549104065a546099459380651ced49ee49592a30b2a165c1328f0f164d497683a91ff19bd488e9178aaaa3b7165c2ca8c008f931f2473950d5972a16645bd504ba3b6342a3e4ce6f1a5639ac3e48dc08ce719cc825505198ae164c60c4cf1a1aa3dfc7878cf124de4d5a6aac7310e72355263ec73316a5277e4ef8c7c947b00a46728a3c99d3149c0258ce89cef49749488ace9aab1cdc5a74d398a2a414269acd351a712c9e94590ef164d352693d8ad89a6b11bc23a8d3498fb31f46aa81311a91393e9118b809c7f38fc73b822b1c9d38fe11782351c7d217e11a885ea0470e1c39c902309854a4e2d78ad296970e540e24b2396462d2a7ffc5d71ffd3ed67da8c3c809b1004026529186822a3a945d0ef158549f62079096a4bb0cf41a18b32a4831024920479b8b721e6c8434f65a4ba47a2566cef51ec92a565668175020e2a5293dcac91542041c5485279983e041c59d5277816241aa93ac49b27550cfe390833ea00f0fd4803526b808a012c880426584ca2a441a08ad8a4d321ac814446789921a4c233525f869a3a34132c34324bd05e60bc8264a4cf315c0838b42a4c7308c0aa8b2ca4bf2b6419e8b3ea4bb21b4468865ca4a70e1c57d524f8842107c5b04b219802041c590524b949e055450f4b0d977a055458652498d221e443b4523d9dce361c27e8ec2a14f183485342a984ba0aa27adcc551eb6316291dc71d0e9548d61c38afea4631c8c38e8b8aa45f2a5c0aa8af2a45330fc0aa8b349def3bdc60b522398322fec0838b2aa43f0b241ae44798d0a11e2906d26f0c2511869038460a4131adc15e9286a40f19c433b86ea892319d433d849088ff11fc24742ad818a0ab26aac9df18fa35528ffd075018a34828fdc6e1051d02461218090a3eb090c103406d80ea01b426d51f196c615d45c651eba592398c1d08de6a3cb38b414091d385ee0d522e5c5cb23a53e267c48dbca3b7337c2eb8d048b97129c2e551d3894e382a8e7c36f23ad194e32a865300f142fe20790bea39b103c95551cb80fe020466451c79b7a17346e951c38ce219dc37751b5a36a26fc8da8571131546ee36191baa37f1ad48fd51bb80e603ac163862f1d2146e61698300a36b15cc2ba897a9c3703ac3738e1aa35319b492551a58ce619e437745cb9c22172c70451a3826e042a8cdc0f3245e4c728c8d03f04f6008492a518f875a0e84734518d8dd21e5a8c4c0f3245e3efa665c0c518be46fc256430d861a332a8bec2d90601385627e8d8099e7103c2344ce7884e10b42694c7398e633cc1398e1498e709c41368ce68c2331cc3088c428553087c154517b820e2d428bccb6f17d6055458d51258e3a44928bac73122f61d3270fc5710a66387a8b9c37914893e961d583a11f4a1d3a8b3c7a111dd2a06533836f171925964b28a80a27744ec8b35171899a131c03c514d8dae45328b4c2570051459e7078ee10b9a3b9a8aeceaf0ba637fa8aac3ab1d4137768aa839f073a37728aace570752377a89ec3a11d5d25964b28e0b0ba2382289dd13b22791fce20087f3095d453636f80e50ca1450e0b28194a27b38442e98ee2a27717142e48e0aa03f031c80f84aca26f3f3c8a187eaa2572dfc24d8b6ea20b037c4094f9f8dae44126f6c6951f3d33c633886770de12e465a1886f17352d662a78bb310de2d6259cd231172126ee4dd8cf11bd92c8e59185991671446688c8c230ace2f2a88cc5650ae22f5232fc5950aca197a889c12922130e54048465f89c2197a883c14f1fad441636f8680a2031ad424a4f6398aa3d8c62c50f58832105437944638822118a877c34106862a327b0cf6118f143b6390871f15a132966528ef90cc2232c3bd4e55808a012c24642c59d9e44f472a42c1883e224215fc2bf058201e2161c2c3058a01e2874ceb51bfe173c7564e1990da47a2701c7391c312ff65fe8e031641429e3ab8737214e3f6a873c73702e9247e35b891e9f3b15947ce501389c2404c9aa48799dea21e2872c5db0f462232871c387042d438604f91731f914226787858e96ef2ddc8448e090b923b7a844c5c70baa38423d3c6830f4d0cc63a3852f0e2e0cc40e1428f851e0a5c3404bc585c2024c5e2507d810226d280cd0191f45352e6a58cd2900333344004f9d8b2641f278ac7eb0fda1f5c80a91910239246607b8918886305bc2184d6b828a477a4dac0d5136922be09988ae886716d421948078aca201a541c75915052ba67ce8f14916f04b445b49df82662ba22d9c5b313bd28262158a088047008c6b54215a1120852473c0cd11cd22be06688ae8d731a9435c4d1f8cfe347a840c48d210212440258d0ca107420c36290cca1b7052492c50d38e7e4d72867c14d23bd43362df8798a14b25344d689e70ada271a84ed0bf076e14ba84bc0e909b54236382938498b70b845978c5a996339a46cf830d1cb50e8e1d18cb0a10743947dd5081a0a2123280dc7c71f91317e0408c5e9f8f17547e34f7b948a) (q (ReplayFast.packedGroup 6 0x4acc58e86890f021d9c84a88c084c74aa41be92a2846b08d41bd8a98846b0e341bd8af483cb02142bf8c2724ce315c5a18165221a0e32042cfa9010902660b29336810b00dc2bf85890ac60b4413181e5010a0e047fe80c3161a3e4420940858e3a02649258ae311763bec04282b50469026638e87310d2a430c85b865b0b220b2404c886f059a0ddc25f86b5057a030c7c086ef186619ec32083d510b6227c1428a9486ef13845868a8d15c6230442a835c81331cc485b871d06ee2bec04c8af886ef1cc432d871d16921a541658377097e1ad415e80c30dde30cc32083d510b6227c0ba43778e6242dc38e844f0c824c9a0f2c1e507023ff40618b0d0d120dc48b541e5878e0dc4270872303ca2db404cc6890131098e2b185890afe00dc16883c504c60f1c38e837711763bec25280858eee2a9c4378084878f0dc45c543c585a20f141e38447094b0e040094447897e1c8c1bb88bb1df63ebc2708f070b221cc43bb865b1ee20b2433092a102a61994223837501863e04619867b01822a54396851c888f1ddc5534413870a494a1e3cf6506e20df451a43c58e460f1425f85ad01863e0420d837711763ebc77d92a102a6071c1c08777154e0f1c39c82cf0cb50f1e0608b4e878b2c347c88a5886ef43fc571914485a303e40778c290e620b4435786ab0a0a12fc181885b24f205d219cc4ed043e17b2181c37106fa28e2168cf7106e2232c8b38b6483cb07945be4263846a098c15ac155161e3e4458f426386ee299211acb631f222dca0f2cbab160d03be1c29234806f1b0401b81e5046a03bc2bf858b1ec508d6077858b006e08d40f28fb4848b07f417f423581de079401b858b0b12170c2b18f61202e1a9c3c9917924524b2c20f86850b2216643048ef7092e030c06080011aaa3dcc467883f10ea111c22186cb0d8e38ec63e90ed056a34fc69093490276217a0f2c0370afe162c0f2816514964434539837915b5079601b858b0ac6079461e8fb709c231dc0b28b571c064cdc60a41e59f6e059401b858b0ac60794353823509c20e3c89790d1221a4cdc13187170e220b242d58f530a524cd408c8d61048a2ca45a885991f1a429a122ce0320460cf4562423582ca292c8868a6706f22b420f2c16518862d7c886804d871a31e201bc57f009a00dc62981e506e22e520f2c57f184216245e9816511de22ec77d81e51f6e2cf20f2c4c30d5e4cdc5ff4037806e03be2d580ee806f01342bf8563006e2e440f2934511763bec11a838517ea043c59f4235a5122bfa01bc57f0b12158c0b2823505a21c8c1228037162109160b288ef118622ec43a8efb0b560e3c89790d114964a3499a82631ea635849448bfd048a2892168cb2d2512232c3d0830306fa132c52f423582ca2f6461388ef118621d41c78a4b251a29d41228c04809b01341ca85ab115204a43a393350e2e0ce410e8ce881df0e5499a88a902521d1c38b8ce5043a0ce2026c58b0f260132042c0c1166101362c48563009a3ea45ac80850e4603bc58b8b050d120e147c88f9b164a03045a640ef81de08661b88b6a81df1c8c3448371070e129404ccf9b154d02161b88b88809b15fc2c5906f0b12170c2b18fa901320134391934511763bec9448085161a2c640608b14810b1c8c9a288bb1df64a246038b79010a054c087837107024a3457d404d86e2013204cc3711dd62c7447788c3107e019c2c88609092e48e41e283c316f2415403f809b118221c40a988bb09c2104c9598bb712ea2c2c39a844f0d720e3416886410d7a459487c872d001e188430d89bd07d6086410f80ef1a3a19c404c40858e464d144618875110e20fc45d88c10d4e1a0c2e186f716f21644304849720aa48e49d686cb078e08d41be90330f7221dc325862d010901364aa8b8b16c614fc0268aa7818205d229fcb8f180e2dca282cb2116e913fe1b8837b154d079639180f986e22e0a042c85508261a2420f872309c2183439b888f20420dc404281e501f2056400787e7078a217427f850514de04dc29f42218d7643048d983ed044213b466652cb911621b44688ba8a4c7498c5c15043897e410a893c6410c86449a964d0b919e92c3692584e1258a3d9458652c59632380c5de524b96c62f2c4378b0ea28b492c5194a5996fa0ddc52c4b0d961a2d8235cc6b922892c569448b1513f913662cc903109b230aa95cc2d306693d962cc8f649d071664741903092cf259c5a952b7915624ba959c71d0e463102635c6a70d5631aa181d34506061c8c5644b919722315a0abc6b702ad3ed67da854ea39b204443891cca54f1abc26151ff926a3baa65dc371197505b67ae816ca39b31ec657910a894b2ecc7c78b7a809b1c749a288c110e2230c43a8683182618ac35c92bd2632010411584a5009945ae5db8f8f16f9013609e804ca22f02c488b514596a605d40838c388c531a943145013865e05d223fc47f091920062b2901288631c5c21845ed9caa200210ac5fb0429121e2f68486a1db026c8ff4c7d818a4ae2490c5ef20ed22f63988c7c85531af415448938e3a43b218fc31f1179112622491cc8def15bc7ba88930dee107c37e89210a95358e3968d62920304ec4804d798ec635e210ac415042940be0a69258998b03ac20a8cf692ff25fc662902f0aea25f2844c26707dd3cae2f790891e553c2e8a28f0b22d5) (ReplayFast.packedGroup 6 0x39e46f4812d0b86162426b8d6901e23e8c27187d90fae1f343f5848303a63f3c56b8055019a34ac20783b707a6216467a80451cde0ecc1a1804d006e0f7c72d918f0642115c36988c489af060c0c692c91b810c1e18381d91bd2035404e85c32402060c6e0430783b237a406a812d0b860a8e4548d6883bf05ec6b4409d8b5637a473f86050c0e02740ef8d2b04ff06cc8c741df825a056e73e80c70e161fac3f687c1202a056c67a807d013e47f483f843708ee39ac1db8e6e82b739f4096870b0fd61f5c0c088a11ad102766e080f71bd239f42f48e7f0a92027467a8c9f00fe056a04ecde91b8239f42f48e7f0a9203942f48e7f025a170c64e8543240224648b7917711221f7c3ec87e11a5601ec00388050fca2074080859b0b3a11b41c28e69053a0a7c1518e4103be40ec7c384d711ae396a002ce7d1cf2174c09d809d030235a427c83071a56031c8fb91ef04fe367c0028e73036226d473f4307835a0ddc6cf427f9cf239f40b2809d030235a427c81630ba607348fb815f1b3e0b9417681b11c2e181413f876f194d027673e8e790ba604ec0e68cf5019a074c3f587ed0f8240544ba809d1cfe181442e8d2b00fa47f404f907f08da11dc21b8e6b09a639bc5608306813b33d473c813b1cfa174c06681d30fd61f5c0d881b71b3e39a404e88b71cb5027667a8e79027639f42e980cd03a61fb43e69015121e0b943be81b1036a367c69589b100fa35a404e89ad85ee09ba3bec9751cf204ec73e85d3019a074c0e6860510ba1df4695485d8fde21740d68d9f1c4e39bc78a8437090925d673c8e7d0ba603340e68e730c161004480490f839a22be0b0933d032d22a680c81d2912303540638e73006634aa3c0c5190f0121de0a785e324b1217e21d86171cd5216e14f8e408fe739e42878e6e8f03143438c4651835e463a22bc457081e4aac64e80e508ae4e2434786508e1717247e746f1a4ae404480246ef921e345223ecf831b01111e1748dba86eb05947a743739a22337c2e68d0a84b72a4c54c42178d22298a0ffc7730b86085c58c874704b63ef42748ab706e60dd452781ff17d5096e3a386f10dde232c7c5898717aa0dc45f5875d06de0db45278ab70422445423e856309be13b427590290a96096c2238bbc842f085c1b78a4f0e160db455b470b9e2e0dc45f5421786de293c184838506ae1dcc2e18bd506e22fac5e59119161a085c55b939d0b7a27943cc46f18b2a165c5ea922b17791bbe1c287771af63eac5f18b191f5a2ef223ec2d30b86261c5e586c117da3ef43a38bd508fa2db43cc939d06de293a23ec72d1ada33ac1c0847c8d73018c922467b86b636a2332d1cf1c611986693830f1a2d191e026860487af0f5c323889e8cb7105478c4653809a180a325c475115d18b6023906c8c372e9c049c0931f522e12049c0930d820d5c62d4093812618b43cc8371185e1a5c30d463984221a7c905462d86e230bc1b68acb0e5a18b48d58c308c5b0b843488357165e1cc41c2836d159626b40f585630b0a307431684b9012a2fca316c4df0e8e298230dc36d223a2b2a049c2e101263edc5c292cd0b560b842f6c5ed0b2216fc2d585b50b7a024c5f98c1d0842024c6188357165e1d1c32e88cb1f160db4565872d14c20efc26f909a8bdb16ac04992648a7f1a14976451d8c9a41140f39226886710cc8a588c70e162c0a282c2b30a0a283c7d4836d146514161598fa914660e1428282d3072a04a49878fa1149a08245278643110914161598fa9228912961968a6d1e7911f60a9880688e715a443f4447883637b2217c4e10857165456644138e6244c48a48ff8878b1ac43268638848b0b5c122425b84b645a2004c0cb08e200221bbc13101e2228427c919886cf0e6c0e242d18e3a428a15acdbb1b0d098e20c920714f108d61bd8e5883cb2d0462a8107173102663969272810b0a3c37840658d1e194c375404d806e0d9c2c5808500ca01349548f60809b162c042806516be01346214065810a162c0328099255248a204cc0850b16019459a857f184a00dc2e18ad105960cf49148c3f069a059444981e50bce17d411a859901322fe211ac38721e644c46e18e9b119a10048e641e58b86410c6e28ea117f21abc2cc9175204610146574065810a00dc2bf85890b16158c0328b4116362d6c7b28b292086079404c8b5b202e2c2420f8b1316a212cc44882c913a228ba0f2ca9706da02645844065810a00dc0f280650ac6162c2c482350b5a12fc39680c31f0230cc33d842f0856343428e866502c24cea11ac4e1255208d2032c1e509c2021401b86c50b16170c2b1834d00ca17d415a838f070e380c9478262856b138411a80c12446405c165836d176a12cc0ba42639bd63a1c742813b01aa1fca032c4e10e7215fc2c58563208608d41c78387069a019474642359c063bda0f2c0850afe162c7b18165221a02142c5857f006e31541a08f6302ca3d6c1c3834d15b60b2c0f285e70bea0e3c04c8e8b1d0a071460184730232408a0f2c341208637146f78c0302021abc3f3847d20450216042823503ca3bac0b2910d06f64a4a0f2c085046a31049598b370b122f3c34485630ece230443888c303ca442c41f8a6f166e31041a08eeb0b8605942d58609092e41541318def221a0d32131c0cd1fdd08d604285890ac608d4131926d1ef2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c427a8e7301d2049c039ccc7054900f617c80b91b3e00f46e08073067606740bd8cb1088e35a201ec32300e60cec01e8d9f0172321a01ec0731cf200f421b833b190e03dc09e900f202a1f343f2826f19ea027c69581a700dd09be0c581871cfa455c6b4414188b211747398b271cd500f6039803d00ef09bc6f4403d80e602e40a08d9f007a34ac0d38e69061a1f643e687e500de33d40c38ba11ad101be73480b91b3e01fc33d403d80e602e46cf812f02820cec113806f00ee0154040831119ea0ecc73f81ab1cd232c418682ad0fb21f742369015007a135404f84991ce50ece05c8d9f076639f40c482ab1ad10ece037807700aa229c2a48e730766332a188c0b91b3e04bc19d818b030e39f46b482e91b76466c658854906210c8603f9194862306ac73f426f839a09ba17cc07304df0cec6434043808600c41f99214841f48940f0ce6f203a11bc0d48e7e80e7089c039806f00ee396c0ed82430496390470b8e8103c20be46f4820f04de0c841888e6f07ba10dc1ef845d1cd60ed41e58df310590f7e73980d51c2e00bc720804100aa0f7a1eece7301aa092c13782431c2e00bc037807700e6076c7208041044e01541ee83df9cfa32cc90a812d027604cc6cf8e791ad203ec38187070c410f7611381851b820f74099818d1ad10f7606a802f00821ea43cf87f70f8212246958087031a099c8ee8d688623396c125820f04de090c70b802f00de01dc03981db1c82010417c8de9064239cc06a8227062248542e785d71cfe143c73c4311825a04ec18843219cb6092c107807700aa0c8430c891f0fa50c8672d824b041e0c4c121807700de015417c8de90642137422d861e87b706046e0432188da090c1258e6b04de385c017806f00ee01cc0ed8e4100823a04113905b0d6a235c0448321010e370469584ad0f8a20d43d683dd025a04ec73783118622367a189c0551fe2208435a845684df3a0402a840307fe39cc7358ff1237e2082107ce5b05f237a41218e17005e01bc03b807303b63904020824b1d0233d4107826f062639fc0de81b7037e367c6e08d2b07b610141fc87f287b70334113806f00ee01543cf921b11ce1f04739843723fa0ece23684d48627396c17c8de919ea03341218e17005e01bc03b807303b63904020824b1d02089c1898e7906470154878426f9bd2015c096813b1b3e39e40de81af037239fc6e085171a5639bc462826f08ee1efc1f04313827610142e69214841f39a417c8de919ea03341218e17005e01bc03b807303b639040f0804104963a041138055041e367c0968313041a1ecc402879f0fbe10141ff91e11cf239ac183c7031ad1083e113806f00ee01cc0ed824b0486385c72081e1005e0be46f48cf51cd20c1c69581ad1b820c8c09d8e7904de1ee4401820f0a2e2312137ccf504de4762191c22700de01dc03981db0496090c70b8e4103c200bc17c8de91cd20c1c69581ad1b8206ec73f80cd1d02015419187ef0f72074c2c085cd0b9e10dc73c8e730186204a191c0410f5a0f8c2028e6f0623145c73c4307819a39040208e8100fa02cc3e28803041a083c18988c51b3e145c73c813b272d0be612182f9033605f46958cf504de0fba17ccdc10172367c1218e1700de01dc03981db1c820be46b48c3b05da09bc6dd89b103160c4c3e58e7d1cd21f8c0d581a71cfe34ac2a48c5e85f3370402a81410486385c017806f00ee01cc0ed8e4103c201040308189030e39f467a8e2d04de01fc85582f91e160d5c718800f0fd20ecc3dd8e891c56069c69542f985ca451c7bb87f50a8e48120a0c0b91b3e03dc07881df1b81049e6b483f1082a103c2048e791cd62b5c7378137076a11dc1ed9197106502e60d181a11a56049c6b481411cd206640d28dc11cfe03cc04081d706b605643f387e90f9e1f1c5d08e5b017211d423b8e731cde10240ed82a482bb19b4605869a824f068c734817b1b8206840d28d2b1cfe06240c38e7d19ea1524062835b0202037e3f487c723d902de0778b9080ab02dc02a8e7902760c8a02ac0b700aa367c64e81d91bd204e40998e5b1ad203ec28c850d05f102de02a8d9f01be37040d781d91bd20f7c73c81b11cfe170c0d68d2b1f9e1fac3e080c7207a39bc23b80b681bf07646f485c301be407c6958de900aa0c1c6cf40df82ba39f41ef8e7909ae17a473f8549082a054c0ec80551b3e05140238c9d193632642cd81b901be39a428b85190a1a46b409381290f0e0e8c19d86ff03b60be446291031c8235a459d8c4b117a307c188871f0e9e13cc8ad459b87be39e426b85e91cfe01546cf8d2b08ee145c73744d782ba07646f48e7d00aa367c739860701aa3f1c3f587c1037647b469543df83b237a42e1815d00aa367c2988605036206ec830415d82ba0c8e0ec8de8864303340638cf5010e34aa0aec0551b3e0574183c1b9231d05760e680551b3e011c69583071b820c840ae8e730bca17bc0e3804d0646321a0aec18d19ea01546cf8f57010205742f18e7f136a11d409c8c7d135a396a0aec49719ea073402a8d9f008e170c73c8037027626dc379815d10be09ba190cd2b060e370406381cd0b12170c6b488e10266074c3f587c1095a0c847398475203a39fc1db85e315ad0c8602a8d9f008e17bc094804c860f01543288d9e813b04cc83e405583b202741838e730bde) (ReplayFast.packedGroup 6 0x346202dc05b1a26010c779405b8092349c114802f008e345c096804b1a6e017c02e806100c630ec04e82670fa200444d18437017234f2021c04b1a6e012469380471a2e017c02e806100c6010c689805b20ea034c36680050236348c61d8267020a038400840b988b202e208dc04b1a6e011c68b805f002e018413d903f020a038621b84591a6602e64998d4280b70b940238d170086344c4d887d1105600b409680e91a5a012c69b80491a4e017c02e806100c648846a3805b1a460bc407086171a660ed488783cd079602e421b8d3d002210ec66440e1809634dc1f980e080b70b940238d170086344c4d887d10ff601240fc8d2680870b940238d17025a03a4696804b1a6e0124693801d00c60bdc691811b008633241398fa7168a1fe41f987b91a66484405240438236012469380e91a5a0bdc6918229005e0b940238d17025a012c69b801d000206340c08d4323a234640938437027634f490b8d3307e6016c0218b450f5a15941b787e7020104ee1fa8f6e824f011c68b812d009634dc00e806307a646d40218d32823703a469682f71a460b940e680491a4e011c68b805f00ba01840318c8320ea034c3668181000a346408d801104ce451c3fa87d71231046e226845b051e4ab2074c049008e345c33080e9023636ec689411b8276049c6648049008e198468b812f02f6062468c8d4323960c8407b8d4502361f643f2867b035634c209dc187024f0eac69040fb87520012074c0e905d2344a074c2e51de5036e7798d1280ef089c1fb80db045608a469680051a4601dc27d80e18c2e34ca03bc41701d60e4468b80f10dce348464183d10b8601dc28f8f67253d036e1fb8d21026643b40158001045a1ea43fb80db09f634cc30b8d2305d607e206dc00121da3484099802b0f521ffc7e587d1248e348c30b83cd1a65035e116830f1c5d02e627d84fd1a7e350c0a785ef24b1027617689b080ef170c2eb8e1b1a790106020909880df18d40c7405586da38c201ec4630a8900ce3ec90150fca0334332400580aa01bc6f480771a5600cc73c803d19ea033406b8e73013a37040da80051cfe173405c848508a639ac1fe8900817300cc73c80771a5602746e081b51cfe01bc6f485cd007a33d40668055017239ba04ec0771a5601bc6f4803d19ea00cc73c809d1b3e42e42e680e081af00cc73c840100de37a42eb803d19ea033406b403d806639e40378de9013a367c09680db0fae1fac01e80771a5603a404380db0fc2213c3ee883701b200cc73c809d1b3e01bc6f48055062612147358e6f1c4e2da42e9846d1cfa483494540e981b61f8442780331cf201bc6f4809d1b3e04b402a80e91b823ffc739831308b239ac73e83fd0ba614f2074c0db0fc2213c3ee80331cf201bc6f4809d1b3e04b401f80771a5601540da80051cfe05042e680590a79036e04e8d9f00de37a4450891907b635a201ece7301aa4872019c06f1bd201dc69580db006639cc2e780e0806701dc695803d006605240a78e5b1ad202741558d9e81b702746cf80771a5600f406d8e73006605240a78d691cb603a419991e11cd20c3c42d40e9813a367c6b480f11cb61f643e691e281b701bc6f4809d1b3e04b406a82a300de37a403b8d2b01b6038673f81bf231d036e03b8d2b00de37a406d827f1b81036e0a4806f1bd202746cf92c9013a367c03b8d2b00de37a401e80d90d9e157c2088e6f1cd648b42498918813b01dc695806f0372027206bc055120101de0378de900ee370406b81af1b3e031c06d8183030a35a467a807d1f46138c3ec837911b1036e0378de900ee370406b81af1b3e04b40db815b1cfd035e037809da31e37a203bc06f1bd241343e287db00ee24646cf407781ae01bc6f4904d0f821fac64e809d01b606f473f80771cb60c7c0748e7902760382074c0fb0e0e1e02070c5cd1f9d036e04e80d700de054c05881c70746148464e831f0a3618d438c409d81ae01bc6f4904d0f8a1f3c6b48133263a0b9404e8df1074502760378de91ad204cc46d8055037a39fc04e85cd1ce635ac73c40d780de37a4826808101ae01bc6f48d6902661f143e7931d0f861f94079836d02b1035e05882a5072a00f403b8e5b028e0d4a05cc3f7120101de037807680e70124152406f8172367c0378e7f033e370407b80731cf2495c3ee87c70fb21f340d48d2b1f9209bc67a407380de39fc0cf81ab035200f40a681df01ae03a403940d780de39fc0cf81a903be00f406b804b1b05035e0378e7f035239cc06b80b91b3e067c69580551cde1f240f083f5132e0c1a037c0b91b3e00f40378e79029a03846e081271a56011406d80330abe01e47398e6f082239ac9168835104e21cc3f0820f1142142a093c0b101c201bc73c812703bf1054208840b0f91049e01e8d8301c202e46cf8dc1009639bc23b81df0fba22840938d6883bf1f1c41b91fd09122da467a8e73062639aa093c0b90096164484680e11b8201540c48e7d1f0a15244ca89c71e8e1da44a640e183be066c69581271ce611d406b806f1cf202e46cf803d025603c48138e6f0096102c0708cf522da47f2093c19d033601bc73c814d007a03a420a807280df01bc6e0817b03aa049a037c0b91b3e03dc92b87d9202a1f343f2826f19ea01fc0378159034e34ac1b78e2a824f06740cd8d2b0172367c01e80551ad2)) (q (ReplayFast.packedGroup 6 0x254a155c5c305450aa602480450c4e34942388e4a846708cc151c04b008e017c031828d8a8a149a119c0450096123402e80610b161e443c6828d0a6217fc32b90d9058e0a6c15486af0546241c11983a7075e0ab41598903055623ca156c54f13660aae38f91928467012c02282331cd90aa602580491342267c4c988ed0e621c7c15986871136266c881840d0c820e0401c42a38b16195c86c8045008e16640e1930502ca23dc1b7895c853716bc4e1428d8b16111213fc04b00921ac492d426f8d524ec2110cd3517b9087e1108861224649642768f990e861aec998826f0916087c666426f89da1c4c8918f990e861aec998826f0dba1b9c13f91010552333213fc29b090109be3898f990d763a442118699092a0a6c3404221a24610647cc823f0e861aec99885431e9202f403c4125a2463e6411f862d024a3d2411042339a5211c4738422f86820cf407041b3810e069c0d9818e841f039405741e1a5aa101a0a0c72d19fe1c6209dc36d09c5046e022804b1caa2e7c95240e783b2186a06fc0df260a329a06fc0e70b861e6c2e180e702ce037c076cce71efd039e0ef80e706da2b440ef80e702ce3f647bf867702363bbc5798107152d037e91581df02763c2c07386450b86151c616859701da059c0a087971b9a3b7c1ad8ead037a06fc0d58daf1a7a382462f86cd01bd05060ef80e702ce0db47ec811b8282046a076c1df093649d4073836d01d904ee0ad8af681cf059c78781df260a329c0b3897115563c2c5bf80e716de44ac09d8bb90b722e342b8879b0d660e5c5da928f16124e341658735276622ac45a880d0f4617840e683a1062e04641b3413b82ce3f642b181e081cf160c21386a1015a1914073813b199d07865c6859712e2126c0f08fab0866405a0f0c8d10f4617649c68bb483bf3c2c133837b06e21b047639305194e077c9158a9d02d61c8c11a41df86e20dec98289131e1603b454d87fd01cd06be354841d093a11ea0b5c6890d5e15d42cb9085118620fc4218f3107de41aa0adcec71d9905367638af682832bdc555818b0b6a4be4917411b9f2e3c2a076cf0b0d2a046c0a08ab90b06109c0568645027603b20a0cf0b26e636b209dc6d90cd9049e6d68ab8823724c41b88912820b37e40be8cfa81db059c66740e182362b6408280ed05c23f8457980e1159e046c56c85650842107c5618ab70b1a41c438285c115ea16542de8ee682373f8478f8af2820b03b41708acf0aca138408d812715ea165479c8104824f0384843411b81da0b84567856509c216442a5886d1fd2041607682e11f522aa41c2888c81db03847f08af30b163f7c3b740e78c8a0a3420783e702d503867f580e115b2039c0768f5f156d03b656780e706e22bcc0708ad90aca161c17040e786e22bcc073929d05c1039e1b88af301c22b640738ab701da153c3c58af5070a30d456740ed8b86420a074c59510d6233c711854a81cf0dc45798acf0b1a170c0708ad906de285c3608af50f320e149b8888d1c322b0a070c0e1260a0b82070c5c31e3e414a06dc42314fd02e601b8602814708cc11b86c8813b1d1c849873c81174a6c6ff407781161402029c0c30b7a0e3c8978f5d02da0fa40bb402f90d6233c45c401180ee0dc403b8011005e348402981871a26012469380471a2e0df461d8d23040a01dc1be8011005e3484029817d221a23aa03bc02f1a42014c008818b23a205f403b910d12e101de1b7802f1a42014c0c38d13008e345c008818b23a201246938c3b121208146914011805e3484029817d030e344c0c580e91a5a012469380471a2e017c00d8061002230ec69182070f6201dc04e88c912e10276782909f063a3c0203bc02f1a42014c0c3818b1a86344c0248d27008e345c0088c3b1a46018400d82070f6202b41bd8931122a15dc48d4011805e348402981871a2603a4696805f00ba006c030806304ce47d40088d2320f60bb41be893080a7014c7798cc9005e348402981891a8601dc699843f02f634648e580e91a5a012469382e505ee435c6914077805e3484029817b1a32472c66480e91a5a0124693801d00c601dc17282f71a460f4c1398437014501de7798053999203a4696804b1a6e012469380471a2e017c68980771a46014c04e86171e7a351c3138f010c7a249c1bd89f0813b344c0238d1705ca26c43e888890092349c03b8d2301d234b4178812b005e34840258d3700c2000488786171a8e08bc31383f91c52192400286c501cd01de1398c3a80a734cc0238d17025603c40178d21009634dc031804309fa13ec6a1828b1a7d010e30a810c805f012c69b80491a4e011c68b801b00c207340968043005e348c1038267013a332483a8ef31a26065c05c8d33076a036c117822b00a6351c0028437087634f403b8e1b0bde34fa06dc04b1a6e34cc1f98267008e345c096805f00c6000479387af087613ec69e80ed1a7d02e60258d370092349c00086171a8e08bc1fc8f27086e1ae204ec043005e348c030801b040e09ec02dc3ad000900be02180471a2e04b40258d370092349c02f8061005e08a402d8d3301723bcc6898c3b013a099c3e88105134634f205cc0491a4e010c0238d17199209cc61d80da80b701246938229005e011c68b812d009634dc00083f300b6332483a82731e4e1ea461d843f202a344c6a191d90306) (ReplayFast.packedGroup 6 0x8b44fd878f0466277411689fb0eba27fc00c8017003600744ce86af0b2e3c7c4e5894720e2260c4d9895f10ca30d439c8531070202744a2422d86e225ac1be837b02ca23fc26589288457012c02282298b562f9a0fcc9470ed50106025804522a2493201dc0d70f0500b606b81f904ea00b491b804b008a0c844d391511e76298c1c28952805b035c0fc923704ea07e40258045005a0c844d3402d84ea07e436280d700960074022806300223ab475583f5005a35dc199843706460f4c753402d80820b940fc80d71d5a012c75583f5008a004406580491c8a011c6d282ad04ea1b1401d802d205604ac4d88eb50f961f443e0884d24423f2c25684af09563adc1158dc70aea10dc34480051d66449436a8557061d01060fc80d71d5a012c75583f5008a004406580491c8a011c6d282ad04ea1b1401d801b00c244fc7798d77005a04ac02084ab200e21241158229202a0014710809f040e09ec67e404180963aac0238da507ea011400880cb20563ad436280410f8a212c25684af1b8e15d43d58eb30aae27247fb891c80831a240238da5025600b40248e4500761f3c3d680411362120c11687250aee447c7cd89ee8667032c255884710921f0480a84ad013e371c0c08cfc864710e421d8eb3031a33f2156c27503f2035c79e804500960c844d242a3870a25c213ac1f91e76454453180d7008a004402582a3066609d44b882ad070a0c8a19ac0450022012c0238334866707e406b8332866b1c6c6d54333808a012c5f385ab246e0114008804b05462f9c2da920922a23cec531833313d60e144b0433386660dc44bb433386660e144ae4333a0721a2c198c37111d50a8e75684711d5507e606b81f9008a012c2c8848d17ce0cc44d282a3132618b44b18591008a011c2c4857f0be625e44ca8b9303850a8e2c882a28663012c022859117ce1234008805f0032011c0318691223a264c08b89a1066215149c68db11dae3b2c7478d808663162c32b9248855b280c1cc82ad12950c8e13a8a0a86270114008804b009239242388e4c83f3012c06b804503f208cc1cd89a717ce004402381ab036e42c436685ab062611c46d78dcd1e362462189c05f0096011c0318dab1d92372c7ff85451d950ab6022801100be012c030830906a60d0415642338b7a39520fcc0d703f20e0472a8aed008a012c23f8641091e10b479e8232861f27344c38f751fb61de43978e36846708cc50189b9139a019c4c34233a2621cc411988cd119621c47c5874b061e0c4c4bd8f7513550c4e2d3938c861f262c4e9888b137d07e60fc827581ae3cf20fcc0d703f209d2147c4710c4e39320fcc0d703f2280c1878233051d0c3e024804706760d041a1894b257224c20fcc0d7227e07e44f7871d051e0cec1a0837d0686250c47e934b124d0a3e34786af22ea190470341f983f2035c904837d120507e634783811f56232c3d088cd10e2233c44380d70e3a07e435791750c820a3a0fcc0d7211e0e041eb87370d1e01140088047051e190444f923b110a11c41ec813d1b5e1a8c18781f91c66185c75c8313104a0f3447783ca86271f5c3d987bc83f307e48c385b6851f012c02486f3192a481c14742ad9d3a11c474b4275934a0df490488ec81af0ab413a876501ae1e52183c57701250bd61b88fdb08e6257206bc5bf01ad09d615680d7060e09d42df879484eb0ab418982f504e90c868a8848e84eb09d418fc049008a1adc157427580c6251c33c80450cfe1a44024801b003a43241e982a50dca09d217ac0d7055a0c4c3c5859107020bd418f8fb70557018c00e82ab1386246c3988779119a21c435189470c8243241e9908a85570c843988779119a21c4155888286430e344a7431f8d22017c03081eb05aa0e2c1a983010306443217ac2ad01ae0c4c3c583230d2207ac2c28ed50c36164400e8321031a187400e806307a60e0402480190036011c0308d1b05ea0cd435b8f97130a20bc320831f138625ec4d7895b11e60b044d543238626035c00c805f022e0c8602e8049002e011435b81ab036e064c0c7858d0c6e02ba18fc41312ee041c4a7409d802e00748ac809c860f0c1c189431d912e4eba189c0d7055a4332183ca03060e27bc3588984860f1e2c50382ad05c21cdc18389a113723a5478f89cc860f1e2c50386ab0e6e0ab4170804b008a2bb42478987085a273429689b8855b16ac06b42ab86860d0448642a986f20382119c71d0e3e26fa110ca0b13ae25cc4e140d78d820a8c11982ab060e0ab4210804b0092011402385c30c5a14c42f885ff044215b44e188d51372166438e87310cba1bbc48388cd119634ec096920110e23e2c3a7874b0aa619042739103074a26bc1eb82a901ae391a183c2ad141626fc27082a30b86011402580470b321bbc210862d0bfe280c483865d1a76480443342ab84660c1c4e982f90556279a188c04b008e13a49918a030a5e25c4083874712950c1e02f804b008e018c183862d138626ac2748545137214bc991874712b6055449e430785562e9c3918233055a012c0248045008e0be44eb86af03b210340e1838102ca257431689cd0a62464c0aa833b066224fa17cc045008e07641e742eb8096011c316932309d215ec2be852f130e05543a38938855b0114025848d134a0aac4cc80450096123402280470c5a17fc0e1816506e2))) (q (q (ReplayFast.packedGroup 6 0xa844a384db09aa027476a90710b1a0d2c37489ba8037006c0e6817b02fe00740ce804b008a011c0828d751d62368c7548d2f00fa0314078812b08ee45b405a401d803205941c0804b00920e1c1c28337126d006e025804702ca006c2be8526803710340b3815300be012c0238063003600742c5828c803b006400a804b008e032c08d85ef0a4d006e20683810032006c00e80730236032a039c01d102e21b400c804b008a01cc82b80cb00773f0c01d40738b86007400c877301961e4c039401d802a012c023801d1fce00b4302401d9032234c00c80150192271c3bb89c901ae2ea4773801d1395035e02485971f322652064c81911a6205c43680491f8603242ca89991f321ddc4ec40c99032234c40b886d0a99006e20683810032005402e8049008a011c030806301ae006c08d875d03f242ac1098e531b663504706812d019239ec37484dd09b63d9c1634213803216642ca89991e8e0db40f5892483f3006439c8155059e0d843348fc10b2a0b8208dc38106e2279c40389be81af0db41b7891d11ee0844065c37113a5006e2e1801b00e7006402280470022383c7738db5018e1664096913680770dc44d2402d80ba00ec3b48f470429006e00a804b008e3f9a00cc019003600b414d401d80960124371863a803700b400c8015009201143ca87990dd21b5c37193610036007403080631eda422c1038ed507a500b600c8015008a011c01685eb0c0232f2016c02d002a017403184db02361afc3bf8082805b0054374839b008a01ca00cc01924fe00b2041c049008a018415282af04aa4a7a020c56f0ada25ea01dc5e90cad00b600c878f003216ac505802d1386006400a804b008a011c00882f90386275c0a9856d16f2263c25a8589134e3b3c23b8ee6805b076400cc019002a017403185bb113a136a00cc9eb0032275c79e8a0b0ad200b401d805f00824964770404193d6270c2998a068077012c0249103058a27ca016c9eb1e7a282c00a8497005a27cc01d89ff0d06270c29b8a068077006479e8015140e275c4f584971386163c9c684b71f3a269a016c04b009200b4326863a805b005402e804900c63e6426d4019803216c400c842d002a0174031926b1e42137200cc01500ba018c00bcf2109a90056025804501ae00ec00a8233134e2f9c2da80d7005a00ec0258045002a08cc4d38be70b22032c4f5801909420cd413a82670022275c1f78d05015a263c342856710763b6c270818d231635fa00ac0cb01ae00b401d80190096011410980151292005c020808306e2292c4a94083802a035c016803b0032032c1098017008202b40228437055a0042020c68300ba0184163822b000a0acc47d903911ed005e00a80cb01ae00b401d801900ba018400b80ad058e00141598909128e41c200bc045009600544a4843701ae004483d8320802b032c06b802d0076006400b804104660054041898b0d3e07e44c54041802e084c06580d7005a00ec00c87650d0625fc11480151caa1b0c0208591070244941874015802a25e2114c21301961d944bf80d7005a00ec00c8c07010625f2109c0d7005a00ec02580450032084c11485b517cd08a60258045045226244bc42298c8a08aa109c0cb01ae00b401d80190096011421b80170106262400ac6850d4e017c02e804b00920184031899909463934764821305621b2c44b8efb251224ec00a8ef11fb6266a109c6a7009201147a282a513360e043bb86272015020e21b801704ce035c016803b00321a14022801100962f9c189841d093a164465a80830452198a041c6a70eae226444b834f1df6020c0f1928917523f6c10983851006094a114c0d7009601145f3804905620a940d583ad2161088622a8e32802f035c016803b00320114008805d0096012400b8061058e02bc00282b31bfa23b41f782288197035c016803b003201740258049008a01840658221045a0b1c13a8005056614146fe88ed1f220a3c47b422d81ae00b401d80cb0032088411681d91496182c191c3710af90a3e2d282f8845b15fc116804b008a263c4e189d700ce16442468be7134d08b62bf828f045a1d0c645428f8afe1cdc1b8828f14962572147c5630d063e3c14786f7218625ea147c04b008a1644246895303b20e3c206422d809601144c089c90dee3e442c8848d1335088600c83230442158c2c5857f1416262c4df89d3051e0ac4116428f809601240228f451bfa27c44d287371d0508861918019008a0044025804904421ec44c58685045a0ac47a28dfd054a27c44d283810eee12744678ec910ea0a3c976422d8d4e012c022822d134a2f9c3318591112e3bec2618fdb12963bc44f8422d9caa08b4020859113a60e0496589be8647006402e8061058e0014159878f1211032e06b802d0076006402e80610b12032c19182c7000a0acc85589088647035c2c480cb086e011400887b121be02b4190c9a5055b4384114422184ea1ec450540cb81ae00b401d8019008a012c3b280cb1292269c5f3859104ea1914110427580ba0184163890b05660012115c05d0096011403082c7000a0acc4a488ec8453012c0228d031a09032e06b857b008a012c06589490452264a065c04b01ae00b401d8019008a00442e184370b12032c4b7899501ae08aa065c56d1db63b3c60383f5019612a442387c106a108b62d08e548033) (ReplayFast.packedGroup 6 0x1b04613409784aa02d2014c5631f522e0c3b9873124c60e1410b88d10f460dc4612858b012600a415685db0b1a025c7d240299f52498c1ca8563057e024c5c18385042e0dc461288cf108614c4094809517e2165c1619141039a16345e191b120d60f54058852b03821c5c27584ed02c63e8410e802885873ea4931809517e22e0c1b88c25093616345e142bf9f520afc93142179f52498c39882bf1ee105a68638b46812f170c79e87990e521a4404b865518461c84564911d0f161b9461381690c3a188c1dd8c230e422b243948771042e2e0c931836f05a602ac52f421785aa2d9c4fc82ff0132060c192836482d3308c3908ac9040a297c1b78f2e812f1a441618c230e422b240278a5f0f161ca45ed8691012e0dbc7db8b82812f309c61187211592498c10b910d012e0ee40b48104858744745648721184504961f685a70556049429342c184460e541698fa0857f1aac3578c1f1f5a2fc2156c597012a2fc2155c5a70281087e0969037023d05061f6821e8173179c2fa85f90be202e2008c011028102e600880b885470044329429b8022191a029c01100a501960088064806f004401b404d802201320b6c01102d90a3e008917c851b00446624283802228f20bcc01102f109fe00892fc84eb00448b8425f80220afa129c011058509260088ec484670044218422f80224a5a0bbc01102ed08b60088f48845700446bc422980223f42009c01100250856008882281830044060421380220922106c0110c7d07e600886fe83c7004462241cb8022360a04ac011012905c6008855a827b004499d411b80220a0a082c011103d035e00889d0819700446b140c980221312055c011015502d60088d5e81470044318409d80220b62041c0111ab901e60088d5a80e7004468f406380223422030c01119ed017e0088ce480bb004444a404b80220da2024c0110851011e0088f50805300440144045802201e2020c01118c500ee6d88d910bae36ba016cd8109c636c200dc71d0d061d9c4608871118621d4443860d0d4a190c3158c130e664af498c801b01461b1c09e841b24a219ac3d981e30419006e35286430c5246dc36340198d661a0200bc8790bb1005621a91c8802300442d58045002a004400d804b008e149c2fe81c28023005c0088019002a0174031802d0b1a161426a803b008205544dc804106ae006400b877318b6006400b8011005a16342c2805d002a018c26a803b00820e240aa81ff186a2732020c019002e0044016858d0b0a017400a806309aa00ec00d8773070e0104049895b135616544dc910d0555010600c8017002200b42c6858500ba005403184d500760e1c7d4896112a230d44ae403b8092250449e8939127e30d41c2859f126d00b61968010803b0db407040178022005402f805d0096018c00e8ed50a8a469c26a40118036006400a849700ba011402380630022279c016801713e21aac39b803b008213544d285970eea23443d1839522b2070460481cd129a1772020c019002a12dc4c5804b00920114824849f019225c415189d30582242201dc02d002a017403184db072a1b0c041401780ba012c024806324b609fc00b402d802200643b9894b070e280c01d8155071e25c200bc6bb09b500460088017003b018402f83550092011c884401786e2006c00c8015008a011c00b8381070e07040e5893704be007200bc0190ee61e54030805f00220d5400b896112562b7a00bc01b002200b4020856300321dcc3ca801500ba018c2b480730aba005a039c95d071e497a020c9250ae6246a016c06100be00441aa80190ee61e54025804906f6038448687310e3a08bc8658b491c863a5c3a689290c82189c31d8926802300b41ca8010805b0044169874720b90076024804500c60abc18f84868023004435b801500ba018c36184da802300b400c8773002a40948c68011013a0072008c0450022005402e806304ce0af41f784dd09b602b463f8f66803b00744b8837d11d500b612a802c8077017c024804700c21e541a98fcc805b007400c802d00e625c2016c01d06fa0cc200ed10d0037006c2b1802d003a00ec02080b5002900ee00e802d003600ec492891302e224742b2891a80770074016801b0076032c0b2896101ae2eb44a840d7805a00643b98aed0a49032e00e802d02ca00644a9896112da1cc46838343119a21c4441895a8083032c020403b8076006a065c171214901065528970803b00b400d8041003a0db449289310ad2059c48e40c984aa0af435b9024803b007400d85630e52436200ec01d008300b400d8563002a010404e80b5a3a23b540f586df254902761b8836f121101ce5018155129500ee016803a808300b400d8563042200ee0b390a4805b006c2b180150096011c2d5803b0a4e17ec016403b8b56006c00c8015092e00ec02089a50c5a14c450189bf0e621c7c18889d30b323e9477e40418c5a0594191403b8ac6005425a803b008201cc2bb8f11135501ce00c82eb12f900ee2b1898b1e224e844e9401d86da0dbc46e401b803616ac0b281670036054c00c801d00e600ec065895c8077164401d89710f4e21fc17a896b1af605d413f893680770e14446886d0b7a00ea039c96106e2279a00ec01b036e067c00a805f00ba018c2de8947003a135432d9070803b1d7400a805f00ba012c023806100c6)) (q (ReplayFast.packedGroup 6 0x77a162c0d300090b0e2e7864a855f1cb484042ad828e4792011c7590cbd007e00f802280931a840248cf321790a666c282e91d450a1680b8f6084ef165479b42698e1a1c4c29442598f2a1cfc3c2400987ea0022111c7b91052088a01bc0370c0907a61209191233e07a435b845e841b083470d8f670a3d088e1da83f3079108863628e9084330a448e441cf8f8647b20d7c1291fa905ce15e84d304ce0074525861b0d821e5c0d781cf02e62ecc5bd8bb102d61c8c5c44173803a0af4133837118ee30542cb849b070a3b7c7568293052a06ac0db8e4d1a7a05cc7048dcd04f6413471987c506da1fe48a341cf803a08645f441af9496007415881af039e230c45d88751df608845b08b6f0d0609ba110c37104462fbc5df83851819073e0d78a4b003a0af413382b104d209641118bef177e0e142cb92751d5a1dec76f8293052a06ac4678e4d02e6382443a827b039e0744110865884d32dbc12ccb87042106be525801d04d2226444b87a1108209640d78b7f215a2dca0d7c83d094632e43428a4b003a099c0d78d3d07de3cc42b891f0835f292c00e80b1053206bc2cb8bb9012e3b1a12cc01d149609a444c8277094632d465b868504b23ab4142841d06b20d3a142c38506e2306a13bc6a70d52418c11142698946292c1588663275e3a643538c650c822e04197825916560e0c7564259894632e400e826705620a5414b8d3d02e60fbc13b841b04b222649d78371044509662518cb50d0a1d6c41e84430ac615d4111834f06be37340be81b716ed088e35386a9183505ce8398d0482db10743548685107e210c43a866b088641ac134826e82371af41118ef11e660abc1f580bf0235056e0b9816c829b056c0a642398b7a4712035c75900d508ae00e9172842f3ea45c742038b4e0aac8d941e18b861a9c20f81eb03c105be274816f002107ae2b3856b0125040e12b92c281ff03fc081818e803b1b0400e41e1842e03a200ec2ad253a007430d409184720242017d1b9031a3e5a00ec2c31e3e00740178ff50d3e1d74394832d0ac60784101828504b607ac5a1838d18ad07ae52581ea84071ca43588e35117e0af422489d483d70b9457484e10eb207ac1c688bd16a6183427841eb86da2eda0f0cff514963baa017c2c7005d00d61a3820315e100be7db8ff50eba1d1c0178b8f26e60db49688ad2805f4dcc01780350e8e3fd43ae8bd903c24b4456e41e19fea00bc01a8c05093615c42e1938d0d3e0d0c394832d201a21f42ec85e10b2207347cb818525f100d62e1938d0e8e3edc7fa84e10aca00d40f0935510ca21a449185590e662f920f0c56509c21d6434f875d17021ca449192d118222b1c3068733059a13c201ac71f0b864e3476a858d015a00d45c0836d158d00d67ce912d100100be7fa8c57058e30643a3937318824d5443588430b262fb44918c6f0d5a0b1200ec2c304560b0c78f803503c200bc7fa81eb065200720f5c38506da44c446588d11f161e8c20986410b864e3434f937304b207ac2b185d9092e1adc15e8bc0858b41ac35b82bd072a445a12cc2590aca30d48f48aae84b32afc70f8ab283c300bc2ca859704562c841b68747157e298476a81e084570b1c35a8255117e0af40608f41271d00d678f82c30d3e00d42ca859704b22e5c1158c0084b3096401785c3271a1c7c1628a4b02962bfc1a091930d560b3e0608174858b3edc1638b7484b30e041c38ff315fe02545ba403585863c7c01785c3006a292c5cb938d0e3e43cc57f9373012a2d9470f8b7483e71cc48989149110500d61618f1f005e1a7c2708565006a3fcc29a912924da08ac1c08c35258a3d9487786f4806b0b0c78f802f006a07cc1c08387160e025412a82bd16fa11ac8738e9483e7159461a888d16da21b416291e916f900d62b284e10eae170c398938d0e3e3d9437a8ef5085e005c32f833b0686214445583a5059213dc2818c35021224bc1808910805f00a401a82d504b20ca42b385951fea1adc52588bf057a0bec0f982eb012a0b3c5b98843005d0bae54f8f2505d50b3e04a8395059e2dca175c72106864a0457e9131119a202c40882ef231631ea16ac03514962e2a01ac0290b2a1d741c2888d10da22049b980352722137c16a801d05b22ccc15e8035003a0b941c2856717ee2334408888d10da4e4438086fd0b2a0bac19d8317062a138c104869f03d61adc12a8f971f8a4d8431c818b037e359c1d68d5685d71a7c47c81ea85ab0ca41b682d485b31d1c88a42d59fea21bc5478095072a2af4167cffd0d5e49da12cd373042108ae0b2825904550b1e12a82bd072a030c7fd42c58b1a4dc2161c6c10b8626a215fc0ff022d0ab636284a484231b045e780351f522d8a01ac3570ee6492c15f80350c8208441978bc684230afc01a8bcb0c860ab45e4403597961cc41c288710d462ac41568bcb0e621dcc5e48f7313fa233c5e68875006a291c108939d01721e6215fcbcb0e621dcc1ab924b070a23343bb8f71178e1abc7d68bba855b0afc156836d15610afe1b88bcc855b1dcc1ab82bf178e1cdc15642bf92461d1492542ad8d2e2d8c1c2875d0ee607ac2c285630052492c3a3911509be12e404a8bba842f159c20f84a30aa103e6511815514c900a67d48b83005203e4612821714be084430742179f520dbc5c140f99f5203e2014cc230052) (q (ReplayFast.packedGroup 6 0x8c4568f8b10a64d541c583c30d823b542c6929d158e42ac38a87988047023476a801d253a220c7fc833b0c823db40f386c12226096a00bc71f271a159427086f51eca1cc42ca802308563bd400b813910a222ac24b80d507164c6c2818ff907860fec07a810b046e3f4c3e889171f95009694e801f0d3a3c7c76a86c1004a02349c6871f15ba0dbc550805305ae0f32029c6af01b62afa012cf1f0502038200fd29d174e007c0128f1f253a3cf436087991062014c9c6871f06de0f3c5b281751c3e1aac5ba82d7012a2bfa029cf1f01a1009600f929d174e4aa478f80251566014c3608adc80a7038478f8e1f157e014c04a8d48804b3c7c140401f804a3edc00f4025803e0eec2708389004a30d49c8886d11a216541c28fdb0171009601283890d82007c1dd868d0456093c0358831094901ae0658aeb00d6025456340cb811a31bc03580ca804b0dbc01240cb812a306203bc7331105017e1ca8fa1043a017c0b180bf17a100961dd801f07121b0401282c102e9009601284e11e3e01dc4349041012a0cf203bc87110aa1d1c012872d253a07ac270807717661a445db873309dd01de1598200804b138461a859527220e1443682c10731007e360837525520094397871107760e241ba81e1253a0c940f584e101963cfc79e87991db24e342ac886510d2393c95d815301864b9c3ae869700ee1c7c94e938d0e5a4ecc8b088ad0786214c8458a090a061b8c372813d0212007c6fe40cb8e5a4a741df8711230a0c1495f8991031a475413f8c73271a3b62012c3bb07120dd40f08325019600944b38c6e804b4a7434b81eb09c21d740128bb716164e348b088650786393c504807702090096346824f00d6393c2de80c300ee0414012802707d205da082c01109da0412100c4a30d1a4a740f5841f0eb21a9418e86cb049a093c44c8f8b107a4aec9aa84430882054c04d83c321fa1d745c0935f14121404100805f00210c961dd838906ea078419286c11db24a749c688651c9e448c91f8f3c864b1d0c06541e189c24e4443688d10b2a30d40f083251fb6153c4188387169d0dd61c483bb09c200741e98595272221b446883d5011a438c7ed81e10a9e0dd45a743d587120f4c1dd832501c10f4e1bc86c104b5032e34b80ca87773ea41bc83d3253a2f141ea877306960eea1eac36f0d822dc21e9c36f15350f4643a8fb8879f3c7c3608b9a879b3edc548410d81e6271408643599d6a38441d38004869f0d641a743c9826604dc6fb43c59716023454f422b84562ab21bac7290d2e0dd21ddcb6d03ff07fc5f643b9955a2a7454d8e1f153d0ece7578eb50b9a37fa1d7c34d06ce49ec4958ca9251d0ea61c08905025206640d0818703b206247c28f5723a244e430d8285016e15a46a18d0f06fa0fba1d1c3811c1e27841d292b11d450c76352888f06390e664688b5480d71834356806a86eb0f1431990b4811b1b041b6808d0686007478f929d06f23ea451c8a3b0dea28da048c09504ee2ce2046c72906860074172929d06ea02445d3938d11061d4439787330c823db484581e7078602342528fb70a3a22f2046d29d271a3c7c390836d173605d4400808d170102461ba801d05ca085c76e87470252046c1ca8c390e661a8c3208f6d03ce02449b643759f520db41ba4397803a29a21bac8ad06ea0f0c4298f1f0e424a745cd8ba5171e0e2e9c6856510110dd6394801d05ca33741ba836d22e50e2694e861a86d34a7439490ab0a3a1e62140c36d1f520a021b3cea51b8a1524751430f861e278c70a8ebc810b1adc042415582aa28e2140caa106f2007451c40d186de2e5a05cc11b02e9023e04785e70009023e04785f50009023e1b3808f03b204a4026408f83b2162c2c480b90b860d9c026830916961b140c1818502ca277c068836905ca3c2c13382812352185c04781d30fda405410f8d9919a6479c6ca408f9bca362c6a8808f1bc10da606889df06d2362c1c1cdbb1aa10da60e987f1109a087c6ce8d991b36100425884af1a9611bc1db8d9686cf17c400240b9817200121b0c6c10f250c6e20f831b16f10d7e74f8c76863f35fc75c84fb1dad0b5e1c38341232508be056834d1ae20c7a0feca8106e20df451b409985ae49c40fe82ff047a0262081c0351ae21a8405680c9020608ba1acc33b075637721a8c34315b50d3e6ee83a11cad0c3607b830c86974e34164c5650e3e1cc42ca802309c21bd41648ef506760c04428930c82ab0554512433d9736164c5c0433795fe2c042ca8b0a866b0b848ed905086672c8c1448b430b262caa03bc6c300ed0ca639885950b86138474a938d0dea1c7c77a842f002e0e941944331809a182a15ac2b51b6d0cb61a38349008908a60278229080d0b7e1aa8fd725c909766bb82ed1c41046e08d8f331de2097413082df1ac10ca661a92b684a7094c94343258e6215c427085df272101b6362806c864722c48e442878b5215948c5415d84aa0a1c337815c864315dc2b78028863f38b41a940fd828e03f218bc6930822106423043158d261192189cca1189231a45f74311a4523d8200cc75f00310c3e4f184f90e550bee2d5860885f30fb40a082a085eb04a414142ef83b216ac01b40f981f228da175c0e503f10126056804882df1d840b742d58f124352163c09522bd046e1ca811a80ef490c03b41df8eca) (ReplayFast.packedGroup 6 0xb6c1b240f581ea0e5a0f6c44517c20c1c1dc416f86721c741328b9b03da2dc4477857711862304609887510e205d43a1922b0d7a2e0423c853f0b221904859832f07d62c2c0b7833f0125099619c871d0ada4d1446088bb10e23ebc1328b8125b240c479a81530b222e940ec92f922162c2a132c3390ada1c749a288c110e2304c0ba912707da1d2c39a923283db0ce42bd8583175e1ff45d2859103da2e02073c419029e011202dcdb5001f003c77080e71d66068c0dc8ebb1c1e350c17080c7271a0994200840507ee3b6c7748ecf1f26016a132cfef1c1d039e00781290246039c1d1400f8252170c7708475034a06640d181a10f0e3c746e88eb31a8602041d48d85026e11dc299847b08e60b94007834d04ca3a8a23dc357070a2d7223bc1a3034a1e1c0949283021911d60948123227606f41d18eb288e703cc4e2931c88e3059c0ca43af875e28ec1be8396875f0dc407a400f801e0eba1a8c00f06a10d7e007835e8623003c1884127801e049a12cc00f04b111be0078fb4829b003c0a640df801e037a236c00f1ded079600781e488cb003c6354463801e45e2230c00f1ec5117e00791fe88b7003c7954457801e4c0a22ac00f245d113600791f0888f003c7b04445801e1842221c00f15cd11060078ca68877003c6164313801e0c4a21cc00f156910d60078c748867003c4784431801e203a217c00f126910ae007879c8853003c50a4423801e4a3a20ec00f0f6d106e0078f76882f003c8334413801e4192206c00f20dd102e00790168807003c3ca4361801e0d821fdc00f0f2d0fce00789ce87d3003c58443e3801e2dfa1f0c00f15890f7e0078a8487bb003c5f543db801e305a1ecc00f17690f5e0078c6087ab003c62343d3801e2aaa1e8c00f18a90f3e0078b98879b003c62643c5801e2bba1e1c00f18850efe0078ae48777003c62e43b9801e319a1ccc00f16bd0e5e0078ba28717003c6364389801e31e21bac00f17bd0da60078c0e8673003c5dc4325801e31c218ec00f16ad0c660078c1485d7003c60d42ab801e2fba154c00f18ed0a160078a888503003c5d8426d801e300a135c00f18b1096e0078c5084a3003c57b424f801e2b6a126c00f143108fe007858e8477003c5df422d801e2fa2115c00f17ad08760078b1a842f003c55c420b801e2dba101c00f14a108060078a7283ff003c52d41fd801e29ea0f3c00f148507860078c3e82ef003c59a415b801e30f20aac00f186d04f60078ad08273003c533410b801e2e32082c00f17f103e67cb861305d6482207ac00f26fd036e01285730aca003c7bb836f1731035600791528127038406a86c10125035607080d522422a3a06ac00f01c2035455587311126036c5d393050b5607646a490b7153a03440ba80f5256a2a6a07ac56d0d122de46c68f9a81b7003c06a8aab01c21cc43b983191a9213a47908225077103560078371245d034617c82ab1f32448c09182a3047e08b2049caad1532041c569401b8c0a08543034013801e28bc0098093144e4c14512856d1445004e0078093144e28bc009801b01a2288426084bb06e228747b5859f1dda08ea068c00f145e1b0451880131456024c5138c07260a289200dc00f145e1b04518801314561a0c0498a270eaa237c4719305144a3e3c51086c3011a169c514801b1459004e3608a310126289c00986ab0d5e28a451080cb897e02361018f9907da169c19c4013801e1b045188093144e28bc9828a25145a1c74398808d143e3e445718a2111763bec7b88381002502360078093144e28bc9828a250d260dc450e896901b62884046838102b5023600786c1146228bc2cc808c81271b040078a31019628949158a21145e024c3918a228197288c0078a310b2a28bc86187311459024e0078a2f02d63c8450f408d84d6288a029c00f0509009600781fc8047003c785401f801e31b48bd8174803b003c3db92e91eed005e00b8cef04da338a00bc27304e2384a007c6c1253a186c01283570046007c007801d0eba0e14446886d002e014c76a821101f24e44035c4df05b1014e007801700a600745324053803a023450840178046007c0128385001e007494e8c3506da014c0708a0f0d3a163400b4053a53a3b541a581fe804b008c00f800f003a4a747d48a41011a28341a58a368047007c007801d1e3e008c7d48a388047007478f929d14d629c40468a1300523b545248e1f14aa0d5c04a8154803f003c00e83971e3e29d494e8a7d150e02349c68a1b1daa294c4328a5d012a003c00e8a871f523dea007c01f001e1b0401182171daa093c78f929d0eba00a410881eb0d1a3b7416c82d3023630e426f809500be2fec2c88a8324d1008e00f8022801f007c007802386de0092007c023003e3c7c01485951f52014c94e875d1daa084420f81eb0d1a01ac1b7895912aa2e2c3988093111a2fdc7e0886d119a410440888710d6e137c37c870109ca139c16c8afd0682113c7968641041243e40ba820b14ee094400740939e3e3ea4014929d03d61dcc1d092811e26255a035cfa906de2e22029c01f00461a9c78f929d00a63b540148211083e07ac25183d101d1014e1bc836f1f522a7a012cfa90789008e00f929d0125007e00f8ed50552007c76a858d004a4a745d3869d003a023400b80230e5e1ccc360836915d5008e38f808d253a))))) (q (q (q (ReplayFast.packedGroup 6 0x2369578022810700bc1c4407787f63b7a033c3b70e8e149c208909c809f10e42b7857515a900be7d4802f0106023436080c106e2186c20180a700ce16440278307171e2edc2b484e1271a09945d98077066e4dbc8b040779fba1ad45028035008a0f9425e8263234d013e017861b06e2020c0338591014e48c4027808d018216540148b970ae64e343988e1d16921d3c9d9833b15fe27b4122874705e9019e017861b009e0234060837100ce028c3d5816e80cf029c017861b06e21b040418307171e2edc0338ef9271a46f410588ad04ca0eac03b8bb3047205d2053c02f0c360dc43608083011a030404b80a7060e2e3c033816e814f1b04017861b06e2020c04b9231009e0234060837d014632941858b72814700bc30d8371009e020c0148b9703e60eac43d409784ee0cf2017c04f0106023436080c106e200bc05a92310146029c117820b0d12025c07688c3118222ec089883f10aa21c47d78efb01920c1c0a592a715fd03262c8820b249e03245b98afb09c24aec88581530a6207640268ae0819316442cc845f1616442c0ec85310535029e1b880c10d820234041804f005e02d405180a70b12082c06480ed8d1203b45cb8b8b173a2df2064c08306e21b0491880c1011a013c01780b5014e1624105809711763bec051811301920c1c5ba873122fd032645d8efb1182215434482d301923e6c087817526720b52064cb8f09c20d72053c0a324620cec0ec80c90416029c0818113972e2edc2cc8b7c819300d450280ad01924d4c2124103a4621a240538b9717160e4c5be40a7812e23044388855118620fc34480ed0b22029c7cd87311e06404a053c307014e2e3a076c689224a0c1c0338b8e8147158c051822f0206044c0ec92c0816b02d41b8808d21be082c3448083014600bc02786c101821cb43aa9231012e230442a80ed02820c1c5db84e100ce16440928175243e446a0a0c3710d82020c027808d21be028c1058689246203b405a802f06763e6c0ba8141172e4c5c88f414181821cb46528591024b3e641f6812502823d4c7f640eda4622e3c7cd82ce816b023410280c0814f1a2439184e1063500be04680c1005e460c1b0402f83b200bc0608083011a0dc404c8063014500be0ec808d0182029c05a85f1005e013205ac1d9190e03b4053c1d90b12013c04680c106fa0d8464380b51d1a0a5469683ef19f2029c81f9350816b0d84643804f011a03041d58dff1926095414b80b482d7150c2a0824881db0af404640999efa383a04bc8ef15c600a2027c09903b20e7c1d08083011a03041b8825501da0af415c81d906c2324c02781750d7a025a027c625009e3c2420340ed9f66023c6f380a38642082a04cc39f0d82100c002808d057a186c1d0808301820dc404c80b72502028c9c68bb7070e2c1a051cfe50b2a2edc1328b5881330aec1698a0504524c2a041c08d0d82028c1cf8083080600140b382bd01da05aa041c08d0182020c0f8809882d71914459817281471b041b881f7176e4c14168872303ee0234051837126e6082c1be837105c205ac9158b7c85a30f1c0fbc08d01461b04060837d06e20b445c781f7260a186a0fbc71d0ec20c2c0fb8b72861705ac0b742d1814602341b882d10ae615dc30d916304150b46051808d01820dc402780630c82193410581750d121ccc16893052719028e04686c101820dc418580a317662e243c4913111961e84477816f80c6082a051c30b011a1b04060837101462e3c96d89fc81471a0c185871d06e21b04051876711763bec0879305271a05ba051c3710ec2023406085730aee186c10580a3084e18ba185c3710d8203045db854f24622e2c1859305174d0c2e2b990cb1f7a2c1a181c4091d5902361be8371061628ec982837106fa023451f80250e461b04522868306060cbc2b6876711763bec944837a861703041be8371011a28fc01286830d8229145c388bb1df64a240098fbd012a0cba046c6c106e20df45228025065228cc34488ef11763bec1858a3b260a0cbc25f808d19760dee04a801286170094360837106fa29141948a330e460c2c0b5922b14690ca61b8837d004a0dec51d8f2106170dc41be830b0d8a23a43608a4511ca0c0c194914e86f70dc41be802506161b04522857b060629042708f071eca16447a18a34861715cc2b68577147628e42bd820a846b15cc2b4802883bf059c2d940c186e20dec0ef8235041615bc1d484ff0d8205347c88a9d012a030454581750616038211ac2350d823b1a11ac023075213fc341837106f6077c11a838715160fdc3419039012a2a7211ac3a909fe1a9c1b8837b03be08d41f58440846b008c1d484ff0d060dc41bd823503bd0fde5518235a1be2a742cc8b9d04690fae29182348753008c1b8837b07524dcc54d43a9875205341b8837b03be3e4454e809501250ea61bd86b31dde024a1d1c18f08b2064a1b2c7b9067f1f6c84841e583ca00a200ac4c90029077e0ef8aa084170d9419f8af904163ef46d643658d822dc45b283a3067e2be42cc836487472d9410884e1041615b43608b711e0e2db21b2c09516c10cfe19f8b6c86171c749a2830b21950cfe105833f06fa28ca19fc33f04161c743608b71009e19044fe8f5916d619340ba433f9b5a082a197ca39146e46bc51a430784d60c1c1b88b9a860f4ccc1bd826a85b7) (ReplayFast.packedGroup 6 0x1140248da513621f2c3e687c10fda074c7e48d31036a0ecc14690e8809337fc06681b1035a3ad469882c31d5a10542078eaf07663a9c27d815e808b009c0c28cfd1aee02d40108dff07563a3412380451b4a06c40d683911d6a34c407582c31d5901160108dff004e061467e80cd1aee04cc1d58e8d002a0b9405a89b10f961f343e087ed03a602247e48d30804f35dc05a80211bfe0eac74682471d66065c071802700c20e4475783771b49009e7598167002a44e405a80211bfe0eac746824705ca00bc03a84e31b4a06c400d801901ea02b420e4021802a02d40bf817d02f63acc67e8d7705fa067c0cd819903963ad46988da507e209e445383031d55005600a817b00e6016200acdff07563a3400a80fd009100566ff83ab1d1a3d547ae80df0046095c0108027016a37fc1d58e8d195a011488382fb0b5600dc8218014808b3d740118257016a37fc1d58e8d048e32b422080a1076645740458eb301d6017402288b11bda46ea050c0b51bfe0eac8838e8c811306d406e8061076501762208dff07563a340118257016a32b488383b3011603ac19183e680b3008c133817d0336032467e40499aee02d402482e91d1a40040398023009200bc06f836d079e054c02c92c1021601741cb4059816a01cc011804904ba09ec0cb836d01be082c11f80b500e6012412e8d7705d23a34120802f01be0db41e782e702a632ac36085ab0216053475a92bb0b3221a421d87491e1a4a540b1872f0505012603980df004600bc1278049030a02b475980590ad604f2024c07301be008c13381531aee33f40248dff032e04cc06691330fda022485d823e8113037c017824f00464b0409e83bf00bb201c482814c8093022474680df004602d401781cd00ba05fc0608eb3014a0584024408981be00bc127802304ce0eac09a8dff02fe3acc044843701820efc2b281110fa21eec050819b1a61022606f802f03b20292039cd77005e3d7489c80731d1a0eac1748dff02fa02248d08422811302d40179255250a0932039c0b522723d740178247017a081c12e824d250a038c044898d0d2601cc53140bd867646840b440b5800a02f467e8271016a463c6ff80031d5e03240d0819b1b4a371c098836511e903261f78d30817b02d48c78dff00063abc002802f0316061c0be8eb31aee371c27c91570f961f543e08863017a3ad40d482dd1a6103060ec8dfe817b17142a48578816b03ec74640a7a68e0642052c217049e159c1df40a38946128411d408f8dd6103c376408d8d6a12f413185ca803344ec10a8b7680070764867934f03ae00640518905205e1cb400186f300c210445ed4003814644e40eb833b0a620734047832d1f7a0b4c7d0841104120294017861b00060f440f0838907b2159404640038e5a000c1e1826b0e3e3cd485482eb22460c92001c6a7000600a41e7871f070a464a001c6f500060092052c61b0a9e00bc0ad82a90696096a046c3850119006600c80a3872a023e87890ea811b16548724059824e015e1b6820a8017015c0058059005e0e7c029800506c21acc8694059869e015c89c834c80af3edc1a78057069205740114057801a002c1a7805705b602340c78017073e016466c408d801a002c1a7818f055a00bc1cf81e706b636e202bc30900ae0034005834f1f6e0e7c046808f06aa38b4011408f801600341cf800500ae362c017834f05ca36ec6a882ad0306079c8f58471004a106c1c285ae811b362c66c830904ce0de413980231bae0bdc1c1405780ae0d3c03781ad054901be0a1823d2431015e005839f001a36e41ad8c8f19b200bc1a7805721ee063c15682f703ce01661398dd680af050c1a6806f031e0cac07f8116802f090c8e9400d8742002e00683ad00160d3c00b808f115e065200bc00506c20034005834f000a005c72f86d7069a3bbc2014019880616fc12c4017800a125c00b85612352469494c8022802f00148f983611cc21b6c36885d7085211046058f4a801700341a7808d19de0334002800b00320d843718e5f002e015c73085d70c35015e125902d01cd005e3628cef0b86023c731843d0962212480a80a526a6005a00cc08d001a00140178cef069e015c72f8361235246948e183630032023c2338e6326a610f400b8202803300141b0840300321a4c1d785d523d6077c11f4057811a00141b08059099e015a02cc08d000a4aa4017834f06c2015c36084d1097e17ac9828457065a3994230859908d9015e1b086d721a6100a005c08d001a001467780cd192e1cb41a7800b05e20d8402c8e6707f2101402b4059992e1b8c72f840107ea015e7308d391cb9002e02b8cef05ca005c70980591aca07d4003800b2269016670980590e5a0b9405187b90ff207ea051ce1323ae36fc0c18e630eda0d8472f86e3244d02361d6800d869e00341a6808d1f6e008a046cdff1f2e0d82006c08d1bbe37fc1b08f9705ca336c0678271005e1b041ef81970ac6354c6ff83610d8a336c0068403050a10cc2e1857f0bea1cc41e48139040237d47419133109212ba046cddf19b609c41a782ad011a1b0417b8dd905e61cb4172802f07be336c0518fed0026376c4378fa710360dfa051c02f050a37fc20183df05e61cb40a38361068e01e489c81e70b86051c648930525f617b47d082010306180c6fd85990a8234e40ff80bd03b5)) (q (ReplayFast.packedGroup 6 0x1b404883850b8603a4017803908262ea43608fbb119e05b4039826710ea1d6c13782b125d2007405c407384da0db41f0807307b505b61c285c308262ea44658f8b06de07fc9aa8200807303a404883850d82170c7dd802f02da00e40618d3106de081c20d81ef07de3acc756845919f905b605580e90d82170c7dd8057047e10742518edb0442477c0e440e982ce3c3c04883850d82170c7dd806d005e03a40b6817100723acc2c180a282e300bc04880e9070a0d5c36085c31f760114051839508d905b62b8836f00ae01140ff40e981220e143ad86c10b863eec2cb8fab119e411c2cb8f21017312842e18057242632d40b640918d82170c7dd802f1f520ce404880b9008a27dc02b8215085a05c425183e31db6165c2aa8ede81731b040178fa9067201b41e784e10aca03a41f18e951c061cdc05c83e881d33ea401783cf0122099c36083390b863eec05580c300ae107c07440918d8200bc7d483390b86079c0118203112e3bec94483e91f7a046c04842038d0e0acc3538fb9275e09bc24b805713d20f8a074c685079e0e5c2ca8567094603a441f85bd125a0fbc6a240ab84ce030c36092b51f76080a036c0ab005e01b409e8a4b06da042a055c23300db00bc05581050d8201b404a8310815701b40558024842f1b041e140ab805e01b405582118d820c42055c0ab1f7a00a2055c2d3005e01b408586c107860e1461588cf10ea018c055836b00ad082e0ec8856812302445aa406da4da01b2101c0ad0cfa3d9a0fbd1c71b9d01b601c9138808b191405684270b061d840b3930518121ff4384870f008a01b403181f683db07341d184a682ab055436081ed2296111a0f6c6c10406170c7dd815503d9072602b84a30b86016c76d811924260a842de81c9227507b62e18313078608fc770938d0711055636084470406170c3608057094605347dd8fbd03da40b411f81551db5080e36084470d820ee402f86c106720db4128405780ae00bc36082aa80af00bc3b980570406118a051d21301463ab202bcfb70416015c10b420b9f7a08ac10583dd06ea01cc108420384063edc10e420b840608747db820b0b5607641b68019042d080e3b9830908c6292c10183792552085a11dc13d0ad6085a11cc5ab047d08ce7d4802283b71184144859305d5058606e81db1e51028e0518160845f0634878817925f2037c8fc828e845b100c0454229864215ac0f24225819e4d82097c4031d69047607b840300063a340979177023a01fc3ec8cfd0f9a061c5d08d768437174c69f421992be04f210ac20b0ae211320fec5671dcd07ee6c88db70b9a36c207fc0390672079c20582b303b203d40028dff075603fc7464039805e00e202cc0c30d86123428a8058807307ec1cd80f5071e07f40f38381072a0fa434382b30e7200e43208005052e0a4c87c81750c860f620fec38f067107be24b81fd0942128c0ff82030b7a07ba103c28503fa04e41008c35040507ee1b781fa840b1cdc1c541fb83f600bc1cd886f07bd07ee1ca801283ef0afc0c8408d805e108a022c6c5008900de04680368197032c01b408f811e00da0abc157006d03e607c803683eb086401b41f3862a00da030c061006d07c6129803683d71b141774085810a00da032c065006d078e7cb803683bf482401b41db8ce600da0e9ccf1006d07263629240835b481c01b417b9e8600da0b9d1fb006d05c63628ce682df3fec01b41699f3e00da0b1c275006d0586362844282bf453401b415d84be00da0add0f5006d05563628f6882a7086c01b414b83c600da0a1cbdb006d05063098036826705c401b4127886200da092cca3006d045e6b7803682274b1c01b4111a69a00da06bc0d7006d043e99c803682074dcc01b40ff8d8a4b8203cc079006d03f682f803681f73ff401b40f58d8a0d82076c6e1006d03ae36c803681cf1adc01b40e38d6a00da06ec695006d03463498036819f0af401b40cd8dd200da064c4cd006d03062648036817b12dc01b40bb897e00da052c4d1006d0286263803681171bac01b40898de600da03bc5d31d4501ce29982c8809f013c0524061882a0c5a02ec02f0875005e0a3801680b3124415740498b6a452c0b382331606231a01bc02f006d0116350875324fa11a201bc03705020db41e2804907ae011412d86c10552056c1a5854e806f3edc18e804907ae011412d80370b7e16f415483190e723a540ad4037809215847db831d006e3e5402c82a880930d8402e804900bf16ac0ec8019872a006202ec3c500923edc1b68280809316ac02482a90a9e0d7c18e803700b30e1c1c78eb480933ec42374037808a096c01b83190b321b0415440378b22011436082a908560d8404a831d0a9e00dc17c846505de14c416b871f02b500de1a0811903b2034401b84650a62408c37d82d6808b059c02283610e8101162da804509d2089418c930507ae3c84116849b09a601da022c6c109d20aa498283d70b2e089418c4043803e0552013c25108aa0f4a010c13709f6010a00dc397070a0ee200cc2d321f604a43a38fa100be08f41a481c90a5e14a405d855e802b02d40108dff07563a341238015005e059c01381810306051c17b8cfd250a03247598dff036a06b475a801b0032369464f83d50fda07ac7694027816a00846ff83ab1d1a00541728d770266009c0c28cfd019a) (ReplayFast.packedGroup 6 0x4aa405185b5083a02b406d40a38d820004006800f00fa0454201801b2552383c2c8861b19be028c2a385650ad2107401e810b078604140f089651c1621bc1c28731084214ec29c849702c6047c42282271381028e3608001001e01f408a84031c1e186c2da8235007a00a473b83d080fb1b042018e0f009e006c0ca9143036e06d407d8022809f0604025c0411f5200ee30d8023015a015c027836d016d003e360803b001e052400084030c36151420a83ab2769010602580de8077003c86d85090a221b040a4840323be005e00d80ab0112441c88a92b0801f1b0401d800f001a0004201801b0c3625947f880e50082051c00b81f900fa034c06380050056091c958829102c6028a03ec12d007e01f46e78ebd1c723b9407b803104620ffc907407d825a00fc2e98dd11d8238f4774891907fa141c3ee4041a2aa174c04c403b801e0102015c21b1a85003e360840302ca059c0db81b503020e8405c8cfd1d66003c360861b0ba6100c08a803d2279003e8448022801b1b040008403005600340d88d911a9a060c03e8db4801b1b0401580010806186c0068d911a9a00ec0c6800f1b6900ee360802b080600346a680011b22006c30d807d1b6a02c401d805b014203241d683ab000a09fc6d040b192421c0c86d85b5047e02460d681f280fb186c007c5d50ba636bc83b8db0801b01f400786c1080600040c7813f037a04a41d0800d07564ac4746407d8d82100c00081bd1bfe04a47d480fe808300040ca400f8d82100c00081bb037a01f40208d59031a003a020c001037606f403e80b1001f1b040de84030c3616d40948521001e01dc8ae8041012102c63608403037a06341d08d76805700ac05886c1080606ec0008d21037a02e40948123074e0e9400292b11a5902c636084030056345c0df8da500020e846c8408f80fe03cc80a87cd0fca47647df815904ce0b941ab802280571b040008403005606dc0d88d910742369203ec5130381016e2da823880571b0408480010806063c0c9802b037a36446c49079075a001402d90592639016e64482e505da07a46c9402b8d8200040588403038200ac6de83a11b8d00ae3608001080600ac6ff83ab1d1a06bc05a402b8d8203cc04080b10002100c1ad81590fce1f3c5d0802b074237ba015c06f035e0a92000c6c1080606ac0d4819f034a00040c4818b0056369468b8d4d1b1233541ad80f300b500ae3608001031606240cf81a90356100c0158d131aee353c668835b01ee016e718901b0fd100ae3608001031606940cf81a90356100c03e80b91a32016c015407d8b6a1b04000818b03aa100c27188a105ca0ba417687d9202a08fc21b809f00a333b46c78cf880031b040d2819f035206ac0ea84030036186c7ec8001011e01f40288da51d6602cc6bb407d9a2e350c689837700fa34fa028c6c10036100c0ea819f034a023c04080511b6a35340628db10006368481a82e906b611ca062c081026e13e41ad810c80a31b0400d840303aa067c0d28051011d02ce0958286807b00f420e408f9ba236246a783771b9e01f62a28061083900063608403035206940cf81ab03aa061c0838001005601f46e78003073a371203ec6c1030e100c30d808106b601446da8cd5020203143e180b280a3020433d87e70fd21f6c3e3909100a247b2015cd191a2e34fc8e5867b00061f9c69687db061900063608403000200ac68c8d1700b7472c08e402b8d82100c00d861b00b6374466b8d89191a1744015807d018a413c0988dcd000a03ac076820d1baa10140a69015013e41fc21b808f1b9105363ec87a9023e089c11b830906a6371202dc53101020d6c08e805b19aa03140e78101a02a1f948028100823b19ec098833f0fcd041e36081870806186c05c8dc71b4a3acc67e808101ee041c75786f10ccd041e3608187080633f430d811d0a1e1c0c2b38565200a3aac1118ea681ff00bc02940f98d824964409822c81eb039c11240e9a4de077a05cc6c1080634c205bc5750ace0f3a055c66f0cea022a051c0e701f20e540438326812302dc2b2928080ef02341a68def00ee3a82039c0bd047d01b6070803986da0f6200ec0190815006e00e801b007203d4002816b03d5007600e8ba700d9018e1b683e88037006c0484045805e111a00dc6c1008a4c14206801b0072292c12a8063056201b4017807307d20f3c1e992890e720b2c2708727119a232c451873b102205d44fa86bd04124d84153938f037e0f8c07a8599197d01ce031802f00360db422a40458072292c031801d0881006e01c8a4b04aa018c158801d0d8201b4017839505c611ac0398fbb07720e5c00d83bb077e32ac05187370eee0b3402288cd0e920f52039c1d9260a00e412a82b1072a0b8c525802f00e60e9c0488385079e0f8c2cc85ab01ea3842048c6c10072292c031814c80e707641ca8309056e007409480f51b4a087c6ff406380720ac4980403980720d5c011806300da00bc1b780138026041c1ef406386ae017c00e83ae807300bc00e86c11f52008c1cb805f01fd0076017806d0d82170c0488357003a00e40118285088e0e249c6871f11360b041924039805e02441ab801d02aa1b040368045060e00e405582ea80733cd41c4401d8122170c036802f070a03a401c84131752232c7c5816d00e64d5400e868506da015c031824e803b))) (q (q (ReplayFast.packedGroup 6 0x41a47088db71b0e0e948c5812f247a11240b940178d82000400384030006186c771913b002e068c0ce81a71b6e374c6a281312122404404f40178d82001c001800108063ad400781a1033636dc6e9807f02390046773861b16ee3b7c0ea85d1007a3b8a007d0e11a8900361a68030800f1b04003861b001a0c1c2c9802f05d5003636080070002100c00d800922963ea4022400982ce3dfc33b867124c240b40e980f903aa0032003c6c10002100c00d8007205a002493081671fb23dfc0e9845b0ce219dc0d680f9042600360918f228013186c0178416800f186c0178597082e452c7d4846c80071b0400084030c36001c004800d0006384466f8b7722763644072881324c20cd400782e52552138c04b8d5910de060497c8332801f1b0430d8001080644ec5bb80e5102602b4707804f004605940c940038d82003400480010806186c0ea80030022003c68840118d820004201861b02fa061c0208fa900763b9c010836d012d000e360800d0002100c17280031a2236dc0c384e31b0d000e36082e503aa003400484030c3600440c3802102fa171400b8003005900866da84e31b09005e500802a8023186c007cd0f0b8a171c00b8d0a801b0024000800d034606840cc800f05ca00840d1913903323e1400840218d82100c6888dd31d6a35140c380811b0e0d6c2398135026e3a940018ee2801f1b04006819900120004201800f1a22012c773400f801a06640048f850d8206640d18001080604a493d834d06ce3a341838fa901dd003636080090002100c30d8b771ad644ea004c6c1000e0004201861b0012062c0c2818d1c2236f46ac80f3001a364400792a9002208bc2e58e0b25223fc470280211c010046360861b02520042015c6c10002186c14791b9002300bc0ed400f8d820004201818b030a378c6f792f90119003636080010806006c08c84e3038a070c172800f015a08ca004c6c10806337c0ea817f0312335c668800919aa138c17282e905da0142004c0f303aa068c0d08cfd23960d6c0ac87e70f9e478c67c80031a16468c17282de800f1b0400084030c36073400680110012001c6888cd506e6173c0a28017a3be3412003c6c10002100c30d802b0b9e001c22c80171b5d001e360861b0b9e06140e680010806001c2e58daf045e04a40178fa903b5001e360861b0b9a06140e680010806425c94880e524de10540fd81f71b0208fc2a3817901be0b9404e828f1f7e4624182806f13221f2c03d8007207e38fc728883906124602015c6c1030a00042018db71b0e374c07980170056425c9488ff1082a3b4476180211dc500ae3608403030a073430d85cb045e08fa00bc6c1030a100c00d861b01a207b40568459028a151492c815b00e2022a008c6c1039a0004201861b16ee44ec20a80171fe21864054802b198236dc28b850d078204a428c80111bc600c60468ea480571b04000861b039a100c89d8b77082a17248e08db4801b1b0400084030c36003401581830302005a015c6c10c36100c000800d02ce059401581851a22334409d809680571b040e680010806186c5bb913b032e105430c80ad00460b942718d870b923612006c119039a00040e2800d0385005e68885c91a1d003636081cd0002100c00d861b001a003c0048b77220a44ea007c18f036603640748140801b1b040e680010806006c30d80d1001a063c0c983a308a20484042400d8d820734201801b0c36002489d806123a900260e6818d1a220dcc2e789211a09000636084030036186c000800d001e00240c1818d0162005c66f8c7f1a16412c66b805b0142112c22980c901ee340401883fd005641d40fa82c4805704b401f920f044e0eac0238cf8802f1b0400780090036100c0c680b1001a000430d818d0306006c00b80151f12016c05080c907560eb46e2827f0009005e7058dbd0262016c03f9091086e04743ec8dff202a06fc92e9202802b03dc019891880131b04004800f001a0004201861b002e16d411f802b0bae005422c845d08fa0c7c8c54015831e06dc1d08014805710dc6c084e311420b9417487d91d4240541a68fb70046099c05691111a15005e3608009001e003400084031ab2186c2da918b114208fc55d87d9086e114c22e90152096382404f8e251a4206d46de40098d82003400084030012356407884e311420b943ec934f0f9a478c6f740098d82003c2848511080643c400b83ab0011005e00d8877029e052c00b40098d82003c2da823f086e0034201850f1ae63a5c45087d9202a00ac03a80091d3a425c67c808f013e37140da8d2c801322843ee80091a5a06fc1d08e8c805722843ec87ff270e151474983f1076a0f2a007c6c10056003c006840300ee361427182e5269e0a6203bc6c10b6a00ac284850f0a62003408c800f080601f483c85910036186c20e823503a201848508077231607846428d7306860d0409e82d902ed01de3608565060e0fcc13683d10e62197438f88cd21e621c408f8eff0e9e1d2c3ee8dbb068a276c6be402b8d8201f4007800d0002100c30d89651902462c27188a1061e0b943ec8ff100ee40540c88fb7036a008c92e802b04ce400c68785d31a1501f6360800f0002100c6ac8e0f0b6a1b0400680010806186c271918b06ee0b942b985651c164d3c1e883511bdd003e36080010806186c0078e0f00fa) (ReplayFast.packedGroup 6 0x33040354009800200140ec802f003e16ac30385630022002400c83e08013046c00440118ac600bc7d4802d00210036000801b0b56076414d87470252054c2d1400b800200142d581d91f520e1407780191541001e0008543005e00040039305003d001e00080050036001c07080030e62077417d81250176015c98283e1049e16643578218800f000400381dd02a1001e000930500360004017800303ba002c006800725520a6c17d8125007a07942c880bb00ae11b47d588cb1f1600c2006c0051f52024a005c5430001001600d82e51f5200140678022800b006c000800d072a039c0ec800505ca005c0158013006a43747aa800b02ae17ac2fd82c6801702bc00540358002006c00280e7005600341ca801703b20504044820f001500ae00d802a80270004006839503b20d3a006cfa905ca0034002804500450036000800d0bee17bc026400d8002006c982800d0182015c172808d069a004c751816500a1004e0009305005e007a006c013006a003417280010b56029a01ac0010036003400980a501820b9400280350b56070c7ab814119c100d601a8001003603043b18a4b02bd00d6000801b001a004c2f581c3022e0b94011801b009e0036000801b001a030400281bf037200d4043829d02820a7c2fd8c4f04d2044c1de8168806b0654009c1d90001003600081d900360004060805700264c1400682e51f5203341a6805113750036000801b038e030400281410019004e2d58000801b021c0ca4005800a00fc0178001000a4c1400982e5003e0f441ed8599007200042d58fb70019001600d8001260a004c32082e5005e000c00f8ebf11563bec7d4803501823f8c002839f004f000c3988f710d5e009c23640358036077c01140138002006c1728095005e205400980bb01c607648ce83311f5210640f88022806700cc6618e75043e369a019c5c30001009e00186af0d56014a00bc01b04c202fc0b74001802e0002010c18d060100060178001012a011c01380210c36000c00685951f520792016cfa90079009e00080272552008430d85bd005a00f4019402d8036186c2de8037004200b408a85450b9601cc89d402d82520c242de82e50042000c30d82b50b2a0f44014938d005a42848dc403380364aa400181e50b2a2234436817b00ae00c64458210804f186c01080010b7a025400d804b00064aa402081e501fa16540fe8056804348ac000401f9f52006c00380230206007c1ec80030e620f3c0098057000602541f186af0b32257c085401f8026001c1b680e1049e006c01180030e620e140108103003d00860018599012a017200fc05714ae04f2009c0071f520794013801300da006c001803d004e018c6bd88cd102227d410488710596229432082110966044c00f401380c6006c16580030e721664236803d0196010c108860d20121dda003c02f000e008410080311f6e00bc0038021040200c40b2801280630dbc1e74021803600bc0038a4b03ca0b4c06b40158036000c35786ab04da032c1e64013a21a0792003c01b005e000c00a8563006a0084003802501823ea402f821108da004c2cc8c2b119a234c43887a506de0f641f4871f068243cc22785310c82039c01582b1076207348624025806a015c2b5813906de3ea40854021870200bc89c8020802b00bc7d48007002a008602f803c802b3ea4017805f0023000c10884d908d9003e00184d909721cc40f0400980063a0c7b28204800f025400d81d9017616b402c82a28007085c001803b0022005495480308007085c02480111f6e00cc00380551f6e003c01285ed0252019c30d81d900ae1c7c2708021080e000c96f801b059a21a488d810f00110096012801b0c3603042f6820a80ab170c04a800080a7046c1b440138026079a027c0dd04aa3d3407a4035803600d40818056806b00d48238437083900d6823804f14960144169803480a30c841148210806b00d400d80d6809f006c0998056806b006c8238a4b009e015c028803504510146823804f00ae0c8400d8a4b042200d6502803500f2077a027c01b0265012e0ec823f0036076402580bd0001012e00d81d903ae075400b800101c60192023c5bd0001011600d8156806700bc019404183b2030c00040278d82009a01fc6c1010500f6360805280771b0422340338d8210d2018c6c1071900ae3608126804b1b0421740218d82103200bc6c108050056360839880231b041c4400f8d820ce2004c6c10649001e360826a80071b0412840018d82100c0008003000e003c02b80091dce107421f843d0c9e3b0c85f8ede80131b0400780010806006c11f80090006001c000809b0d82100c771801b1f52078c012938d01a9003e00380030002004400786c1080610dc04d801b002a005c0ea814f1c220eac7524017a4b24e1c04840158d82100c76f861b1dc6172c0c4817f1b0e374c09b8e2501e61ee43da87cf0fc6015498e400f8d82004421b800700060004201801b0142112c2298017002a06240108db70342003a00ac6c108063844229801b014210dc00a8db7024600ac0ae8358805706e400740158d82100c0108183002a374a010cd87215e462a00bc6c10806330400d828b2142384475283a5025e05cc83440118d82000493084370806001c66080030136006c77380110142005c878803d2142072c09181491d4a)) (q (ReplayFast.packedGroup 3 0x1d2c320800f03ca04a40338142801f006c000802f003e002405d800700f20034298800b0e3e000c7d481d90b56007401388cd10e201a419d85ef0222009404c400b803600040178003003e3ea40ec85ab003a002405d811107a20f6c01284d88013006c00081d9005e007c7d4800905f6150400380e303e2008c00081d9003e0bec2d5805880130014000801b03b200bc00f82fb0a8214c42d586070222015c0018007001200a412783d1002a002c7d4871f05ae464c0f283cf067604a4169836f0042019c17f8201006609f40b04009800200140ec85ab005e007c30385630006002409e81051f5200742cc8211001e) (q (ReplayFast.packedGroup 2 0x4c14002801b000207642d5802f0006007c08880090176001c070813d049e08ec7b283e0800f006c0008009005e007c05d800700f200342f785ab03b20444001800b0052041401285991dcd002e000801b005e000c00f8fa903b216ac00e872d001202ec0038079001a14c4088800b0e62009c38f88cd10e2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30971 : (runProg 6 (evenMask 217) (s30971,get4 s30971 0) p30971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h79 h87 h96 h106 h107 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s30971 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z899 114),(R Z4722 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1836 4),(R Z5729 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2500,(R Z7467 u64 64),Z2500,Z2500⟩⟩,⟨⟨(R u1 Z186 1),Z3763,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1123 u94 94),(R Z5187 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2007,Z6080,Z2007,Z2007⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7687 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4178 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u94 94),Z5424,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2158,(R Z6862 u64 64),Z2158,Z2158⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z683 78),Z4496,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z5541,Z1553,Z1553⟩,⟨Z2382,(R Z7166 u64 64),Z2382,Z2382⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z5091,Z958,Z958⟩,⟨(R u53 Z1885 53),(R Z5764 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7538 u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨Z251,Z3833,Z251,Z251⟩,⟨(R u87 Z1174 87),Z5332,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2038,Z6517,Z2038,Z2038⟩,⟨(R u117 Z2789 117),(R Z7726 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z4286,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1372,Z5456,Z1372,Z1372⟩,⟨(R u107 Z2234 107),(R Z6945 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u79 Z736 79),(R Z4544 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5569 u124 124),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2429,(R Z7247 u64 64),Z2429,Z2429⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3680,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5112 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,(R (R Z5787 u106 106) u124 124),Z1945,Z1945⟩,⟨Z2666,(R Z7577 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z322 79),Z3876,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1218 87),Z5366,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2065,(R Z6708 u64 64),Z2065,Z2065⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7814 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4344,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1401 32),Z5486,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u107 Z2273 107),Z7031,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u79 Z752 79),(R Z4586 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1706 u113 113),Z5662,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u79 Z2447 79),(R Z7342 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3730,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5150 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1971,Z5848,Z1971,Z1971⟩,⟨(R u53 Z2728 53),Z7655,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4130,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z5399,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2901,(R Z7845 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4396,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1473,Z5521,Z1473,Z1473⟩,⟨Z2347,Z7091,Z2347,Z2347⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u1 Z814 1),(R Z4664 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),Z5692,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2480 u64 64),Z7426,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z4730,Z917,Z917⟩,⟨(R u68 Z1851 68),Z5736,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2505,(R Z7478 u64 64),Z2505,Z2505⟩⟩,⟨⟨(R u65 Z206 65),Z3795,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1127 u94 94),Z5192,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2013,(R Z6232 u64 64),Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z7701,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,Z4184,Z440,Z440⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨(R u107 Z2216 107),Z6875,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z691 78),Z4506,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1566,(R Z5547 u106 106),Z1566,Z1566⟩,⟨(R u78 Z2389 78),(R Z7187 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z5097,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R Z5769 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2634,Z7543,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z263 78),Z3854,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1178 87),(R Z5337 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,Z6580,Z2052,Z2052⟩,⟨(R u53 Z2809 53),Z7778,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),Z4300,(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨(R u107 Z2238 107),Z6979,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u79 Z740 79),(R Z4558 u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5578 u124 124),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u107 Z2433 107),Z7275,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z5130,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1951,Z5822,Z1951,Z1951⟩,⟨(R Z2689 u50 50),(R Z7617 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z5374 u106 106),Z1235,Z1235⟩,⟨Z2070,(R Z6730 u64 64),Z2070,Z2070⟩,⟨(R Z2881 u64 64),(R Z7822 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4362,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1423,Z5492,Z1423,Z1423⟩,⟨Z2299,Z7038,Z2299,Z2299⟩,Z3072⟩,⟨⟨(R u79 Z756 79),Z4632,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1734,(R Z5668 u106 106),Z1734,Z1734⟩,⟨Z2458,(R Z7376 u64 64),Z2458,Z2458⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1079,(R Z5156 u106 106),Z1079,Z1079⟩,⟨Z1975,(R Z5863 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2735 53),(R Z7659 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4135,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1300 30),Z5410,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6802,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2905,(R Z7851 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z631 78),Z4404,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1498 u94 94),Z5527,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2351,(R Z7117 u64 64),Z2351,Z2351⟩,Z3205⟩,⟨⟨(R u65 Z843 65),Z4670,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1802 107),Z5703,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2485,(R Z7433 u64 64),Z2485,Z2485⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5078 u106 106),Z941,Z941⟩,⟨(R u68 Z1859 68),Z5746,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7487 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1158 87),Z5319,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2027,Z6316,Z2027,Z2027⟩,⟨(R u117 Z2781 117),Z7708,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4259,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1352,Z5446,Z1352,Z1352⟩,⟨(R u107 Z2221 107),(R Z6882 u64 64),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z700 78),(R Z4514 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1594 87),Z5559,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2401,(R Z7201 u64 64),Z2401,Z2401⟩,Z3304⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5101,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),(R Z5773 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2647,Z7554,Z2647,Z2647⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1182,(R Z5353 u106 106),Z1182,Z1182⟩,⟨Z2056,Z6660,Z2056,Z2056⟩,⟨(R u117 Z2833 117),Z7791,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4308,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,(R Z5468 u106 106),Z1389,Z1389⟩,⟨Z2242,(R Z7008 u64 64),Z2242,Z2242⟩,(R u57 Z3000 57)⟩,⟨⟨(R u79 Z744 79),(R Z4574 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5582,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u107 Z2438 107),(R Z7286 u64 64),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1033 53),Z5136,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1959,Z5833,Z1959,Z1959⟩,⟨Z2699,(R Z7626 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z347 4),Z3885,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),(R Z5380 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2076,(R Z6747 u64 64),Z2076,Z2076⟩,⟨Z2890,(R Z7831 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z595,Z4376,Z595,Z595⟩,⟨(R Z1444 u124 124),Z5501,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2320,Z7070,Z2320,Z2320⟩,(R Z3077 u64 64)⟩,⟨⟨(R u32 Z778 32),Z4642,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u114 Z1744 114),Z5680,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2465,(R Z7394 u64 64),Z2465,Z2465⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3749,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u30 Z1090 30),(R Z5169 u124 124),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨(R u117 Z2740 117),Z7675,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4150 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,Z5414,Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z6823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2909⟩,⟨⟨(R u78 Z635 78),Z4416,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5531,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2359,Z7124,Z2359,Z2359⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z859 u113 113),Z4704,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1818,(R Z5709 u106 106),Z1818,Z1818⟩,⟨Z2492,Z7453,Z2492,Z2492⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z950 87),Z5086,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1864 68),(R Z5751 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2606 114),Z7514,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z225,Z3827,Z225,Z225⟩,⟨(R u87 Z1165 87),Z5326,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2031,(R Z6489 u64 64),Z2031,Z2031⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7719,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z493,(R Z4275 u106 106),Z493,Z493⟩,⟨Z1366,(R Z5451 u124 124),Z1366,Z1366⟩,⟨(R u107 Z2225 107),(R Z6931 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u79 Z732 79),Z4528,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1598 79),Z5564,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2415,Z7232,Z2415,Z2415⟩,(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z5107,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,(R Z5782 u106 106),Z1935,Z1935⟩,⟨(R Z2661 u113 113),(R Z7560 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3868,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1209 87),Z5361,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2060,(R Z6672 u64 64),Z2060,Z2060⟩,⟨(R u117 Z2843 117),(R Z7807 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4324,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨Z2259,Z7023,Z2259,Z2259⟩,(R u57 Z3012 57)⟩,⟨⟨(R u79 Z748 79),(R (R Z4580 u106 106) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2443 79),Z7295,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5145 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z5837,Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z7639,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3963 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5394 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z6781,Z2080,Z2080⟩,⟨Z2895,Z7837,Z2895,Z2895⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4383 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u30 Z1449 30),Z5505,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2342,(R Z7081 u64 64),Z2342,Z2342⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4656,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1777,Z5686,Z1777,Z1777⟩,⟨(R Z2475 u64 64),Z7402,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3758,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,(R Z5175 u124 124),Z1108,Z1108⟩,⟨Z1998,(R Z5872 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2745 117),(R Z7681 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4162,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,Z5419,Z1330,Z1330⟩,⟨Z2149,(R Z6838 u64 64),Z2149,Z2149⟩,(R u57 Z2917 57)⟩,⟨⟨(R u79 Z641 79),Z4472,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5537,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R Z2371 u14 14),Z7149,(R Z2371 u14 14),(R Z2371 u14 14)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z888 u50 50),Z4714,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u4 Z1828 4),(R Z5715 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2496,Z7457,Z2496,Z2496⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R Z4724 u124 124),Z901,Z901⟩,⟨(R u4 Z1837 4),Z5730,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2502,Z7471,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z187 1),Z3784,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1124 u94 94),Z5189,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2008,(R Z6100 u64 64),Z2008,Z2008⟩,⟨(R u53 Z2755 53),Z7698,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4180 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z5426,Z1338,Z1338⟩,⟨Z2159,(R Z6868 u64 64),Z2159,Z2159⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z685 78),Z4500,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1554 32),(R Z5543 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u78 Z2383 78),Z7167,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z961 87),(R Z5092 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1900 117),(R (R Z5765 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7540,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R Z253 u14 14),Z3835,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1175 87),Z5333,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,(R Z6529 u64 64),Z2044,Z2044⟩,⟨Z2806,(R Z7729 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z4287,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1373,Z5457,Z1373,Z1373⟩,⟨(R u107 Z2235 107),(R Z6958 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u79 Z737 79),Z4546,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1611 32),Z5570,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2430,Z7261,Z2430,Z2430⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z5113,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,(R Z5788 u106 106),Z1948,Z1948⟩,⟨Z2671,(R Z7587 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3877,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1221,(R Z5370 u124 124),Z1221,Z1221⟩,⟨Z2066,(R Z6712 u64 64),Z2066,Z2066⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7816 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4352,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1407 32),Z5487,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u107 Z2275 107),(R Z7033 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u79 Z753 79),(R Z4588 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,(R Z5664 u106 106),Z1712,Z1712⟩,⟨Z2454,Z7350,Z2454,Z2454⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z5152 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R Z5850 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2729 53),Z7656,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4131,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5400 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),Z6797,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2902,(R Z7847 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4401,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1495 u94 94),(R Z5522 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2348,Z7092,Z2348,Z2348⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u1 Z823 1),Z4666,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5699 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2481,Z7428,Z2481,Z2481⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z4732,Z932,Z932⟩,⟨(R u68 Z1853 68),Z5737,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2506,(R Z7482 u64 64),Z2506,Z2506⟩⟩,⟨⟨(R u65 Z207 65),Z3797,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1128 u94 94),Z5313,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,Z6272,Z2024,Z2024⟩,⟨(R u53 Z2762 53),Z7702,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4188,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,Z5430,Z1346,Z1346⟩,⟨(R u107 Z2217 107),(R Z6877 u64 64),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z693 78),Z4508,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 Z1590 87),(R (R Z5548 u106 106) u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u78 Z2390 78),Z7190,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3292⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z5098,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R Z5770 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2635,(R Z7545 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z268 78),Z3858,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1179 87),Z5338,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2053,(R Z6597 u64 64),Z2053,Z2053⟩,⟨(R u53 Z2817 53),(R Z7781 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4303 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1377,Z5463,Z1377,Z1377⟩,⟨(R u107 Z2239 107),(R Z6981 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z741 79),(R Z4560 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5579,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u107 (R u79 Z2434 79) 107),(R Z7277 u64 64),(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z5131,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,(R Z5829 u124 124),Z1952,Z1952⟩,⟨(R Z2690 u50 50),Z7620,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5375 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z6734,Z2071,Z2071⟩,⟨(R Z2883 u64 64),(R Z7826 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4364,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1441 u96 96),Z5493,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2316,Z7048,Z2316,Z2316⟩,(R Z3073 u64 64)⟩,⟨⟨(R u79 Z757 79),Z4636,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1735 u50 50),(R (R Z5669 u106 106) u124 124),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2459,(R Z7382 u64 64),Z2459,Z2459⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u30 Z1084 30),Z5165,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1976,Z5864,Z1976,Z1976⟩,⟨(R u53 Z2736 53),(R Z7666 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4136,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,Z5411,Z1302,Z1302⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6803,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2906,(R Z7852 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z632 78),Z4408,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1499,Z5528,Z1499,Z1499⟩,⟨Z2353,Z7120,Z2353,Z2353⟩,(R Z3206 u94 94)⟩,⟨⟨(R u65 Z845 65),Z4672,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),(R Z5705 u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2488,Z7435,Z2488,Z2488⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z943 u23 23),Z5080,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1860 68),(R Z5747 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2600 114),Z7503,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1160 87),Z5320,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2028,(R Z6348 u64 64),Z2028,Z2028⟩,⟨(R u117 Z2782 117),(R Z7711 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4260,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨(R u107 Z2222 107),(R Z6900 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4516 u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u79 Z1595 79),Z5561,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2403,(R Z7214 u64 64),Z2403,Z2403⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z5103,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R Z5779 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2648,(R Z7556 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3862,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1197 32),Z5355,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2057,Z6664,Z2057,Z2057⟩,⟨(R u117 Z2834 117),(R Z7793 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4310,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,(R (R Z5470 u106 106) u124 124),Z1390,Z1390⟩,⟨Z2254,(R Z7015 u64 64),Z2254,Z2254⟩,(R u57 Z3001 57)⟩,⟨⟨(R u79 Z745 79),(R Z4576 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,Z5583,Z1659,Z1659⟩,⟨(R u107 Z2439 107),Z7287,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1044 u23 23),Z5137,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1961,Z5834,Z1961,Z1961⟩,⟨(R u114 Z2704 114),Z7627,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),(R Z5381 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2077,Z6752,Z2077,Z2077⟩,⟨Z2891,(R Z7832 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z599,Z4380,Z599,Z599⟩,⟨(R (R Z1445 u96 96) u124 124),Z5502,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2321,Z7073,Z2321,Z2321⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4644,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1760 u106 106),Z5683,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2467,(R Z7396 u64 64),Z2467,Z2467⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3753,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u30 Z1093 30),Z5170,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1985,(R Z5869 u124 124),Z1985,Z1985⟩,⟨(R u117 Z2741 117),(R Z7677 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4152 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R Z5415 u124 124),Z1317,Z1317⟩,⟨Z2143,Z6824,Z2143,Z2143⟩,Z2910⟩,⟨⟨(R u79 Z637 79),Z4418,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u30 Z1505 30),(R Z5532 u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2360,(R Z7127 u64 64),Z2360,Z2360⟩,Z3211⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z5710 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2493,Z7454,Z2493,Z2493⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z5087,Z952,Z952⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7516,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z228,Z3828,Z228,Z228⟩,⟨(R u87 Z1167 87),Z5328,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2032,(R Z6491 u64 64),Z2032,Z2032⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7720,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4276 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1367,Z5452,Z1367,Z1367⟩,⟨(R u107 Z2228 107),Z6937,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2946⟩,⟨⟨(R u79 Z733 79),Z4536,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5565,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R (R Z2423 u15 15) u43 43),Z7233,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨Z88,Z3671,Z88,Z88⟩,⟨(R u68 Z1002 68),Z5108,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R (R Z5783 u106 106) u124 124),Z1937,Z1937⟩,⟨(R Z2662 u113 113),Z7561,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3873,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1211 87),Z5362,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2061,(R Z6697 u64 64),Z2061,Z2061⟩,⟨(R u117 Z2844 117),Z7808,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4328,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z5483,Z1394,Z1394⟩,⟨Z2261,Z7024,Z2261,Z2261⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 Z749 79),(R Z4582 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1694 65),(R Z5653 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2444 107),Z7298,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z5146,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,(R Z5844 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2722 53),(R Z7642 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4126,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),Z5395,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,Z6784,Z2081,Z2081⟩,⟨Z2896,(R Z7839 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4384 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u30 Z1450 30),(R Z5506 u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2344,Z7084,Z2344,Z2344⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z791 79),Z4658,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1787 u43 43),Z5688,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2477 u64 64),Z7414,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3425⟩⟩,⟨⟨⟨Z175,Z3759,Z175,Z175⟩,⟨Z1114,Z5176,Z1114,Z1114⟩,⟨Z2001,Z5985,Z2001,Z2001⟩,⟨(R u117 Z2749 117),Z7682,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4164,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,Z5420,Z1334,Z1334⟩,⟨Z2151,Z6852,Z2151,Z2151⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z679 78),(R Z4476 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5538,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2376,(R Z7151 u64 64),Z2376,Z2376⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z890 u50 50),Z4716,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u4 Z1831 4),(R Z5716 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2497,Z7458,Z2497,Z2497⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z908 114),(R Z4726 u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1838 4),Z5731,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2503,(R Z7473 u64 64),Z2503,Z2503⟩⟩,⟨⟨(R u1 Z192 1),Z3787,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1125,(R Z5190 u124 124),Z1125,Z1125⟩,⟨Z2010,(R Z6168 u64 64),Z2010,Z2010⟩,⟨(R u53 Z2756 53),Z7699,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4181,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),Z5427,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2161,(R Z6873 u64 64),Z2161,Z2161⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z687 78),(R Z4502 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1557 32),(R Z5544 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2384 78),(R Z7169 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z5094,Z967,Z967⟩,⟨(R u117 Z1903 117),(R Z5766 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z7541,Z2613,Z2613⟩⟩,⟨⟨(R Z254 u14 14),Z3837,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1176 87),Z5335,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2046,(R Z6531 u64 64),Z2046,Z2046⟩,⟨(R u53 Z2807 53),(R Z7731 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u107 Z529 107),Z4288,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1374,Z5460,Z1374,Z1374⟩,⟨(R u107 Z2236 107),Z6968,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u79 Z738 79),Z4548,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1612 32),Z5571,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2431 79),(R Z7264 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z5114,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,(R Z5820 u124 124),Z1949,Z1949⟩,⟨Z2672,(R Z7604 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z335 4),Z3878,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1224,Z5371,Z1224,Z1224⟩,⟨Z2067,Z6716,Z2067,Z2067⟩,⟨Z2859,Z7819,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z581 68),Z4356,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1412 32),Z5489,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7035 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z754 79),Z4622,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1717,(R Z5665 u106 106),Z1717,Z1717⟩,⟨Z2455,(R Z7352 u64 64),Z2455,Z2455⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z5154 u106 106) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R Z5851 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2731 53),Z7657,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4133,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5401,Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z6798,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2903,(R Z7848 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4402,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1496 u94 94),Z5524,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2349,Z7109,Z2349,Z2349⟩,Z3158⟩,⟨⟨(R u1 Z828 1),Z4667,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1796 107),Z5701,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2482,Z7429,Z2482,Z2482⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u23 23),Z5074,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1854 68),(R Z5744 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7483,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3799,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1156 87),Z5316,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2025,(R Z6292 u64 64),Z2025,Z2025⟩,⟨(R u53 Z2763 53),(R Z7704 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4256,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1347,Z5443,Z1347,Z1347⟩,⟨(R u107 Z2219 107),Z6878,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z696 78),Z4510,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u79 Z1591 79),(R Z5549 u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u78 Z2394 78),Z7193,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3293⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z5099 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),(R (R Z5771 u106 106) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2639,Z7552,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z274 78),Z3859,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1180 87),Z5339,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2054,(R Z6600 u64 64),Z2054,Z2054⟩,⟨(R u53 Z2818 53),(R Z7786 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4305,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1381,(R Z5465 u106 106),Z1381,Z1381⟩,⟨(R u107 Z2240 107),(R Z6991 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u79 Z742 79),(R Z4564 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5580,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u79 Z2436 79),Z7280,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3692,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,Z5133,Z1023,Z1023⟩,⟨Z1954,Z5830,Z1954,Z1954⟩,⟨(R u114 Z2693 114),(R Z7622 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5377 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z6737,Z2072,Z2072⟩,⟨(R Z2884 u64 64),Z7827,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4366,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5499,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2318,(R Z7052 u64 64),Z2318,Z2318⟩,(R Z3074 u64 64)⟩,⟨⟨Z758,(R Z4640 u124 124),Z758,Z758⟩,⟨(R Z1736 u50 50),(R Z5670 u106 106),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2461,(R Z7387 u64 64),Z2461,Z2461⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u30 Z1087 30),Z5167,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1977,(R Z5866 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2737 117),Z7670,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z384,Z4148,Z384,Z384⟩,⟨(R u30 Z1305 30),(R Z5412 u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6805 u64 64),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z2907⟩,⟨⟨(R u78 Z633 78),(R Z4412 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5529 u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2354,Z7122,Z2354,Z2354⟩,(R Z3207 u94 94)⟩,⟨⟨(R u65 Z851 65),(R Z4698 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),(R Z5706 u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2489,Z7440,Z2489,Z2489⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z944 87),Z5081,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1862 68),Z5748,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 Z2601 114),Z7507,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1163 87),Z5322,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2029,(R Z6448 u64 64),Z2029,Z2029⟩,⟨(R u117 Z2783 117),Z7715,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4268,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1363,Z5449,Z1363,Z1363⟩,⟨(R u107 Z2223 107),Z6914,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4524,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5562,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2404,Z7230,Z2404,Z2404⟩,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5104,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,(R (R Z5780 u106 106) u124 124),Z1919,Z1919⟩,⟨Z2649,Z7557,Z2649,Z2649⟩⟩,⟨⟨(R Z303 u15 15),Z3863,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1200 32),Z5356,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2058,(R Z6669 u64 64),Z2058,Z2058⟩,⟨(R u117 Z2835 117),(R Z7795 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4312,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,(R Z5471 u106 106),Z1391,Z1391⟩,⟨Z2256,Z7018,Z2256,Z2256⟩,(R u57 Z3003 57)⟩,⟨⟨(R u79 Z746 79),(R (R Z4578 u106 106) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u1 Z1663 1),(R Z5584 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z7289 u64 64),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5140,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1962,(R Z5835 u124 124),Z1962,Z1962⟩,⟨(R u114 Z2705 114),(R Z7629 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3934 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5390,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R Z6763 u64 64),Z2078,Z2078⟩,⟨Z2892,Z7833,Z2892,Z2892⟩⟩,⟨⟨Z618,(R Z4381 u106 106),Z618,Z618⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5503 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2323,Z7077,Z2323,Z2323⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4646,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1765,(R Z5684 u124 124),Z1765,Z1765⟩,⟨Z2469,(R Z7397 u64 64),Z2469,Z2469⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3756,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1103,Z5171,Z1103,Z1103⟩,⟨Z1986,(R Z5870 u124 124),Z1986,Z1986⟩,⟨(R u117 Z2743 117),Z7678,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4158,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1322,(R Z5416 u124 124),Z1322,Z1322⟩,⟨Z2145,(R Z6828 u64 64),Z2145,Z2145⟩,Z2911⟩,⟨⟨(R u79 Z638 79),Z4419,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u30 Z1507 30),Z5534,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2362,Z7141,Z2362,Z2362⟩,(R Z3232 u64 64)⟩,⟨⟨Z885,(R Z4710 u124 124),Z885,Z885⟩,⟨(R u4 Z1825 4),(R Z5713 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2494,Z7455,Z2494,Z2494⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z954 87),Z5088,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1874 53),(R Z5761 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7517,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R Z249 u14 14),Z3829,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1169 87),Z5329,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2033,(R Z6492 u64 64),Z2033,Z2033⟩,⟨(R u117 Z2787 117),(R Z7722 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4284,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1368,Z5453,Z1368,Z1368⟩,⟨(R u107 Z2230 107),Z6940,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u79 Z734 79),Z4538,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5567,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R (R Z2424 u15 15) u43 43),Z7235,(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3672,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z5110,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,(R Z5784 u106 106),Z1939,Z1939⟩,⟨(R Z2663 u113 113),(R Z7563 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u79 Z316 79),Z3874,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u87 Z1212 87),(R Z5363 u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2062,(R Z6700 u64 64),Z2062,Z2062⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7811 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4332 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1395 32),Z5484,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2264 u43 43),(R Z7026 u64 64),(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z750 79),(R Z4583 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1698 65),(R Z5660 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 (R u79 Z2445 79) 107),(R Z7306 u64 64),(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5147,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R u53 Z2724 53),Z7653,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4128,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),Z5396,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z6787,Z2082,Z2082⟩,⟨Z2897,Z7840,Z2897,Z2897⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4392,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u30 Z1453 30),(R Z5507 u124 124),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2345,Z7087,Z2345,Z2345⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z797 78),Z4660,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1788,(R Z5690 u124 124),Z1788,Z1788⟩,⟨(R Z2478 u64 64),Z7423,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3760,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,Z5177,Z1118,Z1118⟩,⟨Z2004,Z6008,Z2004,Z2004⟩,⟨(R u117 Z2750 117),(R Z7684 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4172,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1335 u94 94),(R Z5421 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2154,(R Z6855 u64 64),Z2154,Z2154⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z680 78),Z4484,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5539 u124 124),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2377,(R Z7157 u64 64),Z2377,Z2377⟩,Z3237⟩,⟨⟨Z895,Z4718,Z895,Z895⟩,⟨(R u4 Z1833 4),Z5727,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2498,Z7459,Z2498,Z2498⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3521,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,(R Z4728 u124 124),Z911,Z911⟩,⟨(R u68 Z1848 68),(R Z5735 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2504,Z7476,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),(R Z5191 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2011,Z6212,Z2011,Z2011⟩,⟨(R u53 Z2757 53),Z7700,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z436,Z4182,Z436,Z436⟩,⟨(R Z1340 u94 94),(R Z5428 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2162,Z6874,Z2162,Z2162⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z689 78),(R Z4504 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1560 32),(R Z5546 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2388,(R Z7171 u64 64),Z2388,Z2388⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z5095,Z970,Z970⟩,⟨(R u117 Z1905 117),(R Z5767 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2623,Z7542,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z262 78),Z3839,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1177 87),Z5336,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,(R Z6532 u64 64),Z2051,Z2051⟩,⟨(R u53 Z2808 53),(R Z7775 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z4296,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1375,(R Z5461 u124 124),Z1375,Z1375⟩,⟨(R u107 Z2237 107),(R Z6970 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u79 Z739 79),Z4552,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1614 32),Z5577,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u107 Z2432 107),(R Z7271 u64 64),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5128 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,Z5821,Z1950,Z1950⟩,⟨Z2674,Z7615,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1234 u96 96),Z5372,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2068,Z6725,Z2068,Z2068⟩,⟨(R Z2880 u64 64),Z7820,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4358 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1422,(R Z5491 u124 124),Z1422,Z1422⟩,⟨Z2295,(R Z7036 u64 64),Z2295,Z2295⟩,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u79 Z755 79),Z4624,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1723,(R Z5667 u106 106),Z1723,Z1723⟩,⟨Z2456,(R Z7369 u64 64),Z2456,Z2456⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R Z5155 u106 106),Z1076,Z1076⟩,⟨Z1974,Z5852,Z1974,Z1974⟩,⟨(R u53 Z2732 53),Z7658,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4134,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1294 30),Z5402,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u57 Z2102 57),Z6801,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2904,(R Z7850 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4403,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1497 u94 94),Z5525,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2350,Z7115,Z2350,Z2350⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z840 65),Z4668,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),(R Z5702 u124 124),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2483,Z7430,Z2483,Z2483⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),Z5076,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1857 68),Z5745,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7485 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3801,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1157 87),(R Z5317 u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2026,Z6304,Z2026,Z2026⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7707,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z464,Z4258,Z464,Z464⟩,⟨Z1349,(R Z5444 u106 106),Z1349,Z1349⟩,⟨(R u107 Z2220 107),(R Z6880 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4512,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5550 u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R Z2395 u106 106),Z7197,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3298⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z5100,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R Z5772 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2645,Z7553,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3860,Z277,Z277⟩,⟨(R u87 Z1181 87),Z5352,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2055,(R Z6652 u64 64),Z2055,Z2055⟩,⟨(R u53 Z2820 53),(R Z7790 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4306,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1388,(R Z5466 u106 106),Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z7005,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2999⟩,⟨⟨(R u79 Z743 79),(R Z4572 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1623 32),(R Z5581 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u79 Z2437 79),(R Z7282 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3696,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R Z5135 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,(R Z5832 u124 124),Z1957,Z1957⟩,⟨(R u114 Z2696 114),Z7625,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R Z5379 u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2073,Z6745,Z2073,Z2073⟩,⟨(R Z2885 u64 64),(R Z7829 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4368,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5500 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2319,(R Z7067 u64 64),Z2319,Z2319⟩,(R Z3075 u64 64)⟩,⟨⟨(R u32 Z777 32),Z4641,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u114 Z1741 114),(R Z5671 u106 106),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2463,(R Z7391 u64 64),Z2463,Z2463⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,Z5168,Z1088,Z1088⟩,⟨Z1982,(R Z5867 u124 124),Z1982,Z1982⟩,⟨(R u117 Z2739 117),(R Z7672 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,(R Z4149 u106 106),Z387,Z387⟩,⟨Z1312,Z5413,Z1312,Z1312⟩,⟨(R u121 Z2126 121),Z6820,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2908⟩,⟨⟨(R u78 Z634 78),Z4414,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5530,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2356,Z7123,Z2356,Z2356⟩,(R Z3208 u94 94)⟩,⟨⟨(R u65 Z854 65),(R Z4700 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5707,Z1814,Z1814⟩,⟨Z2491,(R Z7443 u64 64),Z2491,Z2491⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z948 87),(R Z5085 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1863 68),(R Z5750 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 Z2602 114),(R Z7511 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1164 87),Z5325,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2030,Z6460,Z2030,Z2030⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7717 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4271,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1364,Z5450,Z1364,Z1364⟩,⟨(R u107 Z2224 107),(R Z6916 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4526,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u87 Z1597 87),(R Z5563 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2409,Z7231,Z2409,Z2409⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z5105 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5781 u106 106),Z1924,Z1924⟩,⟨(R Z2660 u113 113),Z7558,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3866,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u32 Z1202 32),(R Z5360 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2059,(R Z6671 u64 64),Z2059,Z2059⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7796 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4316,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1392,(R Z5472 u106 106),Z1392,Z1392⟩,⟨Z2258,(R Z7021 u64 64),Z2258,Z2258⟩,(R u57 Z3010 57)⟩,⟨⟨(R u79 Z747 79),(R (R Z4579 u106 106) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1689 65),(R Z5585 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2442 79),(R Z7291 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3712,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z5141,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z5836 u124 124),Z1963,Z1963⟩,⟨(R Z2717 u124 124),Z7634,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3935 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5393,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z6778 u64 64),Z2079,Z2079⟩,⟨Z2893,(R Z7836 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z619,(R Z4382 u106 106),Z619,Z619⟩,⟨Z1447,Z5504,Z1447,Z1447⟩,⟨Z2325,Z7079,Z2325,Z2325⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4648,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1771,Z5685,Z1771,Z1771⟩,⟨Z2472,Z7399,Z2472,Z2472⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3757,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1105,Z5173,Z1105,Z1105⟩,⟨Z1995,Z5871,Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z7680,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4160,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨Z2147,Z6831,Z2147,Z2147⟩,(R u57 Z2914 57)⟩,⟨⟨(R u79 Z640 79),Z4420,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u30 Z1509 30),Z5535,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2365,(R Z7144 u64 64),Z2365,Z2365⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z887 u50 50),(R Z4712 u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u4 Z1827 4),(R (R Z5714 u106 106) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2495,Z7456,Z2495,Z2495⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z956 87),Z5090,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1879 53),(R Z5763 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7518,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R Z250 u14 14),Z3830,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1172 87),(R Z5330 u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2035,Z6513,Z2035,Z2035⟩,⟨(R u117 Z2788 117),Z7723,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4285,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1369,(R Z5454 u106 106),Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z6943,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u79 Z735 79),Z4540,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5568,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u107 Z2428 107),(R Z7237 u64 64),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3323⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3675,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z5111,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,(R (R Z5786 u106 106) u124 124),Z1942,Z1942⟩,⟨(R Z2665 u113 113),Z7573,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3875,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1215 87),Z5365,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2064,(R Z6705 u64 64),Z2064,Z2064⟩,⟨(R u117 Z2846 117),Z7812,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4340,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,(R Z5485 u124 124),Z1398,Z1398⟩,⟨(R Z2267 u43 43),(R Z7030 u64 64),(R Z2267 u43 43),(R Z2267 u43 43)⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u79 Z751 79),(R Z4584 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 (R u79 Z2446 79) 107),Z7334,(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5149 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1970,Z5846,Z1970,Z1970⟩,⟨(R u53 Z2726 53),Z7654,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4129,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),Z5398,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z6792 u64 64),Z2083,Z2083⟩,⟨Z2899,(R Z7841 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4394,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u30 Z1455 30),Z5508,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2346,Z7089,Z2346,Z2346⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z811,(R Z4662 u124 124),Z811,Z811⟩,⟨(R Z1789 u43 43),Z5691,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2479 u64 64),Z7425,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3762,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,Z5185,Z1121,Z1121⟩,⟨Z2005,(R Z6028 u64 64),Z2005,Z2005⟩,⟨(R u117 Z2751 117),(R Z7686 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4176,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u94 94),Z5423,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2157,Z6860,Z2157,Z2157⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z682 78),Z4488,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5540,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R u78 Z2378 78),(R Z7162 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3247⟩,⟨⟨(R u114 Z897 114),Z4720,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1834 4),Z5728,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2499,(R Z7460 u64 64),Z2499,Z2499⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30971 ok30971)
