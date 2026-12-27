import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s36821 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293449) (lf 1153042461221421082) (lf 90117)) (node (lf 12416524455) (lf 963882479369502796) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 8486511182484352008250) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003056068993060733092) (lf 1022435875420307518) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1253521) (lf 3473723) (lf 1153012775078117412) (lf 1253521)) (node (lf 131403519221927) (lf 1144039658738401380) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206673) (lf 9150612001129799385178) (lf 15101206673) (lf 15101206673)) (node (lf 1941731) (lf 7674674273965792755724) (lf 1941731) (lf 1941731))) (node (node (lf 3422740499) (lf 3441009) (lf 8191210149419573297200) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 8486529189186280128556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 140754333843470) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507057856689) (lf 82467398795284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14966841495) (lf 837765197262700590) (lf 8191291221909447508030) (lf 14966841495)) (node (lf 11953832472922519257092) (lf 1008908577555300406) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321435) (lf 1022408385884373028) (lf 15101321435) (lf 15101321435)) (node (lf 136905775456473) (lf 828744798566613014) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1138823) (lf 3227925) (lf 936845484885409824) (lf 1138823)) (node (lf 11611234443) (lf 1144026464464650316) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 8486466156383682871372) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 140754334302278) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476885643) (lf 3342663) (lf 1044925280483246116) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 7527055302971760164908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 9372026976508780085344) (lf 14430134467) (lf 14430134467)) (node (lf 925805) (lf 6051207674188580175886) (lf 925805) (lf 925805))) (node (node (lf 963853893275631750) (lf 3375485) (lf 1153049059767681072) (lf 963853893275631750)) (node (lf 11584825526706189451290) (lf 1035923578652377134) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136903762043081) (lf 127558583386132) (lf 136903762043081) (lf 136903762043081)) (node (lf 974899) (lf 127550328406036) (lf 974899) (lf 974899))) (node (node (lf 2886000675) (lf 1080959577141149742) (lf 8560226107782356140102) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 1026938369496236086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332690051153) (lf 124805710315558) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445854497302006923448) (lf 7674593214670058078230) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1155205) (lf 3326241) (lf 122052099407904) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 1144031962022789206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966988943) (lf 9371972922318135263308) (lf 14966988943) (lf 14966988943)) (node (lf 108807751488355205487591464) (lf 140753059471464) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1215980696489771014) (lf 3391835) (lf 792724797909237798) (lf 1215980696489771014)) (node (lf 16174686377) (lf 1144008871808253996) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 1153011674090078222) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 112159246352389) (lf 8560226100085774745656) (lf 1269787)) (node (lf 69823216705591) (lf 9150503890549486485550) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765561280206010400794) (lf 1044959918186889238) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056371) (lf 855785088431357972) (lf 2056371) (lf 2056371))) (node (node (lf 8412490009117514285188) (lf 123154362794038) (lf 1153043564893814872) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1035953265466703926) (lf 7047028805) (lf 7047028805)) (node (lf 141302345490641) (lf 1022439173015715888) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093884494345342271550) (lf 972859988790181910) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 204817) (lf 3260721) (lf 972891874627551264) (lf 204817)) (node (lf 34637904994347) (lf 1026943869269082208) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192781) (lf 8486529212276024311894) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150666052579048063144) (lf 7674521151578461880332) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957261) (lf 3408231) (lf 1153030367398641702) (lf 5435957261)) (node (lf 3825508373) (lf 9371864818334892130348) (lf 3825508373) (lf 3825508373)) (node (lf 135804250415303) (lf 124804099375118) (lf 135804250415303) (lf 135804250415303)) (node (lf 1958063) (lf 8117423154432903200782) (lf 1958063) (lf 1958063))) (node (node (lf 14698373275) (lf 1008900883457245228) (lf 999907975236206652) (lf 14698373275)) (node (lf 17248542897) (lf 8855446057362144362542) (lf 17248542897) (lf 17248542897)) (node (lf 14832853197) (lf 124805575901216) (lf 14832853197) (lf 14832853197)) (node (lf 7986798679) (lf 140750239547412) (lf 7986798679) (lf 7986798679))) (node (node (lf 1035920284480454790) (lf 1008908577555300357) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679563) (lf 9150503897146556252218) (lf 1679563) (lf 1679563)) (node (lf 1892579) (lf 124807723647036) (lf 1892579) (lf 1892579)) (node (lf 141303956250849) (lf 1153040261929697302) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 882795691481792544) (lf 155655)) (node (lf 15637749925) (lf 1008918475777507404) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 8486529196882861523002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798918) (lf 140750239850558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646745) (lf 3309887) (lf 8560081973902582349860) (lf 1646745)) (node (lf 7010555477762724118670) (lf 1117019160485757030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 9371981937213971415130) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958115) (lf 1153025967607234572) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 3391859) (lf 1153030368069730352) (lf 12013756563)) (node (lf 66524279136297) (lf 8855473077860397006892) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691792317210438467608) (lf 124805710135316) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303419314385) (lf 999881586956746772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 122058542629014) (lf 963865986695086126) (lf 1153040264614051902) (lf 122058542629014)) (node (lf 125907840311491) (lf 1116994970222805046) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843423) (lf 124805576097828) (lf 1843423) (lf 1843423)) (node (lf 141303956283577) (lf 972859988789952534) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1204363) (lf 3162391) (lf 140749299908640) (lf 1204363)) (node (lf 12550758563) (lf 981902375571374166) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 8265123241897275113548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642343) (lf 140751447810128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217707533) (lf 3244369) (lf 7674728330355460833316) (lf 42334217707533)) (node (lf 11879702701) (lf 8855220876281263800364) (lf 11879702701) (lf 11879702701)) (node (lf 14832836819) (lf 9371981942711529554020) (lf 14832836819) (lf 14832836819)) (node (lf 7315693645) (lf 8117243010447808053262) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 3473789) (lf 990893079265771576) (lf 3825410071)) (node (lf 102816351084699) (lf 7527109347266800336942) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 124804636344342) (lf 15101272217) (lf 15101272217)) (node (lf 1666396739890462770) (lf 882795691481792532) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11476983971) (lf 1144009971319816199) (lf 8117540284307098763344) (lf 11476983971)) (node (lf 14430036163) (lf 1144031961552699446) (lf 14430036163) (lf 14430036163)) (node (lf 53332689952801) (lf 1022435873809694758) (lf 53332689952801) (lf 53332689952801)) (node (lf 2056379) (lf 792716001816215574) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3162407) (lf 936853181466918944) (lf 122887)) (node (lf 97318390243469) (lf 1026940570734198874) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966939791) (lf 9150666036628746534988) (lf 14966939791) (lf 14966939791)) (node (lf 136905372803303) (lf 1152999579327774732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745239183) (lf 3162463) (lf 1153018272770555942) (lf 11745239183)) (node (lf 450611) (lf 8264979109117012951084) (lf 450611) (lf 450611)) (node (lf 52232775720983) (lf 1022413881831981068) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735143) (lf 792711603769704462) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270064576834265098) (lf 139647037456389) (lf 1153040264211398712) (lf 1270064576834265098)) (node (lf 1432213954964701230) (lf 8486466139891008454702) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9224371956933029675162) (lf 1022413882771505178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9224480056518695862450) (lf 1044936275599491092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1368103) (lf 131950321729590) (lf 1153049062854688862) (lf 1368103)) (node (lf 13490512069) (lf 1080990361923141686) (lf 13490512069) (lf 13490512069)) (node (lf 141302345441489) (lf 101161714024504) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358887647) (lf 140747555176470) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 598041) (lf 3473717) (lf 140751447654432) (lf 598041)) (node (lf 61027123601455) (lf 1080987064797626464) (lf 61027123601455) (lf 61027123601455)) (node (lf 12396644407632368042000) (lf 9150621006130030886998) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9150666052578913616040) (lf 738667307118886924) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731956877) (lf 3211625) (lf 1153042462026727462) (lf 9731956877)) (node (lf 1387139474911428628) (lf 9150548925446248644652) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 118211661586583) (lf 1022408384407977998) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312605488510992464) (lf 1153030365788028942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1802394) (lf 1026915282100977708) (lf 999913472794427452) (lf 1802394)) (node (lf 17181425840) (lf 8855464071760653877294) (lf 17181425840) (lf 17181425840)) (node (lf 1843421) (lf 6644269088) (lf 1843421) (lf 1843421)) (node (lf 16712130791) (lf 1044942872669356052) (lf 16712130791) (lf 16712130791))) (node (node (lf 2751782949) (lf 1026922978682372154) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 8412679170193105797178) (lf 1663171) (lf 1663171)) (node (lf 57731139018789) (lf 124808529051708) (lf 57731139018789) (lf 57731139018789)) (node (lf 1157564758855909600) (lf 1153043560464629782) (lf 1157564758855909600) (lf 1157564758855909600))))) (node (node (node (node (lf 548875) (lf 3162383) (lf 1044925280483049504) (lf 548875)) (node (lf 1400875) (lf 1026932874287022156) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 8855473085556978401338) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805324288199) (lf 140752723673156) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1006739467) (lf 3195205) (lf 7674674287159932289060) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 1117024658043895920) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 1859787) (lf 8560289126291302236172) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 3252619) (lf 8560226095687728234544) (lf 1237015)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 12691900407449987383320) (lf 15234203668) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445818464107210014928) (lf 101158828113940) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 158331889188880) (lf 981880385338818606) (lf 1153049060707205182) (lf 158331889188880)) (node (lf 15369576645) (lf 1008918473160097846) (lf 15369576645) (lf 15369576645)) (node (lf 1827035) (lf 1022431475628900388) (lf 1827035) (lf 1827035)) (node (lf 141303956185305) (lf 140747554947094) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597587) (lf 3293463) (lf 990893079265738784) (lf 1597587)) (node (lf 26941055131661) (lf 1026938371845161046) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 9371927886321861476428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642341) (lf 1044959922616074328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11610988683) (lf 3424599) (lf 8560226089090658467876) (lf 11610988683)) (node (lf 11879702673) (lf 918828887084285996) (lf 11879702673) (lf 11879702673)) (node (lf 16443482329) (lf 9150666050922397696102) (lf 16443482329) (lf 16443482329)) (node (lf 7315497005) (lf 936826793187606542) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 3383707) (lf 7674701319752812838968) (lf 5972893717)) (node (lf 1126002723126591642) (lf 8412553062806469427246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930329) (lf 124804636573718) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007251) (lf 1044925280483049492) (lf 2007251) (lf 2007251))) (node (node (lf 1351717) (lf 112159112134710) (lf 8191345275000580702288) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1080983764853276726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332287299617) (lf 140754334040102) (lf 53332287299617) (lf 53332287299617)) (node (lf 208914457788476) (lf 7674674279463350894614) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1171591) (lf 3375405) (lf 1044939574134423584) (lf 1171591)) (node (lf 792728653582860428) (lf 1080983766262743130) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978771065159878) (lf 8412697199984778100822) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136905372803301) (lf 828739301008375820) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1433743) (lf 3490145) (lf 855775192826740774) (lf 1433743)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1022425976460066828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114734831) (lf 1153018271159943182) (lf 17114734831) (lf 17114734831))) (node (node (lf 1794203) (lf 94561624227847) (lf 1153043562746331192) (lf 1794203)) (node (lf 1564847) (lf 8265123225404600696878) (lf 1564847) (lf 1564847)) (node (lf 1810525) (lf 1022421579353014298) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 118753161871380) (lf 2023543) (lf 2023543))) (node (node (lf 88858040197222780681601030) (lf 139646903238710) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1144046255204073526) (lf 14027399365) (lf 14027399365)) (node (lf 1153045214564942032) (lf 1022431476971077688) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 1153025968278323222) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1187975) (lf 3473719) (lf 140751984590880) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 1144037459580928096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 9372062999808240975958) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 892971) (lf 140746883858444) (lf 892971) (lf 892971))) (node (node (lf 14026940557) (lf 3359083) (lf 855780690384879664) (lf 14026940557)) (node (lf 34638441930775) (lf 8855419034664868462636) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 124804099702798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363561) (lf 8117540248023215046670) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403111055) (lf 1080958476085460999) (lf 140751984590908) (lf 10403111055)) (node (lf 4765294659) (lf 9150620984139798331438) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 124807723647008) (lf 53332690034775) (lf 53332690034775)) (node (lf 16577781975) (lf 1044949469739221012) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288670245) (lf 1035930177937129530) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 9371909862027747311674) (lf 14698504331) (lf 14698504331)) (node (lf 130307766132933) (lf 120952923586620) (lf 130307766132933) (lf 130307766132933)) (node (lf 3416479) (lf 747682204565684250) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 972868784883023904) (lf 1138821)) (node (lf 3959775243) (lf 1080976068271767559) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323589) (lf 9372026955618059157562) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394310) (lf 1022438074980466758) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403029131) (lf 3211591) (lf 855774093315112996) (lf 10403029131)) (node (lf 26941189365777) (lf 1144050653720461432) (lf 26941189365777) (lf 26941189365777)) (node (lf 1794259) (lf 8855473106447699329120) (lf 1794259) (lf 1794259)) (node (lf 1663147) (lf 936826793187508238) (lf 1663147) (lf 1663147))) (node (node (lf 10256777044238889312262) (lf 3449251) (lf 1153040263674527792) (lf 10256777044238889312262)) (node (lf 33539064487979) (lf 963865983540707374) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384921) (lf 124808529051668) (lf 14564384921) (lf 14564384921)) (node (lf 9445818464106941382832) (lf 114354578259988) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1297089471455625232) (lf 1035923580733145134) (lf 8191345268403510935620) (lf 1297089471455625232)) (node (lf 12027664485213765386246) (lf 1117004865827602486) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114587351) (lf 140754334023716) (lf 17114587351) (lf 17114587351)) (node (lf 9445854497302812360920) (lf 8117306065240637866006) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 106501) (lf 3211553) (lf 104457765879840) (lf 106501)) (node (lf 33538393350157) (lf 1080981565829988359) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988999) (lf 9371954907919625748556) (lf 14966988999) (lf 14966988999)) (node (lf 66527500738601) (lf 140754334482524) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758505101) (lf 3227993) (lf 8560280132286187012132) (lf 13758505101)) (node (lf 132503030833321) (lf 1026915279751790636) (lf 132503030833321) (lf 132503030833321)) (node (lf 134155184308434) (lf 16845135932) (lf 134155184308434) (lf 134155184308434)) (node (lf 15906676941) (lf 7305649321597894688782) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 3506559) (lf 1153030368606601272) (lf 12416393367)) (node (lf 4094124077) (lf 9371783754641110941742) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 1022435872735952918) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023635) (lf 990883183660941332) (lf 2023635) (lf 2023635))) (node (node (lf 88255274378863047984037892) (lf 119855693643830) (lf 1153049061915164752) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 1035951066443415606) (lf 5973286983) (lf 5973286983)) (node (lf 123710025212121) (lf 1022425978875985968) (lf 123710025212121) (lf 123710025212121)) (node (lf 1720444884563640414) (lf 855766396733718550) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 139271) (lf 3457327) (lf 990899676335603744) (lf 139271)) (node (lf 1062944631225090188) (lf 1144034161046044762) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978771065127054) (lf 8486511197877514797142) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 136904835899561) (lf 1044912086343385100) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473615) (lf 3424613) (lf 7674701309857208188966) (lf 3288473615)) (node (lf 4094058533) (lf 8265060173910305767468) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748119) (lf 1022439170599796748) (lf 119311441748119) (lf 119311441748119)) (node (lf 1958119) (lf 936826793187835918) (lf 1958119) (lf 1958119))) (node (node (lf 12550627475) (lf 918828891043889196) (lf 140750239547452) (lf 12550627475)) (node (lf 17114325179) (lf 9150566940944269787182) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 1022438072027676698) (lf 6510321741) (lf 6510321741)) (node (lf 8121147447) (lf 17180360724) (lf 8121147447) (lf 8121147447))) (node (node (lf 127004935774371) (lf 963872583764852794) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638077641) (lf 8265060181606887161914) (lf 15638077641) (lf 15638077641)) (node (lf 843875) (lf 140754334187576) (lf 843875) (lf 843875)) (node (lf 141304358969585) (lf 8191291199919214952470) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1187973) (lf 3309881) (lf 140752387293216) (lf 1187973)) (node (lf 97318524510375) (lf 1080989263820882020) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 9150593986731289870426) (lf 14027432081) (lf 14027432081)) (node (lf 811083) (lf 747674507984289804) (lf 811083) (lf 811083))) (node (node (lf 1543675923) (lf 3539307) (lf 999895880608219184) (lf 1543675923)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1022438071222370318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363505) (lf 1153043559927758862) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14966546575) (lf 95666437537838) (lf 140753058463804) (lf 14966546575)) (node (lf 14161600707) (lf 9372062977818008420398) (lf 14161600707) (lf 14161600707)) (node (lf 1576312652513886294) (lf 124809468690464) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 1693419988264484920) (lf 140752387293204) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 7046832169) (lf 1116994971229945914) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 8855419042361449857082) (lf 51132458688581) (lf 51132458688581)) (node (lf 130307497435301) (lf 17180680252) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 8191183115727181119514) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 828752495148040224) (lf 155653)) (node (lf 15637749927) (lf 981896877879017548) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 8855446063959214129210) (lf 51132458639373) (lf 51132458639373)) (node (lf 9003074083391570215076) (lf 1130522266477199422) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1384593) (lf 3506491) (lf 6789194542823244169252) (lf 1384593)) (node (lf 131403519221903) (lf 1080990361923141639) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 9371972930014716657754) (lf 16174948497) (lf 16174948497)) (node (lf 2056429) (lf 1153022669072302092) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 3457393) (lf 1153025970023153712) (lf 10403111059)) (node (lf 1515577) (lf 8855464070661142249516) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 124804636262420) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303419347153) (lf 891795194289242132) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14966841487) (lf 918829990421299246) (lf 1153035866567475262) (lf 14966841487)) (node (lf 97926681079912863791333380) (lf 1026922976333217846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 1022413883442593828) (lf 15101321431) (lf 15101321431)) (node (lf 136905775456441) (lf 82467398877206) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1204359) (lf 3277077) (lf 972874282441244704) (lf 1204359)) (node (lf 11745452195) (lf 1144026463994478599) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 8855401037858544992332) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 1022435876628267088) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3375437) (lf 140748494700580) (lf 13624369291)) (node (lf 11216124826914795126800) (lf 8043564137036567134252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 9372063005305799114848) (lf 14430134419) (lf 14430134419)) (node (lf 7584194637) (lf 6124994650483552600078) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 3391869) (lf 855785088431390776) (lf 1253401)) (node (lf 11584834533905444192282) (lf 1080959575597170734) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762043033) (lf 17181728788) (lf 136903762043033) (lf 136903762043033)) (node (lf 811091) (lf 17180131348) (lf 811091) (lf 811091))) (node (node (lf 11208532131) (lf 1116988374025961518) (lf 8191345269503022563398) (lf 11208532131)) (node (lf 14430052551) (lf 1035945568885194806) (lf 14430052551) (lf 14430052551)) (node (lf 53332690051105) (lf 1022421580158320678) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445854496202495295672) (lf 8117315072439892623382) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1351813) (lf 3227941) (lf 17180360736) (lf 1351813)) (node (lf 97318390292645) (lf 1144031962157006934) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730767) (lf 8855473095452583051340) (lf 16040730767) (lf 16040730767)) (node (lf 108807751488355205353373736) (lf 140754334580840) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961448974183116652550) (lf 3440987) (lf 7969786164642314584102) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 7527109346167288709164) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587207) (lf 124803965255692) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584211047) (lf 747675607495917582) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738707979) (lf 119855693643783) (lf 1153035866164822072) (lf 50031738707979)) (node (lf 69823216705583) (lf 9371864819434403758126) (lf 69823216705583) (lf 69823216705583)) (node (lf 12765570287405265141786) (lf 140754333909014) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1859795) (lf 936849882931986452) (lf 1859795) (lf 1859795))) (node (node (lf 1026913085091496068) (lf 125353251864630) (lf 8560289170271767347292) (lf 1026913085091496068)) (node (lf 5973352521) (lf 1080989262411497526) (lf 5973352521) (lf 5973352521)) (node (lf 123709890961617) (lf 1044959919931719728) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358953199) (lf 990874387568099350) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 335889) (lf 3309873) (lf 990906273405468704) (lf 335889)) (node (lf 34637904994343) (lf 1026943869403299936) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 8855464093750886432854) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855486620552901755048) (lf 8191029985643268849676) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288604689) (lf 3424615) (lf 7969930279830390702118) (lf 3288604689)) (node (lf 4093943829) (lf 8043744281021662281772) (lf 4093943829) (lf 4093943829)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 1153025967741452302) (lf 1974385) (lf 1974385))) (node (node (lf 14832328845) (lf 1008900883591462956) (lf 140750776483900) (lf 14832328845)) (node (lf 17248493745) (lf 9150593962542034059310) (lf 17248493745) (lf 17248493745)) (node (lf 1810651) (lf 124805710135328) (lf 1810651) (lf 1810651)) (node (lf 7986798647) (lf 936856480001851412) (lf 7986798647) (lf 7986798647))) (node (node (lf 1035923583082487942) (lf 1008908580038639674) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 9371864826031473524794) (lf 13758980291) (lf 13758980291)) (node (lf 1859779) (lf 108858295500860) (lf 1859779) (lf 1859779)) (node (lf 17249018097) (lf 8191345243114743496726) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 936838887815544864) (lf 548871)) (node (lf 12416589993) (lf 1026932871938015237) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 8855464078357723643962) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563847118798886) (lf 140752723623998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1646761) (lf 3350935) (lf 1153018272636338212) (lf 1646761)) (node (lf 8781505959783715651750) (lf 1144040758115811430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 9150666044325327929434) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056431) (lf 8191237151226128269324) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 3424627) (lf 7969930285327948841008) (lf 14161240211)) (node (lf 66524279136281) (lf 9150620983040286703660) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900407449987498008) (lf 124806381305876) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303419314353) (lf 140747554865172) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 122058542629006) (lf 963865983540641799) (lf 8191345265104976052286) (lf 122058542629006)) (node (lf 15369543875) (lf 1144016568389681206) (lf 15369543875) (lf 15369543875)) (node (lf 17114603743) (lf 1022421580024102948) (lf 17114603743) (lf 17114603743)) (node (lf 136905641238745) (lf 990874387567869974) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335435) (lf 3211543) (lf 101159096746016) (lf 1335435)) (node (lf 12550758539) (lf 1008923973201428566) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 8412697194487219961932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243913) (lf 140752723771472) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887652990688889487364) (lf 3260753) (lf 8191237164420267802660) (lf 9887652990688889487364)) (node (lf 132503030849709) (lf 9150368781461153497132) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564352197) (lf 9150666049822886068324) (lf 14564352197) (lf 14564352197)) (node (lf 7315693613) (lf 8191029986742780477454) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 3506557) (lf 999900278654730296) (lf 5972893719)) (node (lf 1126004372998078634) (lf 7896044228741662457902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885001) (lf 1022413882503069718) (lf 16711885001) (lf 16711885001)) (node (lf 2023669) (lf 936838887815544852) (lf 2023669) (lf 2023669))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 8191327260602071187536) (lf 12013854883)) (node (lf 15503777987) (lf 1008926169741606966) (lf 15503777987) (lf 15503777987)) (node (lf 53332555800657) (lf 1022438072832983078) (lf 53332555800657) (lf 53332555800657)) (node (lf 25502253148) (lf 8191147084731138834454) (lf 25502253148) (lf 25502253148)))) (node (node (node (lf 188423) (lf 3227943) (lf 972881979022753824) (lf 188423)) (node (lf 130304007577765) (lf 1026940570868416602) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845511) (lf 9372026965513663807564) (lf 16040845511) (lf 16040845511)) (node (lf 132506789404873) (lf 675616911396077580) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187983) (lf 3318163) (lf 828753594928267302) (lf 1187983)) (node (lf 483379) (lf 8412553061706957799468) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 1022418279878557708) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449927727) (lf 7674638246268285353998) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269907) (lf 783720902088310828) (lf 8191345261806441168952) (lf 1269907)) (node (lf 12819325103) (lf 8855401021365870575662) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 1022418280818081818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114405) (lf 140749836845076) (lf 16712114405) (lf 16712114405))) (node (node (lf 30239724216359) (lf 131948911968263) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 1117019159478976566) (lf 14027399367) (lf 14027399367)) (node (lf 9445746397716005191888) (lf 124806918275128) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358887615) (lf 7674701301061115166742) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 598057) (lf 3522869) (lf 990910671452045344) (lf 598057)) (node (lf 25841409253391) (lf 1080987064931844192) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716465226405969936) (lf 9371981935014948159574) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 909421) (lf 882782497342226444) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3228009) (lf 1153049059096592422) (lf 11879456911)) (node (lf 1387141673934684180) (lf 9371909854331165917228) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 122609976533143) (lf 1022413881966198798) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312605488510992432) (lf 7969930266636251168782) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14765211788) (lf 1035922481221517356) (lf 140751447654460) (lf 14765211788)) (node (lf 140750240546992) (lf 9150611976940543574062) (lf 140750240546992) (lf 140750240546992)) (node (lf 15101305037) (lf 15234203680) (lf 15101305037) (lf 15101305037)) (node (lf 16712130775) (lf 140750642249748) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288670247) (lf 1035930175722176517) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 8486466146488078221370) (lf 1794251) (lf 1794251)) (node (lf 13134568226422340206660) (lf 138002668585020) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3162371) (lf 1153049058022850582) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 828753594659684384) (lf 286739)) (node (lf 3154485291) (lf 1035940073407561804) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 9150620990736868098106) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288167) (lf 140754334285892) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812045835) (lf 3227973) (lf 8117396144929766834212) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 1144046255673950320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 8855464099248444571744) (lf 6107619411) (lf 6107619411)) (node (lf 1859755) (lf 1153049057351761932) (lf 1859755) (lf 1859755))) (node (node (lf 10256632912558071889926) (lf 3375481) (lf 1153035865627951152) (lf 10256632912558071889926)) (node (lf 136351858360472) (lf 9372062976718496792620) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101272279) (lf 124807320944660) (lf 15101272279) (lf 15101272279)) (node (lf 9445818464107210014896) (lf 4026794004) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1297089471455625232) (lf 1008901982968873006) (lf 8560181070686570725444) (lf 1297089471455625232)) (node (lf 15369609413) (lf 1026932871938015286) (lf 15369609413) (lf 15369609413)) (node (lf 17114587355) (lf 1022435873675477028) (lf 17114587355) (lf 17114587355)) (node (lf 141303956185273) (lf 6789140491931134230550) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597603) (lf 3326231) (lf 999900278654697504) (lf 1597603)) (node (lf 24741897609229) (lf 1035945570965700694) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415751) (lf 8412724216084984234060) (lf 14027415751) (lf 14027415751)) (node (lf 62129454227529) (lf 140752723837016) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758472331) (lf 3490135) (lf 1153035864822644772) (lf 13758472331)) (node (lf 16174686383) (lf 963864884029079596) (lf 16174686383) (lf 16174686383)) (node (lf 16443449541) (lf 9372026979807314968678) (lf 16443449541) (lf 16443449541)) (node (lf 16175177957) (lf 972855590743441422) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825475609) (lf 3408255) (lf 1153025970560024632) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 8486340039101441851438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187843141784) (lf 137998776107030) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2007219) (lf 140748494503956) (lf 2007219) (lf 2007219))) (node (node (lf 3020234789) (lf 112159246352438) (lf 8560280156475442823248) (lf 3020234789)) (node (lf 1646665) (lf 1117012562409111606) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 1022418282294476848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 208914457788476) (lf 7969822184643240591382) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1237127) (lf 3457325) (lf 140750239547424) (lf 1237127)) (node (lf 1062946280693907620) (lf 1080983766396960858) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999913480043151502) (lf 8855419057754612645974) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132506789388489) (lf 76969840640012) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3514795) (lf 882796790993616934) (lf 1187857)) (node (lf 12550824083) (lf 9371783753541599313964) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1022431474018287628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974511) (lf 8117396132835138928654) (lf 1974511) (lf 1974511))) (node (node (lf 12550627475) (lf 837764097616855084) (lf 936853181466918972) (lf 12550627475)) (node (lf 17114325167) (lf 8412697177994545545262) (lf 17114325167) (lf 17114325167)) (node (lf 53332555817037) (lf 1022425977399590938) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523817079) (lf 120952453562388) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811084653856798556166) (lf 139647037456438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 1144050653250650166) (lf 14564270277) (lf 14564270277)) (node (lf 1153045214564909264) (lf 1022435875017654328) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445881521099733975230) (lf 8191237156723686408214) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1253511) (lf 3522871) (lf 999920069864292384) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 1144037459715145824) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027432137) (lf 8412724223781565628506) (lf 14027432137) (lf 14027432137)) (node (lf 909411) (lf 6789140486433576091660) (lf 909411) (lf 909411))) (node (node (lf 14027202705) (lf 3391851) (lf 936845484885508144) (lf 14027202705)) (node (lf 31339772698647) (lf 9150566939844758159404) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1022425976594284558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192074449) (lf 1153040261392826382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12819062935) (lf 1116987274514333740) (lf 999920069864292412) (lf 12819062935)) (node (lf 13356277955) (lf 9371981913024715604014) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701915) (lf 124807857881120) (lf 69825498701915) (lf 69825498701915)) (node (lf 2039929) (lf 140751447654420) (lf 2039929) (lf 2039929))) (node (node (lf 3825541157) (lf 1080966174076698682) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 8265123232001670463546) (lf 1679437) (lf 1679437)) (node (lf 130307766132901) (lf 122052435230780) (lf 130307766132901) (lf 130307766132901)) (node (lf 3514795) (lf 1153012774407028762) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1044926379994693664) (lf 1204357)) (node (lf 11745468587) (lf 1080976069815566412) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 9372062984415078187066) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394278) (lf 1022439174492110918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476770955) (lf 3227975) (lf 936838887815741476) (lf 11476770955)) (node (lf 62125695688749) (lf 1144050653854679160) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 9150621011627589025888) (lf 1728707) (lf 1728707)) (node (lf 9224444023323630321834) (lf 990869989521260558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893331) (lf 3473785) (lf 8191345257408394657840) (lf 10268893331)) (node (lf 34638576115739) (lf 981880382318624814) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509769) (lf 124809065988116) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445818463007429755056) (lf 118753161642004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1297089471455625232) (lf 1035923580867362862) (lf 1153042464039993412) (lf 1297089471455625232)) (node (lf 12027736542807803314182) (lf 1144026463994478646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2089183) (lf 1022413883576811558) (lf 2089183) (lf 2089183)) (node (lf 9445854497302812360888) (lf 8191093041535610290198) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 172037) (lf 3244321) (lf 114354578489376) (lf 172037)) (node (lf 33538124849165) (lf 1080981567373705302) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730823) (lf 8486529206778466173004) (lf 16040730823) (lf 16040730823)) (node (lf 66528037642313) (lf 1044959923018727518) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758734477) (lf 3277145) (lf 1153043561404153892) (lf 13758734477)) (node (lf 11879686289) (lf 1035922479140749356) (lf 11879686289) (lf 11879686289)) (node (lf 134154915823812) (lf 1022395190134030348) (lf 134154915823812) (lf 134154915823812)) (node (lf 15906676909) (lf 7674584203072756809742) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877015) (lf 3539327) (lf 7969930289725995352120) (lf 14563877015)) (node (lf 499757) (lf 7896125293534955274286) (lf 499757) (lf 499757)) (node (lf 12765570287955625001034) (lf 1022438071759241238) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2023603) (lf 140748628738068) (lf 2023603) (lf 2023603))) (node (node (lf 125905692565667) (lf 119855827861558) (lf 8191345279398627213400) (lf 125905692565667)) (node (lf 7047028807) (lf 1080987063388209206) (lf 7047028807) (lf 7047028807)) (node (lf 141302345490653) (lf 1022431476434206768) (lf 141302345490653) (lf 141302345490653)) (node (lf 1720444884563640382) (lf 882787994900594710) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 204807) (lf 3522863) (lf 1044942872669356064) (lf 204807)) (node (lf 1062946280693858444) (lf 1144034160575987719) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1071978770662473870) (lf 8855446079352376918102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136905372803273) (lf 140746883760140) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957263) (lf 3457381) (lf 8117423167627042734118) (lf 5435957263)) (node (lf 3422855189) (lf 8412634126500250615852) (lf 3422855189) (lf 3422855189)) (node (lf 122610110881991) (lf 1044959917515800588) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040911023) (lf 972855590743670798) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698111123) (lf 963864887183458348) (lf 990899676335603772) (lf 14698111123)) (node (lf 17114325167) (lf 9371927869829187059758) (lf 17114325167) (lf 17114325167)) (node (lf 15101305051) (lf 1022439171539320858) (lf 15101305051) (lf 15101305051)) (node (lf 8523800679) (lf 972881979022753812) (lf 8523800679) (lf 8523800679))) (node (node (lf 127005338427555) (lf 963872583899070522) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 8412634134196832010298) (lf 15638143177) (lf 15638143177)) (node (lf 811075) (lf 104460248924220) (lf 811075) (lf 811075)) (node (lf 17249067257) (lf 8560226081394077073430) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1253509) (lf 3359035) (lf 747687702123823140) (lf 1253509)) (node (lf 97318524510351) (lf 1080989262411497479) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206729) (lf 9371954915616207143002) (lf 15101206729) (lf 15101206729)) (node (lf 811051) (lf 1153012773467504652) (lf 811051) (lf 811051))) (node (node (lf 1812111379) (lf 3285391) (lf 1044931877553012784) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 8855446056262632734764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1022439170734014478) (lf 1777753) (lf 1777753)) (node (lf 132507191877809) (lf 1153049057485979662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966841499) (lf 95666571755566) (lf 1153030369009254462) (lf 14966841499)) (node (lf 8338874188302428700867) (lf 918836583665713206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1576329145255452762) (lf 127558583386144) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 1693419988264353848) (lf 140753058463764) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 7046897705) (lf 1144016568860000314) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 9150566947541339553850) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041039229124) (lf 17181728828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 1153022670011826202) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 90163980304416) (lf 548869)) (node (lf 11879653541) (lf 981896878013235276) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 9150593969139103825978) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455))) (node (node (lf 1646737) (lf 3522875) (lf 792723698397610020) (lf 1646737)) (node (lf 96218744414351) (lf 1080990363466727526) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556937) (lf 8855473103149164445786) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941707) (lf 990868890009960460) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 3482023) (lf 1153029268558086192) (lf 12013723795)) (node (lf 3825655833) (lf 9150611975841031946284) (lf 3825655833) (lf 3825655833)) (node (lf 66526963769369) (lf 15233974292) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303419347121) (lf 936831191234035732) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 104463940632718) (lf 918829990555516974) (lf 8117540274411494113342) (lf 104463940632718)) (node (lf 11953940559313576148996) (lf 1035930175722176566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321431) (lf 1022418281489170468) (lf 15101321431) (lf 15101321431)) (node (lf 136905775325369) (lf 882787994900365334) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1335431) (lf 3293461) (lf 990888681219162144) (lf 1335431)) (node (lf 12550791339) (lf 1144026464598868044) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 9150548943038434689100) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454243941) (lf 1022439175163199568) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 8117423166527531106340) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 8264925065921484406828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 7584194605) (lf 675618013457858574) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 3416479) (lf 936849882932019256) (lf 1677910037)) (node (lf 105015911276715) (lf 1116988373153005614) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 17181925396) (lf 15101272265) (lf 15101272265)) (node (lf 811059) (lf 828752495148040212) (lf 811059) (lf 811059))) (node (node (lf 11476967587) (lf 1116988374160179246) (lf 1153042464174211142) (lf 11476967587)) (node (lf 15503794375) (lf 1080981565829988406) (lf 15503794375) (lf 15503794375)) (node (lf 53332690018385) (lf 1022425978204897318) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089211) (lf 8191102048734865047574) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1613957) (lf 3260709) (lf 882809985133166624) (lf 1613957)) (node (lf 97318390292621) (lf 1008926172224684122) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966939847) (lf 9150621000632472748108) (lf 14966939847) (lf 14966939847)) (node (lf 132506789404901) (lf 639588115048153100) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1215997189231337478) (lf 3490139) (lf 8117360117232259432486) (lf 1215997189231337478)) (node (lf 8855234388183685070992) (lf 7896044227642150830124) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587159) (lf 1022407284762116108) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523751535) (lf 8117315068041846112270) (lf 8523751535) (lf 8523751535))) (node (node (lf 1270046982567772170) (lf 125353386082309) (lf 8117540271112959230008) (lf 1270046982567772170)) (node (lf 69823216672815) (lf 8043744282121173909550) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610379350171) (lf 1022407285701640218) (lf 122610379350171) (lf 122610379350171)) (node (lf 1859763) (lf 990893079265738772) (lf 1859763) (lf 1859763))) (node (node (lf 1026915284114751620) (lf 126452763508790) (lf 1153043565162250332) (lf 1026915284114751620)) (node (lf 7047094345) (lf 1117018059967332406) (lf 7047094345) (lf 7047094345)) (node (lf 141302345474265) (lf 140752723509296) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358953183) (lf 999881586957058070) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 598033) (lf 3375413) (lf 999913472794427424) (lf 598033)) (node (lf 26941189316623) (lf 1035951068523839584) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 9371972927815693402198) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150634525732254580904) (lf 1153003977374351372) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436088337) (lf 3457383) (lf 8117504232420335550502) (lf 5436088337)) (node (lf 1387141674337452068) (lf 8265105209906579554348) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 135804250415255) (lf 124804099473422) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856913457) (lf 1153029266276384782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261708) (lf 1026915281966759980) (lf 972891874627551292) (lf 1261708)) (node (lf 12752191664) (lf 9371954891426951331886) (lf 12752191664) (lf 12752191664)) (node (lf 14832853197) (lf 124806381305888) (lf 14832853197) (lf 14832853197)) (node (lf 7986667575) (lf 972885277557686292) (lf 7986667575) (lf 7986667575))) (node (node (lf 1035923583015338118) (lf 1008908580172857402) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 8043744288718243676218) (lf 14698520779) (lf 14698520779)) (node (lf 1859747) (lf 124807857881148) (lf 1859747) (lf 1859747)) (node (lf 17249018081) (lf 1153042460952985622) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 972867685371379744) (lf 155659)) (node (lf 15637815465) (lf 1026932874152804428) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 9150611983537613340730) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563297027211302) (lf 1022431477776384068) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7379454317793767374980) (lf 3547567) (lf 828752495416639524) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 1144040758250029158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 9372026973210245202010) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958091) (lf 1153029266142167052) (lf 1958091) (lf 1958091))) (node (node (lf 945853788618670227) (lf 3506547) (lf 8117504237917893689392) (lf 945853788618670227)) (node (lf 11511308765289750265880) (lf 9371981911925203976236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900403601495359512) (lf 124806918242324) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 132506789224625) (lf 999883785980035092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 122058542596238) (lf 963865986829303854) (lf 1153042463637340222) (lf 122058542596238)) (node (lf 13758963909) (lf 963882476215304246) (lf 13758963909) (lf 13758963909)) (node (lf 14967070935) (lf 1022424878559035428) (lf 14967070935) (lf 14967070935)) (node (lf 136905641238713) (lf 999881586956828694) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 3227927) (lf 936849882931986464) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1008923973335646294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 8855419052257054507084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454243881) (lf 140754334384208) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797105876965343236) (lf 3342673) (lf 7969930278730879074340) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 9371729710346070769708) (lf 11879702697) (lf 11879702697)) (node (lf 14832787653) (lf 9372026978707803340900) (lf 14832787653) (lf 14832787653)) (node (lf 893005) (lf 1153003977508569102) (lf 893005) (lf 893005))) (node (node (lf 2214797333) (lf 3539325) (lf 1044936275599523896) (lf 2214797333)) (node (lf 1126004372998078618) (lf 8043618181331607306286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 1022418280549646358) (lf 16711884953) (lf 16711884953)) (node (lf 2056437) (lf 990882084149297172) (lf 2056437) (lf 2056437))) (node (node (lf 12013887651) (lf 102263507337270) (lf 8560262142076933308496) (lf 12013887651)) (node (lf 127008023044291) (lf 1026940568519524406) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332555800609) (lf 1044959919260631078) (lf 53332555800609) (lf 53332555800609)) (node (lf 25502253116) (lf 1153018271696814102) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 319495) (lf 3260711) (lf 990896377800671264) (lf 319495)) (node (lf 130304007577741) (lf 1035947769988956250) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966907023) (lf 9372062994310682837068) (lf 14966907023) (lf 14966907023)) (node (lf 136904835915977) (lf 76967961591820) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222795) (lf 3375457) (lf 7674674288259443916838) (lf 11745222795)) (node (lf 417811) (lf 8486340038001930223660) (lf 417811) (lf 417811)) (node (lf 47834326425623) (lf 76972458213388) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523735087) (lf 7969786151448175050766) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269899) (lf 94561624227845) (lf 8560280143281303289912) (lf 1269899)) (node (lf 1564859) (lf 9150548926545760272430) (lf 1564859) (lf 1564859)) (node (lf 9224362949183415074970) (lf 84669039607834) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2040053) (lf 104457765879828) (lf 2040053) (lf 2040053))) (node (node (lf 56628540153895) (lf 131950455947318) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 1144040757645852726) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976714764496) (lf 1022424879901212728) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304358756543) (lf 8117423158830949711894) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 79791760605869320014184452) (lf 3408183) (lf 999917870841004064) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1117015861816655968) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078755344) (lf 9150666042126304673878) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 893027) (lf 936825693675978764) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 3260777) (lf 8560118009296671146032) (lf 14026940559)) (node (lf 31339772796951) (lf 8265123224305089069100) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1022418280012775438) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488510795824) (lf 8117504219226196017166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14765211788) (lf 1035922481355735084) (lf 990910671452045372) (lf 14765211788)) (node (lf 17181376688) (lf 9371972905825460846638) (lf 17181376688) (lf 17181376688)) (node (lf 1810637) (lf 124807320944672) (lf 1810637) (lf 1810637)) (node (lf 17114783975) (lf 990906273405468692) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825541159) (lf 1035930177802911802) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 8855401027962940342330) (lf 1663115) (lf 1663115)) (node (lf 13134568226422340206628) (lf 118753900298300) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3195139) (lf 140747823382554) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 855775192826560544) (lf 548883)) (node (lf 3959791659) (lf 1035940073541779532) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 9371981919621785370682) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608413863) (lf 1022431477910601798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812062219) (lf 3342661) (lf 8560118002699601379364) (lf 1812062219)) (node (lf 1450033) (lf 1144046255204073479) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 9150612004428334268512) (lf 6107586579) (lf 6107586579)) (node (lf 2056395) (lf 78069352267790) (lf 2056395) (lf 2056395))) (node (node (lf 10256777027746147745798) (lf 3408249) (lf 8117540266714912718896) (lf 10256777027746147745798)) (node (lf 1531963) (lf 837765192095285294) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 124807723646996) (lf 14564384969) (lf 14564384969)) (node (lf 8892402629997261095088) (lf 104457765650452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 158336117121048) (lf 1008901983103090734) (lf 8560226106682844512324) (lf 158336117121048)) (node (lf 8412634141899923931268) (lf 1035940071326974006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 1044959919126413348) (lf 17114587351) (lf 17114587351)) (node (lf 141303956054201) (lf 738672806287671318) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 7158066364012550996100) (lf 3195163) (lf 1044936275599491104) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1035945571099918422) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989003) (lf 8855446073854818779212) (lf 14966989003) (lf 14966989003)) (node (lf 62129454227497) (lf 140754334449752) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552835723) (lf 3178841) (lf 8117540260117842952228) (lf 112711552835723)) (node (lf 132503030849681) (lf 981879282806997036) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098999269854691524) (lf 9372063008604333998182) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175177933) (lf 990869989521358862) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972959257) (lf 3441023) (lf 7674728341350577111096) (lf 5972959257)) (node (lf 4094124077) (lf 8855274920576303972398) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1022425977131155478) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 855775192826560532) (lf 2056439) (lf 2056439))) (node (node (lf 6778331173) (lf 117656670355510) (lf 1153042464845299792) (lf 6778331173)) (node (lf 4899528773) (lf 1144034160575987766) (lf 4899528773) (lf 4899528773)) (node (lf 12986944728738600517664) (lf 96763667513392) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2089087) (lf 8191183113528157863958) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3522861) (lf 891820483057057824) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1117012563281772634) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074081079438) (lf 9150566962934502342742) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132506789388457) (lf 882782497342128140) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973581) (lf 3375461) (lf 972868784883204134) (lf 1140973581)) (node (lf 102266595197074) (lf 7896125292435443646508) (lf 102266595197074) (lf 102266595197074)) (node (lf 103367511405016791359471638) (lf 1022435872064864268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175194287) (lf 1153022669206519822) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627467) (lf 918828890909671468) (lf 972881979022753852) (lf 12550627467)) (node (lf 2089151) (lf 8486484154289517969454) (lf 2089151) (lf 2089151)) (node (lf 6510321755) (lf 1022431474957811738) (lf 6510321755) (lf 6510321755)) (node (lf 8121147495) (lf 122052099407892) (lf 8121147495) (lf 8121147495))) (node (node (lf 88859811120682653817520134) (lf 918836587491065914) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 7896125300132025040954) (lf 15638012101) (lf 15638012101)) (node (lf 1153045214430691536) (lf 1022438074040942648) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 9445881521099197104318) (lf 8191246163922941165590) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1384583) (lf 3227961) (lf 1044956066809085984) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 1035953267547095140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 8486511200076538052698) (lf 15101206733) (lf 15101206733)) (node (lf 909387) (lf 7674584201973245181964) (lf 909387) (lf 909387))) (node (node (lf 936845489248256140) (lf 3441003) (lf 972874282441343024) (lf 936845489248256140)) (node (lf 34638307680295) (lf 9371927868729675431980) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 1022431474152505358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192074417) (lf 8560280120191559106574) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14966546583) (lf 1144008872278605868) (lf 140752253059132) (lf 14966546583)) (node (lf 13624713411) (lf 9150666020136072118318) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701911) (lf 124808529051680) (lf 69825498701911) (lf 69825498701911)) (node (lf 66527500640313) (lf 999917870841004052) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7046766629) (lf 1080966172666970119) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 8412697184591615311930) (lf 44535388921925) (lf 44535388921925)) (node (lf 134705812644005) (lf 127550328954940) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 792718200839471130) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 140748628738080) (lf 1335429)) (node (lf 11611234467) (lf 1117004866700378188) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 8043744298613848326220) (lf 121510062301325) (lf 121510062301325)) (node (lf 8781695141208057757862) (lf 1044959921408114758) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624254603) (lf 3260743) (lf 990882084149493796) (lf 13624254603)) (node (lf 62125695688745) (lf 783720896786710572) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728659) (lf 9371981940512506298464) (lf 1728659) (lf 1728659)) (node (lf 1941613) (lf 1044913185855012878) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3187075) (lf 1153042462697816112) (lf 14429659287)) (node (lf 11584834534455804051498) (lf 1008901980485500974) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930391) (lf 124809334456340) (lf 136904298930391) (lf 136904298930391)) (node (lf 974947) (lf 120952453333012) (lf 974947) (lf 974947))) (node (node (lf 1335331) (lf 1080959577006932014) (lf 1153043563551637572) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 981902372551442486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 1022418281623388198) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812229816) (lf 747680005542428694) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 303109) (lf 3277089) (lf 118753161871392) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1117010364258517078) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382927) (lf 8855464088253328293964) (lf 14027382927) (lf 14027382927)) (node (lf 66528037642281) (lf 140752387334238) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 1153049058962374692) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 1080958476085542956) (lf 16174686381) (lf 16174686381)) (node (lf 134155184259268) (lf 124803965157388) (lf 134155184259268) (lf 134155184259268)) (node (lf 15906480301) (lf 7969732108252646506510) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139161) (lf 95666437472263) (lf 8117504242315940200504) (lf 14564139161)) (node (lf 1564735) (lf 8043699246124900122670) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625000986) (lf 1022439171270885398) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2056419) (lf 140749299908628) (lf 2056419) (lf 2056419))) (node (node (lf 125905692598437) (lf 123154228576310) (lf 8560280160873489334360) (lf 125905692598437)) (node (lf 5436416069) (lf 1117015860944044086) (lf 5436416069) (lf 5436416069)) (node (lf 123710025179345) (lf 1022435874480783408) (lf 123710025179345) (lf 123710025179345)) (node (lf 1720444884563509310) (lf 891795194289553430) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 335879) (lf 3178801) (lf 1044943972181000224) (lf 335879)) (node (lf 1433647) (lf 1144034161180262490) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 136905372803241) (lf 675616912067182604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 3539301) (lf 8560145025396877279270) (lf 2214731789)) (node (lf 4094107685) (lf 8855355984270085161004) (lf 4094107685) (lf 4094107685)) (node (lf 135804653084887) (lf 140752723214348) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089199) (lf 999877188910546958) (lf 2089199) (lf 2089199))) (node (node (lf 12550627467) (lf 963864887317676076) (lf 140750642249788) (lf 12550627467)) (node (lf 12819308721) (lf 8412724199592309817390) (lf 12819308721) (lf 12819308721)) (node (lf 123709890977997) (lf 1044959918455324698) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523800663) (lf 990896377800671252) (lf 8523800663) (lf 8523800663))) (node (node (lf 783718705347707014) (lf 981886982274367546) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 8486421110491804434490) (lf 1663051) (lf 1663051)) (node (lf 811043) (lf 124807320944700) (lf 811043) (lf 811043)) (node (lf 17249067249) (lf 1153035863883120662) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1384581) (lf 3391803) (lf 7010510435711887654948) (lf 1384581)) (node (lf 105015240155303) (lf 1117018060839911524) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948553) (lf 8486529214475047567450) (lf 16174948553) (lf 16174948553)) (node (lf 13355938164704931299370) (lf 8117360102938608271372) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5570207763) (lf 3375473) (lf 140749300006960) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9150593961442522431532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 1044959917650018318) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419347177) (lf 82465519747092) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12819030159) (lf 837765192095219717) (lf 7969930293024530235454) (lf 12819030159)) (node (lf 1613893) (lf 963872580610506806) (lf 1613893) (lf 1613893)) (node (lf 1576329145255452758) (lf 17181728800) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141303956299993) (lf 693636810013884438) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11342766245) (lf 1144016568389681159) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 9371927876426256826426) (lf 51132458688525) (lf 51132458688525)) (node (lf 9003074085041039229092) (lf 17181925436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 140747823611930) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 855774093314916384) (lf 90119)) (node (lf 12416524453) (lf 1008918475643289676) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 9371954898024021098554) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731273252903) (lf 1044959920871243838) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1384601) (lf 3162431) (lf 8117360116132747804708) (lf 1384601)) (node (lf 105015105872015) (lf 1117019160351539302) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353741) (lf 9150621008329054142554) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941675) (lf 140746884087820) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 3359091) (lf 7674737344151785357360) (lf 14161207443)) (node (lf 8120639543) (lf 9371972904725949218860) (lf 8120639543) (lf 8120639543)) (node (lf 12691900407449987498056) (lf 124805575901204) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 132507057660081) (lf 972859988789870612) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 122056126677134) (lf 963865983540641797) (lf 8191327250706466537534) (lf 122056126677134)) (node (lf 13758931139) (lf 1080966172666970166) (lf 13758931139) (lf 13758931139)) (node (lf 17114603743) (lf 90166597746724) (lf 17114603743) (lf 17114603743)) (node (lf 141303956283609) (lf 936831191234117654) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1597575) (lf 3326229) (lf 999895880608120864) (lf 1597575)) (node (lf 11745452171) (lf 981902375437156438) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 9371909871923351961676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500755045) (lf 1044959922079203408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3211601) (lf 1153025969217847332) (lf 1155085)) (node (lf 11216124826914660876304) (lf 8412499018511429255212) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 893029) (lf 7305586271203111387150) (lf 893029) (lf 893029))) (node (node (lf 2214797335) (lf 3441021) (lf 972878680487854136) (lf 2214797335)) (node (lf 105015911276699) (lf 1144009971319881774) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1022401787874983958) (lf 16711950553) (lf 16711950553)) (node (lf 679987) (lf 855774093314916372) (lf 679987) (lf 679987))) (node (node (lf 12013838499) (lf 1144009971790233646) (lf 1153049061244076102) (lf 12013838499)) (node (lf 127008023060679) (lf 1117010363385823286) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690018337) (lf 1022431475763118118) (lf 53332690018337) (lf 53332690018337)) (node (lf 2056411) (lf 1153012774138593302) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1105927) (lf 3309861) (lf 891817184522125344) (lf 1105927)) (node (lf 95119232770189) (lf 1008926172358901850) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624729743) (lf 9371981929517390020684) (lf 13624729743) (lf 13624729743)) (node (lf 136904835916005) (lf 7674485122781442850828) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 96216999387275) (lf 3539291) (lf 8560081975002093977638) (lf 96216999387275)) (node (lf 1466419) (lf 8043618180232095678508) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1022408384273760268) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584210991) (lf 1153012773601722382) (lf 7584210991) (lf 7584210991))) (node (node (lf 1270064576834265106) (lf 126452897726469) (lf 8191327247407931654200) (lf 1270064576834265106)) (node (lf 1432179320012849198) (lf 8265105211006091182126) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9224371956933029675210) (lf 1022408385213284378) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1728691) (lf 999900278654697492) (lf 1728691) (lf 1728691))) (node (node (lf 1026915284316102788) (lf 126452897726518) (lf 1153049062720471132) (lf 1026915284316102788)) (node (lf 7047159881) (lf 1144039658134208566) (lf 7047159881) (lf 7047159881)) (node (lf 141302345474257) (lf 140754334122032) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358953151) (lf 1044917583901851670) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 335897) (lf 3424565) (lf 1044949469739221024) (lf 335897)) (node (lf 34637904994319) (lf 1035951068658057312) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716473473078755400) (lf 8855473100950141190230) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9150666052579047833768) (lf 1153006176397639692) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5436219409) (lf 3539303) (lf 1153040263003439142) (lf 5436219409)) (node (lf 1387141674337452052) (lf 8412679162496524402732) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 122609976631447) (lf 1022407284896333838) (lf 122609976631447) (lf 122609976631447)) (node (lf 62129454063665) (lf 8117459183229922230286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14765211788) (lf 1026915279751708679) (lf 990906273405468732) (lf 14765211788)) (node (lf 17181425848) (lf 8486529190285791756334) (lf 17181425848) (lf 17181425848)) (node (lf 15101305037) (lf 124806918242336) (lf 15101305037) (lf 15101305037)) (node (lf 17114800375) (lf 999906875724562452) (lf 17114800375) (lf 17114800375))) (node (node (lf 1384489) (lf 1026922978548154426) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 8265105217603160948794) (lf 13758980235) (lf 13758980235)) (node (lf 1876069) (lf 114355853721660) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 8560289131788860375062) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286731) (lf 3326221) (lf 990882084149297184) (lf 286731)) (node (lf 15637881001) (lf 1026932871938015239) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082885) (lf 9371972912422530613306) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407277777063) (lf 1044959921273897028) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 3178821) (lf 7010591500505180471332) (lf 1138699)) (node (lf 8781505959783715651726) (lf 1117024657909678192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609772716176) (lf 9372063002007264231514) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958059) (lf 1153035863212032012) (lf 1958059) (lf 1958059))) (node (node (lf 1243006692703223812) (lf 3539315) (lf 8191291214212866113584) (lf 1243006692703223812)) (node (lf 16711622825) (lf 9150666019036560490540) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 6644269076) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303419117745) (lf 90162369658900) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 999903581216882830) (lf 981880385204600878) (lf 1153043563148984382) (lf 999903581216882830)) (node (lf 125907840344261) (lf 981896874993221686) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 1022425978070679588) (lf 17114587355) (lf 17114587355)) (node (lf 136905641107641) (lf 1044917583901622294) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 3277079) (lf 972878680487821344) (lf 1335443)) (node (lf 1417261) (lf 1026938371710943318) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9150566957436944203852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500754985) (lf 1022439175700070488) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887797121270329483268) (lf 3359063) (lf 8117504231320823922724) (lf 9887797121270329483268)) (node (lf 132503030849705) (lf 837764092583657516) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832836805) (lf 9372063007504822370404) (lf 14832836805) (lf 14832836805)) (node (lf 892973) (lf 792711602964267022) (lf 892973) (lf 892973))) (node (node (lf 3825410069) (lf 3359103) (lf 140749836877880) (lf 3825410069)) (node (lf 1126004372998013082) (lf 8264979110216524578862) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136904298930377) (lf 82470016352278) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007267) (lf 999889283538255892) (lf 2007267) (lf 2007267))) (node (node (lf 8338730055520019054755) (lf 102263641554998) (lf 1153040265822011472) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 1035947767908483126) (lf 15503909063) (lf 15503909063)) (node (lf 53332555735073) (lf 140752723427366) (lf 53332555735073) (lf 53332555735073)) (node (lf 25502122044) (lf 828744798835245078) (lf 25502122044) (lf 25502122044)))) (node (node (node (lf 581639) (lf 3309863) (lf 999903577189629984) (lf 581639)) (node (lf 130303739076749) (lf 1035947770123173978) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 8265123247394833252438) (lf 16040648847) (lf 16040648847)) (node (lf 136904835915945) (lf 738667307118788620) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171595) (lf 3408225) (lf 8560118003799113007142) (lf 1171595)) (node (lf 3959873587) (lf 8855274919476792344620) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 124803965485068) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194343) (lf 8117360104038119899150) (lf 16175194343) (lf 16175194343))) (node (node (lf 1532059) (lf 94566925910060) (lf 1153042463234687032) (lf 1532059)) (node (lf 17114325179) (lf 9371909855430677545006) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 124804905009178) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007269) (lf 114354578489364) (lf 2007269) (lf 2007269))) (node (node (lf 56628540203047) (lf 136348368306230) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 1117024657037197366) (lf 15638012103) (lf 15638012103)) (node (lf 1153045214564942040) (lf 1022425979412856888) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099734106334) (lf 8191210135125922136086) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1106053) (lf 3424567) (lf 1044953867785797664) (lf 1106053)) (node (lf 61026049777679) (lf 1117015861950873696) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078722576) (lf 9372026971011221946454) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 893003) (lf 1044912086343483404) (lf 893003) (lf 893003))) (node (node (lf 11879456909) (lf 3309929) (lf 1153022671488221232) (lf 11879456909)) (node (lf 34638441930791) (lf 8412697176895033917484) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 78071969841166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312604388730732592) (lf 1153035863346249742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1802380) (lf 1080958477495304236) (lf 999917870841004092) (lf 1802380)) (node (lf 1597507) (lf 8855473078959908634670) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 138001460477984) (lf 1826911) (lf 1826911)) (node (lf 17114783959) (lf 999913472794427412) (lf 17114783959) (lf 17114783959))) (node (node (lf 7046766631) (lf 1035930175722176519) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 9150548933142830039098) (lf 14698504387) (lf 14698504387)) (node (lf 13134568224772871192612) (lf 124809065988156) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260675) (lf 8191093043734633545754) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 936839987327189024) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 1080976069681348684) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 9150666026733141884986) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805189808295) (lf 1022435875957178438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9597722763) (lf 3162439) (lf 1153022670682914852) (lf 9597722763)) (node (lf 26941189365801) (lf 1144046255808168048) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761491) (lf 9371972933313251541088) (lf 1761491) (lf 1761491)) (node (lf 2056363) (lf 882783596853755918) (lf 2056363) (lf 2056363))) (node (node (lf 84023517546404981246148614) (lf 3424633) (lf 8191327243009885143088) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 918829986595913774) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 124807857881108) (lf 16711885015) (lf 16711885015)) (node (lf 9445818464107209818288) (lf 107756703186964) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 158336117121040) (lf 1026916381478387758) (lf 1153035866970128452) (lf 158336117121040)) (node (lf 1630279) (lf 1080976068271767606) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 140752723410980) (lf 1827031) (lf 1827031)) (node (lf 136904835801273) (lf 7674584207470803320854) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1089541) (lf 3178785) (lf 140749836845088) (lf 1089541)) (node (lf 26941055082509) (lf 1080981567239487574) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415695) (lf 9150593979034708475980) (lf 14027415695) (lf 14027415695)) (node (lf 66527500738633) (lf 1044959922884509788) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11611021453) (lf 3211609) (lf 8191345250811324891172) (lf 11611021453)) (node (lf 11879686313) (lf 1008900880973873196) (lf 11879686313) (lf 11879686313)) (node (lf 120960776290500) (lf 9372063014101892137072) (lf 120960776290500) (lf 120960776290500)) (node (lf 16175177901) (lf 140747018076174) (lf 16175177901) (lf 16175177901))) (node (node (lf 5973155865) (lf 3473791) (lf 8191237175415384080440) (lf 5973155865)) (node (lf 499771) (lf 9150422825756193669166) (lf 499771) (lf 499771)) (node (lf 52233044189211) (lf 1022431474689376278) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023651) (lf 936839987327189012) (lf 2023651) (lf 2023651))) (node (node (lf 6778363941) (lf 117656804573238) (lf 1153043564356943952) (lf 6778363941)) (node (lf 5436416071) (lf 1026943867054456886) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738600452128) (lf 124806381404208) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 69826438225983) (lf 1153022669743390742) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1630343) (lf 3440943) (lf 936856480001851424) (lf 1630343)) (node (lf 1062946280693907596) (lf 1117012563415990362) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071978771065159822) (lf 9371927891819419615318) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136904835899593) (lf 936825693675880460) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731791) (lf 3391845) (lf 140748628918310) (lf 2214731791)) (node (lf 3825623077) (lf 8043699245025388494892) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038389123694614) (lf 1022438071088152588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114718439) (lf 855761998687207438) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 918828887084204039) (lf 990896377800671292) (lf 14698373275)) (node (lf 12819325103) (lf 8855419035764380090414) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 1022435873004388378) (lf 6241869901) (lf 6241869901)) (node (lf 8121147479) (lf 127550328635412) (lf 8121147479) (lf 8121147479))) (node (node (lf 96218610196643) (lf 918836587625283642) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564335817) (lf 8043699252721969889338) (lf 14564335817) (lf 14564335817)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491)) (node (lf 9408965512754617893054) (lf 1153030366324899862) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646727) (lf 3277113) (lf 140752253059104) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 1035953267681312868) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948557) (lf 8855446081551400173658) (lf 16174948557) (lf 16174948557)) (node (lf 909355) (lf 8191093036038052151308) (lf 909355) (lf 909355))) (node (node (lf 1204243) (lf 3457387) (lf 990888681219260464) (lf 1204243)) (node (lf 34638307680279) (lf 8412724198492798189612) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061472918) (lf 1022435872199081998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419363537) (lf 1153042460416114702) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12819062927) (lf 1144008872412823596) (lf 140752387293244) (lf 12819062927)) (node (lf 13624729795) (lf 9372026949020989390894) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 124809065988128) (lf 69825364451415) (lf 69825364451415)) (node (lf 1693419988264484952) (lf 140751984590868) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3825606697) (lf 1080966174210916410) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921869) (lf 8486484160886587736122) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108474179749) (lf 127558583386172) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 1153018271965249562) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 96761050169376) (lf 1597573)) (node (lf 12550774955) (lf 1117004866834595916) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 8265105227498765598796) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076843046387410583718) (lf 140752723689542) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403045515) (lf 3293511) (lf 999889283538452516) (lf 10403045515)) (node (lf 62125695688721) (lf 6862972516317008347180) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698602707) (lf 9150666047623862812768) (lf 14698602707) (lf 14698602707)) (node (lf 7584194661) (lf 140747017977870) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429642899) (lf 3219847) (lf 1153043562209460272) (lf 14429642899)) (node (lf 11584834534455803985946) (lf 1026916379263418414) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709622509721) (lf 124809468690452) (lf 123709622509721) (lf 123709622509721)) (node (lf 974931) (lf 122052099178516) (lf 974931) (lf 974931))) (node (node (lf 2617548835) (lf 1080959575597105159) (lf 1153049061109858372) (lf 2617548835)) (node (lf 12027736550504451858438) (lf 1008923970718318646) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332690051161) (lf 91266109374502) (lf 53332690051161) (lf 53332690051161)) (node (lf 9187586568371679461560) (lf 7305658333195195957270) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 565253) (lf 3293473) (lf 120952453562400) (lf 565253)) (node (lf 90673421238059478307651596) (lf 1117010364392734806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845521) (lf 9150611993433217990732) (lf 16040845521) (lf 16040845521)) (node (lf 108807751456828358694338600) (lf 140752723886174) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3359067) (lf 6789194543922755797030) (lf 1171471)) (node (lf 132503030833297) (lf 1116987273641377836) (lf 132503030833297) (lf 132503030833297)) (node (lf 134155184308420) (lf 1022399588180606988) (lf 134155184308420) (lf 134155184308420)) (node (lf 1080994217999302828) (lf 8191093037137563779086) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118759605084310) (lf 8925921287) (lf 8191291218610912624696) (lf 118759605084310)) (node (lf 34638576148527) (lf 8265060175009817395246) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955624935450) (lf 1130525562327777302) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2056403) (lf 101159096746004) (lf 2056403) (lf 2056403))) (node (node (lf 774711505958748292) (lf 123151745204231) (lf 1153042465382170712) (lf 774711505958748292)) (node (lf 5973286981) (lf 1144037459110920246) (lf 5973286981) (lf 5973286981)) (node (lf 141302345490649) (lf 1022438073504071728) (lf 141302345490649) (lf 141302345490649)) (node (lf 1720444884026638398) (lf 936831191234347030) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 598023) (lf 3211569) (lf 140750776483872) (lf 598023)) (node (lf 26941189349415) (lf 1026943867054456837) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 9371954913417183887446) (lf 62127843418185) (lf 62127843418185)) (node (lf 9150666052579048063176) (lf 675616913946230796) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288473613) (lf 3359079) (lf 1153025969352065062) (lf 3288473613)) (node (lf 4094107669) (lf 9150503889449974857772) (lf 4094107669) (lf 4094107669)) (node (lf 122610110881943) (lf 140754333827084) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114718383) (lf 140747018305550) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698111115) (lf 981879285692973100) (lf 972886377069330492) (lf 14698111115)) (node (lf 17248542905) (lf 8486511175887282241582) (lf 17248542905) (lf 17248542905)) (node (lf 15101305051) (lf 140752723329050) (lf 15101305051) (lf 15101305051)) (node (lf 8523800631) (lf 999903577189629972) (lf 8523800631) (lf 8523800631))) (node (node (lf 8486285992611741450374) (lf 981886982408585274) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 8855355991966666555450) (lf 6107537483) (lf 6107537483)) (node (lf 1876195) (lf 107758783856700) (lf 1876195) (lf 1876195)) (node (lf 17249067233) (lf 8117540252421261557782) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1646725) (lf 3440955) (lf 8117315080136474017828) (lf 1646725)) (node (lf 97318524477583) (lf 1144039658604183652) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079633) (lf 8855464095949909688410) (lf 16175079633) (lf 16175079633)) (node (lf 1958125) (lf 1153018271025725452) (lf 1958125) (lf 1958125))) (node (node (lf 1812127763) (lf 3408241) (lf 8117423173124600873008) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 9371954890327439704108) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769431) (lf 140752723230734) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856721) (lf 828744798566531092) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14966513807) (lf 837765197128482862) (lf 8117504245614475083838) (lf 14966513807)) (node (lf 55530505183301) (lf 981886979388424246) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321435) (lf 17181925408) (lf 15101321435) (lf 15101321435)) (node (lf 141303956299961) (lf 1153006177068728342) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879653543) (lf 1144016568994218042) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 8412724206189379584058) (lf 51132727140421) (lf 51132727140421)) (node (lf 8707908163813707907236) (lf 1022431477373730878) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260681) (lf 1153025968546758682) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p36821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ea97fd2ff0ff94c0e1e181350b621444238930191724bfe48888a8a5fb014414952fb902a210e4888842a5f329fc540808ca5ef03b404652f5827a0232979c2b306d512fe16182c1011912de25b8731097d4bc63d386dd07d61f5c39c8546a3c3053c8f052ef85a60b441f152ed8f4a1db436b87d0a5d70d0446848b1923222c2974d1970bd242ca973c0f301194b964468884a5c70aa414552e1920a23928eac58b23a94b7e1a09254a5bb0ebc30c492f925e21ec3dd87218e420c7296dd20f12414b6624985710a754b5e0ab832ea5ab1d6c36487b8a5a71a443a1854ca5a30fac34d526d918249b2967c73305a212d41c38034a59b1b8434d52cb872610ba964c47708a949ce1f08426a3970f5404644a787ca12642b0854c86631ea4253833123960b441699272a58f20f4962c60f00d9129e3d48699045208ac25348759076244443a52c38412199a43cc8cb10f14b0624984d2a57f144c2e747f78fee214295ec6b50e214aee36287b891ef23dc33e49238ede1f3a1f7c7a90e8e0b4416983ef0a9d1fc63f88922a5731ab493052b78fee4ad649087ac865f1ea4112834b065d4ace112869aa563034422b52af8726109a956c8c1254649b2955c4750b994aa6399874709714a9635e92a4a54f087c952c0bb04ad4a8e45f87f712421eaa950c931117d49b629f853d0cea49b294fc6d30e214a7636887d491a31d7c3de48c1925e24cc3fb87f11242230494e47f38fe6234294ec53f0cde1eaa94dc7a9029e0cba94cc303052a0d9294bc6af25021ee294ac49b093a00d2949c7a906b21f5a27bc7a9066113c627b873909e14a46366875f068a1eea947c7a9065d4a36369869aa5170fb41f48034a5131eac42d92878eb61b243dd460d8bb21832942c5e10db20ebc3b88620a507144c2e6528190b61ec293fc20303fa17f293ec5e10bca077a93dd1d90f7123c63fb88f10cf949e633e8921126223c2462c7f3118949de294808ca4eb2494460527387e20fbe1f7803487c70f9c1f18034a413482446052718c4a182a937c8e3126949b638f87b8a4d7178c2f28034a4d324a4452c9051149499e37592659246249447f5263a39a23f2919c6bd2465498649787f71242155c3d5524f8bc2493a92fc6c50f75493e342924ea4bb03441128357051d216e924892e8feb1fd442d48e39232238a92dc213053609c2479c8f30cf9496622e86eca4af02ec12c5255859e0c72929c21724a30b3c191524f8e9e17f2926c45d0dd1492e45f924992622482923c90510b1491642c8905126d21de186806d10ee183e47d87fe85030154307828103bd490e02181fd0346070a920c05503fe09f40ee523f903e052648f8838828f05240068146a47b03740c84145800e00240a2523b8e761d1c27752398c2a0f3c916505d8346070282dc1ff03fa094a82bd05720b60ef48335055a0aa41741da905aa0ab0eec1e09054a0af0f141e09056a46f111491a83b108720dcc213523587920f2c21352338f52087c34d522d80aa48b2918c05504020232917c3e50d3548b60f08033076148ae02b83cf011948a62f087a50eda1d22912c0552449489e0fe805503460782912c1e1003a0232911c05503fe078a44bc91d112d48863d28767243d1216242808ca43f1b7c1a987d0a43b0c3c188808ca4370f64046466d8cda1ecc49087f710f6241c18e867b0e5119b633686710e520c74485891910fd48661a691e8a42f149c2e75215893247de2ad87a70afe47da909c6e108b548460ad815f0069483e498887aa41b0b3c3af8323241747b43dd51fba3f616ca904c7f112651296252854ea40b0ea401a51e98f5247828edc0d1051d0c7e1a186cd042e1efc8f6831ea39f175c35591e8950b32cc8ed8a8512421fdc43d88bf125e310c8e78c8498871e9c2b192048acb1e9c2b29204950b2a1490487af188615546425209866e3044903c7a9029e0d348f04a85950a2c228edc56f23b548160a8859107d6152a900c5df0bf5477e0a08168950b2a143fb892123e12a16659887b117e24bc90291db150a304410a833924020d0c19e8b6f240605048ef872706412a163d48a85069a053c19651cfa40e473a8edc5730aea321463387a702a2476a903c75f1791477e0a08151190a155429e51cf8f7219d43de833d0aaa14ec8ef84931822473c63352058ade164464285550b2e319c3ae849323fd480e068818aa4030c7418f872102821ef42b785730aea321463387a723b547fe3dc91fd8cea14ea8fdd1cd119947e63d3849f0b1a47de1f58546a3eb1e9c24f858d07d6153a8f9c5df0726180a8f8c6af06761eb2621c7af0f5a15442ac869d0d4e1abc6218ca5161202ec1c983e5085d47be3df866b0f5947b6499887d924a21f28f5c2cb063947a60db85ee86571ea419551e787aa199a8f2c8bf11821fdc3f889211266478e3d5866b0f71478610f832ea3bf1ea43dc8a850cea1b3429f8b6f0282089419951dd860e1dea8edc3eb093e153a8ecc67d126623ce49288f2a3af1ab43d651d58f4a1f7c1aa87d4a3a70b3c19051cf8e4e165c3668b6f01a219dc8e7832323a305041a8818aa39f0d045e451cd926224ba542cbc90ebe0b4454287bd0f720cf41a286c116de08940688293051e07fc0f051cb8a9a1d1c19844a78a9a129625284a70069198610b82151555197e32f808b0cc1) (ReplayFast.packedGroup 6 0x4dc479a804100de0074021807d0d4e21ec0ee936311ca252c4bf89a713320af412a83410d92084449748e59e6a4df4440c33f068a27ea43dc04100864e2c9b88f3526fa4e1c42cc34313a10a66037807d003a077c79a893f053207749b1833d008a17ec9c0887b132e279c53a821323d617640e787630d962204482885911ca1b4c138936d0c1521ee0ef8f35127e0a649c086af059201bc03e801d03ba4d8c19e80450bae4d4c4bf8999042a0c743b1887b10fe24c448c892112164e129a9c1df1e6a24fc14c9381036e0074357806f00fa077419e821326a647ac43d89310da64dba9a9c1b726c6010c9a989eca7174d5c4a55389839e182a9c3c04100864d5c4a9493f8082010c9ab83370676254a14ccf3505324e02428c6cd125d0a66357833d008a17ec01b8773135a270c49f8979042e0b2c8f585d7036e21ec49888d510a221942f685ef047a0b9417581f907820a640978876a70701149b447f78fee21ea9c0c33d26fb3cd4020804326ae01142fd894b12a625948f590818d4e4ada83ec73109b21e7279ac06f00fa00740ee9363008601049b980450bf60d349b8937d21020cec021894b12ea25ac1a281cf20fa0b8c79a508180de01f400e81dd27024e0c037807d003a0774840899726fe29d2840c6af036e0b243af806f00fa00740ee804326f24e1c17282ef21014e1e2eb804510d62234496890f270b1ecc394855109221d3425e53838086269c53f8a8b26ef06dc9bb5381929625d44b5937f868a073c868537d808601049b989c312f2253c35381b704260cec9be823d12f201bc03e801d03ba010c9bc826321014df642a888d26f724b48f853798086429a9bbc1cf20f54dd635387aca6c717849b15373857a087c12a53718ece4d129b7c5d711aa21442f6823d26db188c14a8712a6d742347ca82f320f521a64348853920a214a9b4c527096d4d9e0208045090e10c29b2c6d308fe11628f5c21723d54d8e3248769261d4d860db90a2a6bf1b4c23f8716a493124c2bb853c925f1eb4924892ea6bb15dc3dc52b7a56e21ea9adc2d50e914d6610b833f06394d5e15e825a91b70b9446d890510d14d5602080430556086c12a5353839e42029a7c2bd269d4d46305931906394d3e021804104b54d369238880a697160c2e95349836e36229a3c1e91b594cce0369333015d4d1636887d0a6571b4c23f8710a62b1b4c389530f8d9e186a709c045097612f427d85510b65337e24c8563097922fe45f8931119a16ca4b6c6d505661c4a2fdc5df0e9619442fd41df83be0104021896d0d2e384c386825508ee1c3432487a70f4a1ea466f930ea627145c2774cdf808a1e9c3d2873f0e5a12f425d8e2d0aa2145c66f897512be25844b5895b07be15cc3ad91e525b1337e020804319bd366648288da99bf371c6cc823719bd4c3e5108a1313aa2554501875b0d920ce494b847f140d4a5e2aa92969c27077c020804512da19243d387a50e7e1a5434587a90e5a1c5c21582bd097a38b42a88e131442284c4ea89551406281c3ad86c9066e4a5e2b992969c2701040228e129c5b149c25d4e139c5a384c2008cde9023012448e881101814bfe36486089c4334942374d43915623ec41e47fd92221ff40364d25915a064c445884091734bfc03641dfa62625b432e868b26561c5c98793150c92179c3a0873d0d2e1b8c3b98e2d1afe039445c879705860234291813b1a4a00ec6a18e21076e0af415981c703be488c0d74db191b224644934d439a4a00ec07283b100660dcc70983bd0566077e6a1804b1bb204cc0ef8db105e607b443b48b99c5a35fc07287731c6a0f0c09a85b108de22a448888b90a214d0e09c808c84fb09f40ef5341916a20a648e8828a67b14c40464909924a2424394532b92da4c4c24187350e5a4cac3ce870d267a48723ffc7ff00d94cfe0c9931da63a20b299ece351b8e1cfc39a86970d16014c028805500ae350c6808db1051a388427a82650996263240fc91f103d4cee2ab8c38a6730cdc5645337866e2b4a99ac3bf0a214cce98887faa66322e4488932f9076066a995c4832655206643188cb10314cae3cb870d0cba14b4995808ca65b155c2aa8a08a6571a2c028869700aa0a340298dd91b8e350c6808db105e609944bd532981f20452403c191029305244035327891a0232437c91910dd4c9648c890b0e514c8e48888b8a64320dc98fc91d10214c76488883aa6371d6c36484f509e615bc1cb87c124de182298cd2e111014c5e18884bea62b1a54345930ca623247c403530d80a2390e02b845492db4c3c989868b0e261c444b68043008a390c6cc85e91c2525b6079872d0e6a1e6c105930d0f4a1cf434587a9011a48c401280570c360af41ae9315262227c454689c712da06dc19b834121314c467218db10c0e3882987d3130e7a1cd4345872d26224c3c32887130e2217ec3cd85fd041603cc022808d004a4c5610582bd037d4c3e98793138e6a1a2c396865b0e220f5c3cc530fa61e4c543d48dfd05864c4a98ad30f0d2e1a2c3d487171bfa4c4c0788257066e4c2a989d313243a0cdc4f35313866e27a2987cdd9261e37f2988cdfd06223764987c2df1a494c3639a872d0f3204f43cd530b86762b2a984c807123e20aa983c4830e2d292e5258a4901194c165308a6301191ffe3ff810f11f6208a307c06d0c1e)) (q (ReplayFast.packedGroup 6 0x13ba9f4c76927d14b3e32392ce8f9f1db436b87cea7ef0d2c9d653f58d7a02ec21653f3a3ca14ec33786750f56216c3dc53f1919e23343f891cd23c547fe8e691fea7d3191c30c861f0cfe1b6c93f93e903b94fbe27d8776a7db216c3d653eb834e06fa198c15706614fa60d185fca7cf0e4c25e53e58dae1db4310861927c7080c33453e1892e12d2063c227018e0a3a9efc89911220e0a9eec20303b94f6e49587aaa7b306ac0ee53d7a4ea14ea9eac381111601b29e9c3cd079e1e629e8c77711be244a9e7c56d084d26b63b585210e9a125c4d683d509750e3e35c838f24014f36484893285b30b642f653cb844a0a4a9e4c8c511e94f1e3f88914a78b4f043cc53c38902174a9e0c20f0cc54efe3138778a77b0a3c148822303c14eee43187faa77307bc3fe53b7a76214fa967c6b9259d4ed63fd886305494ece7e884cb23114ec692587b2a75f15ac2ea53ad844a0caa9d5c3eb0932158c2a353a98fda204a9d3c11710521fba957c47507c21ae42b392aea74b1ae495753a385620ab404653a18aa60f7c96c539f8ab2158c8e2539d8ac212642a3539b8aa64d3a9ccc3530dbe1f529cbc559272b1ab43d552ff8d724bfa9c3c6ad0aae4a8c9ab537389fe47029b7c4db0a654d5e2498557269f0f7c29d53338abe151a485c76f0b2a242a994c205038d4c0e106866285770aec15b808ca5ff1d3c967c393240149863fd8863054d496e35685592511495e27f87768647085c1915253841a199a91bc7671215114e3468452a41b0dcc1d8490b8dba1f3a135c26b11ed21ee485887aa0fb0b4c967493180724cca492c5df26dd12963d384a4923f0394981491d8d42498248cc057246d245e1a0920c922317649c3490f8e7241f2486c7a7269d241e0259328920b176497f49038d6e4d5a47dc6b726e509f602a827c91f31b1c92d48ed8d7a495a475c33f24a517ae2eb85ea8c13176430441b9807a06e21c1c03f07050e0601f8380870b00fc1c240ab807202aa056c039015902be01c80ae822f012c08b41158096045208cc04b0231044e02581128187012406140c180920302062c0490189074e02681d283ab01340ea41d1809a0742087c03b021d0e6e027839a873b013c1ce4399809e0e621d0c04f07410e7e027839e8c17176430548d7924a235a401c9311005237e49888de915f24c4457401791f6005a426c8fb1099211647d8844901723ec40548d391f623b2430c8fb10c1205e47d8816915723ec455489d91f6227244dc91111d5224e488889290972444425482d922220b2410c91110412236488889a90e72234439486b911a21aa42ac88d10a922ce46988b291ef241447b48ef920a240a46cc919122d219e48c8866912b246446c488b9116225245ec88b117922b644588ac9143222c45048cb919623ba444c8cb1111218e4658862909f232c42748479196211a3f6c91f0fd9224648f8890906b247c41a47eb923a1faa464c91d1191221e48e8886909324744244729921e1ca247ac90d0e51200e48387288cfb23e433e480191ea19f2036c80300d91fee400806c8ff31fec03647ef8ff201b200bc7ef002d1fb63f68016910b2214446893b0f8149c636185d924e117b62eb85ec8bdf175c2f742bf8d6e0afa9b8c7a526e14d163d29344a61f1784987535388ee4d4a79ac6b51e694a9e35e92a6a6cf1ad49b351e18f52478294ec7a525394bc62c792f092471e94491428183fe0a0293fc5df24fd4976370925ca0bb07f482e5239840648e290fc7a5243d077602a81dc83c301540f041e580aa07921d8c05707611f4e3d287d28fa31e943e847d58f4a1f523e7c7a50f9d1f5e3d287d683c701540f141c1808607022a5c7a70a9515263d3854886671ea4199454f8f4e153a2a3c7a70a8d15363d3854c835f17940d7437b8bc60dea310c5e10c4104860298120817b010405e45fd8bbe17f2300c5df0c01187e2f0861e8c3b178430e461b8bc2186a30cc5e10c3106fe02181be838f010c0e341c38086070a0e2c04303890e560228394865b1ea419645ff8bbe17fa301c5df0c05129e3d384a6a60f010c98345fb8d6617ea9aac6b726a94b4e3d392d2a4fb015493e52218fb648823f5c7eb002d4e4e3a6879a86f30ec42f183790e914e46349822b04521d249c7c4a1094600d29c6d04322d616c48b8538b8d261a44052926aa71305bc0b4809901794e1e364860aa70b014402a828ca70319443cc537d8d5606dc11e52dd8ed61b4c2f0864925b94de602b84f0a6df179434981c304a90afe15f893e9dc73b8c13290dea6db1dac3a685170f39416682c85e9201d38b624b84ba8f471d3471647a18f421cac3d1533d87da033c052452f8a5e4cf29a9c6d307c2115a9a8c52309e14d3e3a684990e914c1e03a802503853cd636984770e2d26b63a6852b0f3124fe369930685330a6403c807d00f625b4324807f244a0acc36a835101a20a42485c94f12960cfc4a948e58bb21b2c3b1938890f725ac4a7894b12a617643658763039e085c9a84859842e214214cc1df05324dc479a893f008a17ec43d86af10b2265c4f38a7f1103084c428c34310a121660ef8f35127e0a6443d9371036e2164440897f134e0d049bc48819102239242cc1df1e6a24fc14c887b12f2077c9b888e510b226b2472c043036e429a43dc0450bf621ec9a7896490f7) (q (ReplayFast.packedGroup 6 0x1442acec04f1dd2016c02f84c109c6143477944e989d213b43a4559b8112021c91655998402078277cc04f1dd216c42d38eef08723be2acbc1a3037d430613690c0a943124ca50559585a208a419553dd8c424f7430c55938c06082490055918d7a0962abac7672ae9563e07780f3085556363bf87890e91562e1b3870f06c90fbe0b083ef2b15561e3ee95868abb0f942ae854aab170584ac5833287df1d1c1f7558b8d3208a411584a4ab13124c2a15587869e4a72ac2d21d011a19743d05583857a1c4aac0c75f0f755496a928912aaff081c0e3557d8976108425c557b8eba124c38d5435a6ae155ca1a5579a7da1ee238dc55527e51c6638d867f0e3155de35a84870e21492e9258540aaeb0d3c3e8c7db0fa155ce36e859b252555c63ab855509fe55be3d593c70eed55b61648765100555ae3048777072e13ec2775569872e1174228556791be24821f8c92911de1ba21f7c54f07e20fbaa9cc3930d7254e2ab2c3af0ee213ba9aec75d26b9558e3fe932eaac318c43bb555f85ba17b2aaec37d0bd5556e8e692d4a3e71d3c8f95559aa561ddaaabc7bb0cee0c72aaac77911b22402aa9c6450d9e1c4228fc51f0ba555463688922aa9f523c3dd554d8412071aaa5c2c91005552639c849b0f32551e1ea8394aa8b044417e55438d8a1a8c23086e8aa83085418e553f8c460a54375553d872617eaa9dc1a303b94fee3a3951527f613daa9cc47524e554de46b88feaa6b529c49a55338c6217b4a98d52b0ef154be24b8532aa5b18c42f5552b91ae245248ec6c50ae624743dc55298d72109c217920101e2196432b808caa4f1ce43cf5525a39a1ee2a91c3370f59498e93187b8894f055c25355218c0e471a9ecc4610ab216ca542ca85193121ce47281cf11ce21cc180464f8c9e4f64310551f8cba0a64046551d891e03b422d478b820a041c3c587810e91546e13681d0aa3304e43c787852a2f048440dc107020a1d22218c8a1103510a611181db0db60a2a212c4310d0a10a220ac425082a1a6a692c0e51a4a11a2a8ac2d1045213daa89c60703a554460158033072a02f43a7950f8376543635d85fcaa1704e41008312aa1320a40895507807203843f755058be210641ca44e18c2213841d8550381ba00e402580f90ffd540610794ff827a1e5c18954fd8d0e1a6421654fb87b2123c37f86f30d354cc6998850880cf224440f806b00ce043c00a81b5070953e6359866488b32284419445388a611627eac04f00963f52a7bc6d70fad53d62d891c0901f222c40754f38cce53c60438532a9df03cc24754ed810214caa75c41d091d004e089801303a14e761f2939ca9d31cac39c84b8a9cf19fc346842ca9cb222c41354e3812a2042a57c6a1295d53861dd87fc883f1a1434c82528823104420f869aa9bf07cc01e804b02524b12a6ec20f07b61e5c33454db8a661d343b48748a9b312ac2598748a9af049407c810f29a7534c06054ab81d252aaa6ad499021e534e4108814a9a304243a454cf81f2043aa60c0f9298153360d381c2900b02ac4088804a99717d40e154c98bee19a2a63c00d015553160348065001e004c055947b021d530e07d810ea983241ca5fc82b103e043a423c84710490756179819f03a952e604894b890274c4440954bd817a1aec34d82470bf952ee04880c2a97303044099311015952de38e8725296b1eec8f6831ca9670fac2c8854ea9234e3ca4884ef240b047c90254b1840a070aa57d2670f5552069459480a85b15542b9942ca39701148e554ada58a01b441788a1022e00541cc54ab812e02f2a54c3e10ad64fd2a53c8d90ef152962bb9402a94715cc5a254a18eae13fc2b884d0a93f45bc8b285a92079527633587baa937036406b9020a93302540604eaf81ca036c757446d905a044a233c46700ca11b2a4bc3c31c4d525642387faa927409488a85b1221952469c784f2a41b0f24906548f91b224d2a46c2490381522e69082e31b295226900838f2419521e2b684b8a90b1d7ca2554838d5e1ec2a40c6d90d3551fe36687c0a8fb219c173547b9016208aa3cc7530f7951de0a084f6a7234e4419551fd8e3e47f2a3ac2c905f951ce49c892b28e31efca37c66b0f5551b63a9944aa8d71b643b883af0c3151a61ed8668a8cf06dc2f6546585924c92a31c33723d5518636687bea8bf1d54992545d84360a3aa2dc0dd015d51660db82e4a8631ab4a1854578d4e1abc58154558a4e1e62a29c45d08a95146904853ea89f1b743ea544da5161a6aa25c7ab10b61ef29f4c74b27d1512633c853aa88f1ab461a54458fb61f4e3b387d2a887025c01a54418d5e1eaaa1fc7690c4150f63668b6ea8770aa41b4440b86fa102aa1cc75f0eb232daa1bc2c9285d50d635693b0a867479493654318d5e2b72937d26f11c950be2ec8763264950b646087bc935b26b49e0542b84564a3aa14c0bb0d7a509e10d82a904ad5096401892085db0bb43bd54238e4623daa10c0e5258f4b1c0c8541f8d32095a0f1c20103c5507625c84b70e9e0e52a0dc49709715066925853ea82f0e1c25a541589325032a09c6dd0fad5046040848ea81f1dbc3eb540d87d6151aa05c3530fad502635d8602a80f087c19548b9917211aaa02c8c512721ef2a01c75327e5500649993ff8fe21eaa9fec6a70f554fee1159294a7f31dc41d784970a26) (ReplayFast.packedGroup 6 0x1141d98d331a6252f4a698fbf07860f147e08fc72c4e17dc10484e129b212bc0d3966d29ce53f40e083e30d7a1a6aa69c3b306e65acca5e8e5f008a534ab59c4190bf20e52a69cf0100ae01a40328d331a6210ec21e84330d363a940d2809129a65ac2a5ec373076634cc69896b31f7e03c420d83952c4e1d3c2fc843b0866026ca5e56b386e6015c02283b31a6634c41e183c51f823f1cb1385f704121384b3694d9034e070405a8034ad63530c0878f7d01ee028401a56af80660702b1fc09100d20194b1f8192ad5b1ab41ef855708095aae3b79344ad5305540a9926aad4f499437656a58e621ce43ce490f89e21dac48784eea9db4c7c41480c1001a044a148c08529d90a26148868f05115a8e3638274ad43176436188f0ad3f24ec3df569d837606bab4dd26b0e9a0dcc3a482d100695a664948d990bdd5a5e35a820d0e1a472c21356958d42548ab49c217122d52fe07c94bead230494a67568f8fba4d12287d2c51176143ab46c0e52ac55a2e35985fcad13106c05e5687845e0712b42c0f7021d5a0eadb863ea9a358b41d8410b82165342b40c0912d0147ce35c91f2ad030354056567f8d7217f2123c2470d3559f601f83bd2589538e0c994e3106d59ee2d78d24acf30f34046567789c21d22b3ad5c7150959ce02795628f0f2284036477d87824b1a12dc7870efa206a128c2510d0e096ab38c04f0ffd59be1c2888f112e0e6222cc459073959b6017966b8bee070ab34c5b10331599e0b1810caccb17dc3325617873a585c1c256638c2a0782b30c3710731597e1e783b0acbb1d3c0e1565b837e566c0e15509aa120642b2cc093015959060969640acaf1dbc2ca9412acab0edc1cc55e3841e023243cc5630a9b12642a6430d825207ec089830d10f220c2a5fc125297e578ab29c0d52971594604880d50181535e04880d529ad593e328964d8d661c4ab25c0f92c9121d60c88875061959260879647903e591641c8190a6e304f491847d98fb24dc2b21c8390335590607c960aac7f204441b454989321522b1ec04f29c158ee00d8023011958e60d382d480330064010808cac6f100c056563580964b1ab19c3750729531648488e10c1921163b587690761210e0358237298a06e442188451012208c055800d021d58c6107866498e730cc2ab8c72ac5f4834b16c6d90c3553ee104804501e2106cb138027005a0dd404680bd0a52091ca7d562b825a530a04dc09b013a1a6ab14c03b033620e441d881f00131ff4004810eac4f17dc1ca562584da030aacbc1fd2b2d1ffe01d87feac4700ec09883c30ffd58861b886070735587e24b84f8ac3b10dc221869aac370f5c2e4848eac330ed41b883990702585e4488898ac2b16442a34283888e113c34d427b84f60a0c34d561389960452b08c0870112185433354c987aa532299fc12701fe4cfc089560f892e145c3a684baa9830494a60560d913a4b140028398a79303fc08093c90a81582e0c9923f021d486e079921aac130254061560789963502b02c5ed11ae2382b01c6e72b7d380601f92c49bff38042d88dfeac0338c42d38e3a813f027c93555ff9aae16c46aa55fd80a6040cafdc14d24d557a6af48d851b960b8c6864cf581ae33d2afcc6e71ae9578e07c81129c1f18946224e0d9c1a383c1de8e26a68f578c9a38d94abef1c2c32f55f5826a04b468d55f38d2617842f2905b03c157c6411810eabdf010c0208258abdb0374af5c093015552c62ef85e5296157a6af48d1105ba341aaf4c2df05c23622af3cda105be3422af2c5c727a5578e0fa81ef1b01578601f803d1b1938361e283c11c19577e06e80e519a55776344869108a1576e71385b11c615766aeb8dc303d636b2aebc1f903de366aadac3cd2b6938be7178e230b4e3892717c5b10b5238baaeacd1b0b623462ae9c82f0229574638693c0a68304549a08508ab9f035496255cda63e030a0a4c14903255426a848836ab97177c2f295aaab93571c64886311931571e31386291925571690788649ae317a46b855c3824e0452ae0c04f009634d2adfc0e324c156f60658456ab77177c2f28209038556e62b884930a79249603c808301e203cc49255b791961feaadac5e10bc6136c1d84e339c6638ac2d88d7cab67105cad8c3d107290ae615c820f0e2556be249942eab5b0f44078841b091d53ae2ef85e100ee01d433153d381e253aa9ddd3bb0541057e39b872f27a5056e0af815b24d556ae10381c2ab5304b40f79502ab47386c71784cb1a79567e2ef85e10112021c331559d8d8a1d4c3dd55198aee15cc5f34d0197ca15d45f944e9809613a4756460f8c1e1422469c67f0d0e0a3a274cd0119fe013c0268ee91d8e13a430a86172b46234c3cc879b09c65462469ccff1a020134763804f1dd213a430b95a31036234cad28ef29df31aecacb48d3ab3e179c0268ec72a163b5467f8d01009e3ba427486172b46206c30a8efb0c0a017c02e87750c7e234c45d959d1df20482acfc04d2b3e3b1aad3c1ab05a9568e0268ec70e9a1d3cacfd50b24863b54acf8ec0ab43490cacb959b8d764802274c04d1d8e013c7748d0119fe568c0f0802f03565684274959b024156860268ec7244e3b043a6950b2b41569609d84e30241568e0268ec7244e3b040268ec70402568676a959f85c23a7a77cc05b00be04ec75b8ef31df2)))) (q (q (ReplayFast.packedGroup 6 0x9c49238870ad93366447785ed046a1baaa9fc6db051654fc30d56c78c461baab62c0cb08a55b0e35385eca8331af4217448987be155ca0c93fc890b122424256c18d3e18c46cc88ef29fe0ffc37456bfaa6a5672b5ec62711c95aee36a821b05561adc145924304a5534e490867729a55ae610d86b70d3552a623a94a8ad6f18c4b3653b787be155c9db5555aaaa1baab02c69f0c4a5814b3b56b5868a59b4a47959cad670cec109829b2d6347c49be968b90aa24b29f6d3ed0f754c9e2459326ad13548c96d9462acef1894472554185960cd4aa0566d860e1d643bc54c58bb25312b14c12d2c5156163f19584a79312549e4551f8cb6547aa94c74b2a51536e2f094daa9031784a4054918b2e52429c8c7a927214c6e2ec931aa0fb1d1c83e52ef8d424bbaa6ec6a129b9045e1dc8116a9f70f5ca7d560d809e5832af9c6812be5582e096960aaa9312acaa4464f8e76193a1bcc05706f1482e3af920a901b0f1c40648438796210aa5cc0d5297159ae3a99578accb168cb204d01aa323402a81c1272a0553ce1ed94f290e71d8c43954898d725222a5bc673296d50061679400ab031b14ac0566381b60302b10c3c12c41584e095961285731adc15c563f825a043aa89c1ef2a25147e2c2851eac6f16249e153bf8eaa4efa97ac76d25e9142e09d850a9f0708247c15627841259aaa82c3d92a0958561ec96b4ab9b0f44b5954cb8412532aa64c2092991554e1ea9626aa77080cb31552d87d65852492c681124953fe34f952ca9371accaa9548d840a5232a2bc0db29353abe0738eaea8631a84a1852cf8e964b3a488c6a128ad241e3ad8910920b0494483485d8eb6241213ec1ff04f90a9606c82a52b9a2172a7bc1fd2a7513a602484e88d071db4a7b41df8d06077a82ec04320b953f637080d10525482e1a0920b25bd500610a8341063947662ec91d9250d4bbea00958082a70f8c977815309ed53769f69580a9ab4b9449687aea9a7483c18e54c7a4121f02a5ed2e10c1552b6335867129694f960a7832ea5eb1664a7b521b84164bd27e3c395005a02f27dfc205037d142e27281208a0f141c034850a9f770f0c07387ee9f531d3c3004f8387aa599230fc7710c3d045e02784cb295a5834001882f022d3df601781209e0307bc2f4819f0371397e3a585fc901f165c278438380d6018c057880f070534ce36987150d0a115a449c51d09e1218e3708454902703ec098810e901b07ec09b87fc87031adc38a400b807e224c3fe800b070117d6347869908b5024e0498fbb077e3f041de8fbf243617d4780480b84ca0244b408813018517d603480650bea20e40c88f828beb202c72f806900ca4c4440f85f5021e08bca6345f581263eec1e08fc7101a08244058e5f077e3f041da8fbd00d201941d98d331a624c4440f810f001a58dcaa681bf1f8617d401981a7095259da406c0931f760efc7e08f95101a04f4a5e480da7ca024c7dd83bf1f820ed47de83c11f8e0ef47df83b30a6620347d48843875e5ad2406c80b1cbe024c7dd83bf1f820f047e3806900ca01ac11b88430bce0dfc17080af1f5e2034a6e88630dc60a9a405c0931f760ef47df880b1efa058c7e18f011f060ed47de806900ca10e421e8fc51d4a168c408c1932c1620dc0068810a973100ca5c480b90163c029f2c0931f760f047e383bf29a63f02405c80b27ca3a92405c0931f760ed47de83bd1f7e019404a94d510162072a6ac0fb00d2043a9f2c0931f760ed47de83bd087a3efa051d3e50cbd024e0498fbd076e3efc1dc8fc12436028aa61c67f0d1e094a90dc5c91f91028e0498fbd07763f1c780921b1f2a53f40498fbd1e02486c7ca83bb1f8e0edc7df80a30bce0e4ca6187091f91530e0498fbd076e3efc0348065076656b4a7796b71cbd028e0498fbd07723f041dd8fc7076e3efc1d980a2a9770a9c97dc8611079486e0498fbd07763f1c1db8fbf07723f041d985f70412028e7e487090f2219a2049c0a301263f1c1e38fc1095e05a2049d21b00560ecc1b994ff2a0a10ec6998d3108661a6c10e92fb0126397a97dc0f12d11486e1d9837329fe541421d80a31efa015c022806900ca34cc69880931cbe026c01a80f7087a3c04a6a8ea490174c7c21e80c11d49024e0518f7d012653fc0348065087a3a9406088151042530c780419d841a486a051c19d1e01028605180a10d3506760ce8fc7078e3f0440584af1f85202e4058f829f3b1d3cb45480bacda397ca7f84391f8a168cb1f96ba833b59b4a7f880b033a138620b816e833b5ac469983b306e653fc21d8d312a0a1a6c0228057014200d40d48f9d035a067472f84e11f2a0e542f3874f25f61d24256816ea5f7019403583b30c222114b5a843d1f523a9411b826503724beca5d56b1886653fa405c37329fe10ecb368e5f008a34cc698802f2d720fcc405840f08321a6a405c05700d25ac4411880b2d025aee21e8ea4ad7359b472f94ff09c23e541b9806900ca0ecc6998d31072a179c3a7810b0c222114b5a96b790863ea2b5ac70d24a559b6a7f837300ae01140348065076634cc698809901e2106c05e839502c61aec7e18f011f0610ec21c84331f8a1a6c2d1821d2c1603dc01a54ff89c23efc1e18fc1078a3f1c7808f952cda53fca5e566d9e0253f610794bca9a71e447e454bd85c23eba270c37300ae) (ReplayFast.packedGroup 6 0x612c22c7232735610e1a898418b2e480ac1fc4610d461bb2c1ec6c50dd160ee35e839307c210baba5c6cf2e950c263ac877706121dea56bc5550ab22b5aaaec6232ab90c263ba85b50b6603941e28308a93b245448987f1239a5272c1cd1f90a6560de07182a7306b4bec0c858338e9e4bfc1c9862327de12d2205c0a708155136369944cb0630fac2a745498ac61522c17c5730aaa512a968c7a725a160b6499982b8fe25a529a0c12b268149de3a784bd09720e4493b58298776558ac13c6230701601e19b9806b04b068cb1358018a261614c0058238ada05a2c10c141303f15a40b4581db03a23da2e9c7e70ba5607629c9324b0370b3c18381b72a820cd4c0cd7d510fd0c2e2cb956486130c2c18492c6b02f085435288f6a3bb13fc8ee581588fe16242e8581382f605a2993c053023a4c9a95fc569257d60461be84bcb01f15bc3e0580d8dc2600aa2ec0d106a20aa4370945cb01713fc2d95809878e1ff2441d2e51276220c46284930aee1f0433a8542b00f1d64bf058058ae64e6ac01c0d10519600624b9564afff052c01a57fd8a265592bdbc3512f6d5fee1d784f8afc30b3c1a094ad0f5a5f84bf157f98106020418957f78486092c34d47f78fee08fa2e9c2bd0ba55fd6367861c8ba71adc9af451b8b0a147c2e9851b097d5fce2b584870ba15a4e3669692afe30504b6a57ef829a03340c557ed8296047c0c457eb816605340b557278eee1ba427d9726afd31a5c14757e786a25b52bf2c55f23f151d61839474afc752b49f657e1924219dc90792deafbf085cbed57dd8d6e1c4abedc31d25b61ecabecc7dd1215537636294dcad9318c4b6457d7843a589abeac86705c95f4e8f88ac8afa30eb43105293a51e1a3c94957cf8d421eaabe6c08105894a9e15e92a6af97175ca1293fcaf930ea41bd57c780a601440c257c5808a0104217547da8fa249abe1c1b7211d5f0610394c305715efe0e7887f10de0beabdec9350f815eee314875911c62364b8782ef0ef15ede2cb80d12f6d512604180c92779065e4938921264a4a84a244195832a01840cb57b982a252caa9fc929124e4b8446c953eaf6f1b84a3583af242617d422983e1051e0f6415994eeaa7f5c2c177970ea633088ca9f48e58c5223ac98c88e4af6b1b544b697b38512080c9de57b186764fb2977c6c525dd5ebe0a891f4aab315fc493554586065512a7fc6312ab253fabd6c1cf2e1d5eae183914eaf5318a430457a78ea64aea904d24924124d72bd2c6c526b95d6e3dc89352eb624cabd1c5e10cbe3902bd0c2cb05d55e7e1a1959cab8b0b2c10a81b70642571417554b585961d4c1a186cd042e52d2bcec5ed05ae1de2bcdd2090a795e6635286a315b15e5e99288c30a755e5606886e125621a6414757938b2e0622bc8d20f11a95e3e41b8198af1b0cec57f578b857a0da2bc4c1512f0f1644901531d85660a2208cd31d02315e163478256af071b34b3557818d664802a4ed49d0f5515360a8854caeff24848e6920f2aad5df63138906aef715448fc57798c4e519a428c339042a1abc4284c918c6232428f5c33723d55dde16594252a455dd634f88f6aee707fc162577192221eaabb7c1a70e915db63b787488a9b0fac2a6576b83620b92bb4c15723e95d9e2c79412aecb0ebc3b886d927b9476636491d8aec71b349f6576192564e52bafc64528d55d7606882888c1b073c306575ba64a49d4a2457598da65d5e23b8714aeab4c7c06257538d9a1eeaba8d1cd2b395d3e36286a127d952de068818c8e5352dc394932525ca24d4aab54b78cf652daa6ac0bf04ed47aea6a91eaad731b54b5c574d8d6a01140209746a5671e9436f92b2ae97191438a52938ede166494957498b264e72ba3c47707c210aa155c2ab04364a92ba2c4772e870f849fa57418b5e442a1adc35b2e7f166ca09573d875a4f72b9dd6ff085d552e3ac954aae731b5c30c573788ba114aa05c76f0dbe502ab9ac59b0d05502e2cc940aae6701140218602ae6316a4895572fa9560592a2fc5d928bd5cb6053816aae5721ac49657298d221d222a5c55f0a955ba62c496e8ae4f11742e6553f83b654fab92c74b2da5549e3989526ae470f143fe57218dc2115ab74c4752dd15c7e583862516195c763b48618ae371ae472f484d909a20f2b8cc05500ae1882b8bc1d1109a20bab78c6c32de15c56356971387be1022b88c1410a8123e60e788f8ae1f1b0c31487550c155c369908192ae1718a43aa8778ae072caca358b328aff1764b81454b87d615fc2a5535b806200cc9ad570987d64ac2b83c0a702c95c1606480f4a5a31b8496848898dc21142418c889106154dea9b86e88abb16040a8855cae071d849925701889a0a4ab7fc6850d320962b7ec22303b606bab7dc04300820942b7cc3f70dd948be35a922ea8cb1d64a3256f78ee24c3ab7ac0ef01795bce05d816eade318a437556ef844a4a3ab76c41308461a6aa99c69f2a655baea9b86eaadd30f8495856e78d8e1baab72c6472dc71da430d56e182de03bc9c456df8c4606c42fe43ad80ae0eb401a48df91be23f2b6ec62919515b6e029805103195b66ac9866724015b5e0a7832cadab162490156d38c06564c0df52b18dc24ac2b68c22506ae0cca9ebd35d092615dc9eb8932ad9f23c447e56cd857a5b2e35b871690e3085c16781cf05f6)) (q (ReplayFast.packedGroup 6 0x4a8e3a995352f4d4a7e2938c158e9a1e72320d5b70c81304e23091fa98231b742284c09879a0ec2600c76b0f3d2fde1be84b497d70af49524bdda76a07dc0fc8778970b1ab42a9871f25464e6a599c553159b4ae4a3987bd118a1c7cc0249f189fe46fa4f7c8c124da1efc462866b27b512163a78393084a564c24249eb87b2578a48ec3eb30bd22fe2d983972e6d15762ba83098eba4aea0adc15b0aba30042ac855517ba15945fb415b8aba30041848c1502b62fac3ae857513de27ac56684fb09fe13f42808c13123a22fc4f88c11257624dc499893911de1fc43f993fd253e16da4f8c55d18020c2460a815b17d61d742ba89ed13e21f8c5c2931718121a9ca25833d068a2ccc36a82b328920dac23e921ca62f1f8c5c286512a7a1acc5ee896d0d5a2ccc1a2944a917f304c48e855d18020c2460a815b17d615d44f789ed13d627c445f88cd11fa24842db93fd18124a7c60887e30bf6194438c87a107224c5a94fc6c50d421bb437481f901c65a0a48ec55d1802117445f892127fa302448e929f18212b362ae8c01061230540ad8beb0eba15d45668c11257624cc49c87f10fe64ff42d98c0908ba4a7e2308bdd0d720e4c1f093ce959b15746008309182a056c5f5875d0aea27bc4f593f10b6616d422e80e5117e244c49093fd1812247460987770ef60f140fd8133258d2476359845d0fc6194494f48bf8aba30041848c1502b62fac3ae8575254247343dc86750d9a4b64599970917ed0c262ae8c0102b62fac48e9333182613fc1aa83090cde1a843578c11159a1b443ee85932d9a1f545fb845d0ade22fc96c430986aa056c5f5855d180224743d583090ade15c45fb94130e725ee2184d3331826056c5f5855d180213fc49388d912561fcc5c2891d13de27ac184491d8aba30042ac8555123a2f72999c3550b3651128fac49926652476ba48bf68abb1574c348c148abb24745ee91f50aba2fda902c5270ba947d648e8bdd240a162423a91f50b9a149c60951f582b62fac3ae91f5181215dc48e8bdd240a1a9c2c496e908ea52a459985d1159a1b349ae9579126e5b243f38c10923b24740ad91f717d548160ad8beb0ab6159c5fb8bdd23ef15dc9c351f58ad2056c5f5921517ee15dca9c938717b9247690a8bf68b3315b4c19415b8b3227b44f88597170a125c9028c1130b247dc60a8c010ebe5ecc609876b0a2e13cc27783a928162f7448e8bf723ea48449cb815b121a05cc49081ad03564734a7e92911665502e2cb92051822616460a91f718022e143af86a128155ece5c2875f0d425ecc5ee940ba73a502c5fb89210ae6473495d57b38d422e1423093970ab224a497788ef067a0d1437686e916660a54311863101a20a244698c09244e55463a785fca40b165c9029551182948165c2875f0da6165c2cc89ed13e2622c49987bb25221ee419e8b3301a2481415997b3277a0a2469981d708fe621c600857317ed4e063a7876b0a2e1f8c9c0588baf5e2fdcc4585510aaa3004c46c7e73029622e3f893fd181262249ca8bdcb1131acc1f0839308ee4f3ac42c55527f947de60886a123ed60361ec93c0a3ef1614c2c8c15182260345998b8525221d7c95f91f70fca304ac06c351301a2cccc42921517ee155cb748bdcb10b16142cc89ed13e21eac49092a1242a2fdc06886e12dd25f9c0c68bdd028204741ef85410e4623c4108828f274611ecc41c3a308a56036c2c8c150b0a620c60987e50a3a173c2a887ab12424734c0658839822616460a875323ee60369488b84a3ef16142cc8937126a24cc47788d90fe21eac2a897270c4618c4604849725fe2f742ab91f717ed5ffe1aa9412a8171eac2aa939d17ed248e24b851709e516662cc8c110d8a1b1c60a940b1665166636097ff16661b3460a85990fba248abffd7ff01a21b041a882b327795ffec41814128163054068859726a62f74360867513da27c4157988508fe3004bff980d051e075c19e988717ee15cc2a9853f24ea24cc4688b84b10f03442cb83eb24220ea490957ff81a2165c4f689f1044e088c2fa83a92ffd621615780d108ae34cc34c82033019620e36089ed13e248162cb80d105660d441478289031e06a411392050be962060688454b0ff51ac5be482da91e4d72009c82d1096004ac3ec3d3008a0144075921ab0f70f8423b842691db1af410f88ed01760e4c0dd8153085d5f56a20833b036e5f5449352bd88ee1b4c95e52cd844a4b32bb0c8c52ec161e6b618db127f961de07c87feb0eb0f7c47b57798d565de2bd1c5df2f4548be3d3922eaaf715ccabd45938fba164aba5c6b32e955b5e1a696d6ae8f1ad4ba357098b225c22a33c6ab28cd56ae0d395aaad37015cb4d58738b0a4afac38c0830cd1236e3559467036e236ac37c12d0ffd61b63138cacaf7f0b3cbdf9358900350bc400459386aa164c94e586b8d0e0a4ab9cc76d2e715f0615e97c0b0d31b748ea540d8b1e5032c33c3ab27b961963ee929cb0c749d496c44d5809e012c26a55518fba5542c30c6450bfd617e0689212b0bb233c2d9585b8d861ba2b5ed3fd2ace5af297ac35525e961661aa9656b0af146c38c5359859e4d62955c583255561560a88186b0a7085c18e57fb8ee25feac28cdb10f55613e1b98394b09b1d3cacd584b90425a42065c0cb01e961263698454a7cf1d3c9f3584781a2) (q (ReplayFast.packedGroup 6 0x56c1c989e90c4a0f929d4c8d713ee015c02a805108aa1174374862325fe187497989e8a73f2794038805700aa014403b89d70ab2304c22a845d091e16cc9b188cd2593556c0ad4c138d821b4c3dc8c1313ed235e369805700a20f8496443e58d4e235c3f885eb27fa0df42a88555084e0f944ef52f38c4a056a96fc6d70eda5c6221ac6d30d0a10d43885233879a0f5c2284cb7a5624a6cc2f4cb18c925c72655d3a117f215745fe4c8b991615d42bb8c769917316c2b98c5298db05842a54c4980a6015c27c4c1788ea109236fc1610dbd2f3e9d480c096eb5b9435d864729ee397a587c5a520912a4602b9678951f1a6434397c491db0f8420d837308a91526bfc8364892b0f841c397c887131d1c196415382a6322cbd7838902a616446454389871232dc24a8c6d0aea054c645859d273a31243f4939e8713054c64583890b1e054c2a48c8a8713054c0a88c8a82a712540a985730ae232dcc2c8c6c82a712542aa859d16ea2c3c0a98cb70fd20e2460b83372f7e0cf41a19774871312542aa8a91151e4bcc96f893325721fc462493fd195615b44764153892a15545e78337182e087c1a7832b251e1d140a092330a7e23144958a8f069e087c947832b021205545489595006a1d1c39984950aaa1eac9fe94010d3a32ac62495af071202ec0a9837b08560f2cb6c4bcf892a15545e787ae96eb12542aa944112424a846588b75305a32dcabd926d18da626e0a09842b05b12542aa9441179f2f3c4934cb1892a1554a20892706761abc5e78cb72f7e21649798c16979f0d542cd86831962595c6368bcf303f0b24249857eaf7f32dc96f885b0f5d5dd6a1d8b74a4670f741ef8c490dba48cab94c56d02dd4b2e1a788818b0e4b2a24ac26f092a61a465b42718d9609c224ac26f11022dd424a96e9189112561379557182e12541a08bce892b09bc90a8c8b11022dd4b948b0f2aae305c068855707be0ce41a897e71dae050481c80d709292206b948b0f0d5e555c60b83391101220e3ae8882ae53485464597290aae52a46245729aaae305ca2e8b752e430d0c8f5571384160b12aabc14f303d534e35797b0a803155c9ca537b867655e29a6c6dd08b54bce9f28b75068a2f3a96fc8d1179d4b2e3ef944ea56f0f84b90529b87960ec293cc35325e5328e2b184992819153e3d397290a9d327e3ad87c0992b1d8cbdf4c798bc21dc41d786d92ff61d24310881b2b4d30de1f680cf08b530162eb97748557175c353927926e909be155835504de4dea5b1c9210f612bf695b8320881b15440b74407881a19bc2034a6d8bc2177c33247298d5a155cb8942ab8e521abc57e86a7192a1ab461b869d2536327c6518a6d180a0aac5f580bb16c61a641a191eb0aa24b2a394ca6d180a0cdc3944bbdb1362482394cca314da301463c8ca314da30149a692df177a0b3c3af8728a69b328c9a68921239a534c3dd534d94da548c602529b99462ef43628a6d180a0d043af982d0f7549c619c940099370d04ac04c7986822ef262ec6a10f5924ee3af95568ec3155c3d946df893252ca137c33d0dba166c3ea86830fba327c19e8c9b0b3609ba138c33f26b2073c9a6827084df1b743508a6d180a2ef416787d70e6e595c62e876125360cdc4948927127609bc9708211042e085463c8b6315fa4b4436f86bb039249c464a537b94da3014c5b8afd2a824b949bd58b794da3014c5a8c9f0d425a24a2e8b62b0330b2ca31833730311b7e10d86deb16b0af43ee8368a53729b4b4a8c0494db053c1978b63177a29b464d81cf2a2a079494d920715fa0d3419d90d0b13b083c1894a6f84120702536c34d029e54541978a6f14da0cb4947873b05a61a3c115989ca7bb5454196928f0e661cec16986870d1e08acb6993dd06e600d2114c2d104520cca24ad0391e9a04b40cd8839103e043ca208495249562ce1c584bcb163065ca20529badae1cec94d9573194562b6249980f8aee1d749f9529ba5362d8c1a28bbca5370cf4112929aa5c70e2cb6946df8dbe4b8aad7c34f2b2a1aec10f87a9290109be3b7876d18ba56bc64d426b84de09aabf1c09900695016a02853ea9a71d7c5de48858e4e1c7c1a1888506454b7e39386770cd64adc18e52b5a95a5f8ca6987ac92771d842ec82cf256a12442498c7907d662b4651834125be1b24bed92e50aa224ecc078546b15b0fac2c7940d0a9e15440a098ad0f654ad61678803256962be23c95bcb15b4b6c19058ab8b5245f2c54d2db30a55cee35e973aa4af1d5c92b58a78d9e4f72ac1c6b72b05629634c8426b14744142f4908ab0af1f9cc2b58a1a78e1eb2c4fc3970c4e2172926d24d25616276c338034aefb24a449392e111b25df417793beb137473494858998aa24ff2c4bc6d308a1625612080df047947fe95091fe9c4304d40728e20b1270ea422854498fce0acca24589189f611742ea588f8b0613bac45c7532f4e523cab05887a8d6056abd9c6cd0f715d261a88364ae6f216c3df56c9842a474ab41c3392fc1578e1a187beab6f2c941a08b368e431efc3de86770e41559e14a828ea75f121c9d7553d8b12114aa9cc6c50f7d54d6312985aa98f1d7cbf0521f8fbe487aa39c7010d35512623f8718a88b4b84304540b86aa5a3a9edc715276b1a14228539b8eaa1a84314956ea62f1a84b8795670f5549262bb94c72491) (ReplayFast.packedGroup 6 0x388aa4bd4971c6156ce2ef85e32b65578671386071b4d57466b186071af5387e70f8e40aa3f1a9cb4c93fca9d717842f295989c3f36bc3038e1ea7835aa4b684e1193a62a340e789aa924b390470885e91b2d0bd66b88d7a82bf057cc7495bb0bbe178449293c129d61e4c349868104a60bd46d4d3371bf5236ebe28cac85eb01fc0dac6930e8a62f20afc92529d65c7c107959f239663a4add95e10f26177c2f093c102be0f641d988db0b3a1e5c3b985e503c20c0c349874506ba0caca8f82f51b52369c6d28d811ac63684027813501ca0cdc60781b52ac5130e19b8b8a85eb1d14349832b0bbe178402682f5178e2f345c5869f05960cdc6c48de503d2130a17ac5df0bc2574465481cd0d420bd2ae8c69f0baa1544ae881cd05e957463a28693065617840ad82c92faa0cdc5868ddd05520cfc5b942f5809a167417a8e151c2e35cc09a968c85eb073c3a2869306560bd499b82a9066e2ce217ac04d1bba0bd4261551f8bbe17846598a95195a2f441648c19066e1a9c6d08de5039a130a492d8e90f261a0449295d1261a0c44161951ea61b1a24348930c924b63a446d87930d024d7a46dc8db067a177cbdf8c97124a188c349868106ba0d2cadd8c0704a65e4457f4bf78d3e2fdc37548db8d12249434985e10bca083c0f0828b2f7e2efc2ef8c970c460c0c3a282a906562bfc164933711b557462ef85e12ba15efebdf8924aba30f64ae857bfb1d21e4c3cb85e10bca083c0f086890d26177c34083112f7e0d749c2828d1c6603b41ec951f27815efe2f085e5041e078434486930bbe0a2cc7582b330192496c7487930f2e17842f2820f03c2177cbdf83112b7663b4c7583d9278263bc49298f31c1524962ef8b6d134e24946cb58f38bbe17841ec93c10e1a1e4cc78c2631b8963be2f098e90f26179410781e11b5d63b63a285df0bc2327464b8b65177e073c6d18d81067e06dc603940715fd5efec7487930c460c0c34985df0d020d74add82532f7e63b464b8bbf15fe0b2419d88dab1db63a4add83110f261e5c2f085e5041e07842ef98ed1c6636bc6cb83d9039e4f045b689a7124963b62ef8bc731d21e4c349868106ba56ec1298d97036e2b02bdfc5df0bc232a4bdf8b0cb1d763a43c987971c6524964d581b72b0a249455658e98bc2083c2ef866501120c4ac73c5690ba9639642a8240af23519cbc89540b1c721a44ff58e1841e529ac6fc20d14d95f462ef85e52fa163766b282351ad54cde19d9336b1b3177c2f0820f31b1636e6678de1080237a2c6cc3d50cc9635e4d389ab2d5163569aa8974b1a7095c0e058a1b1421de2c68c92723e1633e0f981f71b0563362ef91f1067624846c4920f036e550460758cb9bae365416e8df6b19307dc07182a6b18f106c1ca58c58bc2178c27183b0b1871ab42ac87b0b1831d0c39784bab17f0cec9a458bdad5213da6b8cd711ac162ee2b89386b1730ec4228533bb172155499d58b998f6156461852d38bca178c96958518d8e1b0c5b94defb0a217aa5fbc8ff0fe2240444a87430e5e4ff42f5855117ed143e09a9562898737a46f7859d0baa35ac2a880e5026a1ecc2878927098615fac5bc2cb066e0b92c2ecd971b8a08dc66e571f8bbe178404280830cc532be2f08caea5a7484496956dd8bbe1784b8f4caf995e18c43128cb4995f177c2f096dd195d60b63738dc4afa308140e055f99af657e46b257c5836e2c42bdfc1b71b2d21a61658215036e4df443482e4aeeb0f4c25c56d9801a58fab3cc6272f454f463ce83db2605027e081809e8c171d5431393d10c1556be16f82e12139556e16482faa94f0f6453654a581ba4ffe0968190a5ef0f5c97b53cfa94e249a139d65304e54ea683b91b50b5247129cfd077237e16c48da5357a22642cc11b8e8ea69b16bc2d691aea593145c3cc49f98926529232ec6ad0c520fc49ca449f8cb6197404644278e561cc4624406f884e2794037805700a2127c23a8452893f109c4f2806f00ae01444eb849f13fe114c2e485c313f247142ab8c4313bd27e621389e5242a277c2bb851313b5127e96f815b093e27dc4eb842713ca01bc02b805109f6114c26e85c913be48dc2ab939b13f126be3119780893f014402b806f084e4d944f2442780de015c02a805100a613ec21389df259227fc9a6849f09f21dc43b5815b13f226bc9ce89d70ab2496c9cd833d068a27dc98e8980a69b109c4ef92c913fe1674037807300ee13ec4ed85330eba15d49ce83eb273d4b26037805700a213761f5934c884f01bc02b8051084e275c26e857313fe304e36e83e108b5137621389d70aaa01bc02b805109f6114c1f0845d08b616cc36e86d9119a4b244ff442780de015c028845300de13ec22e83e50ae215cc4ed89ff0ede125c62443e58aaa1634c2e406f89f615bc2c489e507ca277c2aa842713ae2e1403786dd182627fa037c4fb0b1227941f289df084e275c2b7805500460084037802525724e5c49092a126ae276c2ca84dd2fa227fc4f4d2d502b516363f89400884f15542b7805700a20f8446b89f70d42109c22a845d0b664ffc467442787c215542b7867f0dba1b6421f89ff02b64b5449987f127fa27a41c993ce87cb16244f2856f00e601dc27d858d07d6163c4ed853313fe1d749cf856111ae27dc35092bb0d8a24dc49988ef275219fc36c843f084e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe21a4c0e3306a0a82195c0d701c633aa182c6270c4a054a0e0c5df0bc201fc33186650fc657f20afc5df0bc2179443481c111b60714195825d10e20d24443883702be2fdc6d081e1278201f497e8c0f15a632cc18281b71b063584071819097ef0cac12e8da882bf21c419588db038221a419e815f0d121a4c3a281c905f20bbc1498cb31a5a05c4199487191b60704434815f062a4cdc43882ef1b9521c646d8315266e21a419e832b0d121a4c6d093c123b50cae2f285df11b607140e088690bc207944388d8106560cfc6a748718bca177c46d81c5038221a40af82ef1b0a353c2f08e11038221a419e86930e8a32bc0e7833315165aa2195c5e10bca079446d81c110d20cf4349874506564cdc4388da091b70704434833d02be1d142f085e5280e37fc0f288db10e236746d78da31b020b746d048db8bbe21a40e0833d0e8a501c6ff8e070bc217940f2815f067e35b446d92d3052a0af45bb930330a20f6c5fb52d390d207046ff815f067e35b42f085e503ca236cadd86930d02094a6b6cdff0bc22dcc2ef886903820cf43a294071c0e1a2434086232f22189c15e8d6c9c0f303c19f8b6c9bff21a419e8dff0d261a0415482529bff1a2434985e1244e52c41454daf90d20cf40af83649b4706c40e088690bbe1784be882bd1b460cfc0ad8c0f2c0a30626b6c7130fc62de2678c6eb24ca3172659cad30bbe303c0af85e5038a32ca46dcdd705de36b20e0c8db038233c246dccf111b62e2c6d78bd1057a2b04be883391ad936be67888db0bc22f346d78b270d96177c5e386a7052a189437588ff0fe2130c9ba4daf99e20aa41598ac12fa236bc46d84c31ad936be678815f27a258226b6c5df26922f1a678ccf10bc22f342ef8bc71b5e2f443f18bd30c4e35b46ff4daf8bc22f342ef8bc70c4a36bc6ffd6dd1b8621a419e86890d260a2c6d68263164d36be2f08d6da44e5a32678c869067a17842f28cf103ca36bc5934cf182be21a419e87370d121a4c340872f051633c43cd87132c1121a62f08869179a27444e985df178e59e4afb87e50fc62efc5e886251ada381c0d898790aa215549698bb49adb21a4b3c95f70fc61f945df89d113a61e44acf96dd06c206746ff8d6cabef177c43496790bc22f4cb6195f72dbb56ecb46c5df178e1a4c340968cad8717844348bcd0bbe2f1c31389d113a637dc0da84c2acf359e40af836cad1b094cc5f8ac0acf321a40e0c15f0e6e177c2f2872f2cf21e6c9e8820d057a0704af456799bf6582415e833b158158262f08bcd0bbe2f1cb3c8bd2a7a31cdc2ef85e10e5e4f443cd53c18bc217940ff81e0a5fb4f0402a86890d260d5c97e93c18e8a4f02afec5df0d02178403e82990cc5382e1678ddd842a5f6a6a7cb6d036e2ab2678c5e10bca080c0f0486990d2382c6788ddc9a63035caf380c299e3057c2f08cf11b42489caf44cf182be372c18282f31a6205cc0be8d4f1ad633c406b96092bcf4c7c95ec8370321382e4348da98d261a042f092bd1c160aa412992271b514bce0b184bc9c171a4c3a283371c162ce295ec6930e8a4cdc9fb8e0bb1ae13da703c15f319536a634486933005368e2ef85e1052a0aa415e8b6d16ee5e4435398512dd65b0a659c1b71b0921a62f085e504ba079443481cf02be579c6ce486990d217845468a8b036a056a46dc6930e8a0d84195486984ba177c2f088690bc217940f283371b4121a60e78ca90d4e5a220afd4eb10d20d7c6598da902be0cfc46d8da282bf057c344886906c61a4ca75835f0516177c2f0979116e62db43f1862716f136a60af874510d21a4c1af832b0bbe1784607815b0c4e189460d87e31831236e659874510d21a4c1af832b0d120d8ca75828b0bc2236c6578ddd10d20d7c2f0868906c61a4ca75828b0e8a0cac659833710e132ce0af88690bbe17845e38bcd0c4e18945e987e317a132be19f887091b7057c344886906c61a4ca75835f0516177c2f0979116e62db43f186272f8921c60ad81cf1671057e3a288690d260d7c195868906c653ac145815f1b5a37dc6e18e0704c62ce459389a7062e0be46ae95fd1a8121a60af8e4129d6057c34486930bbe1a042f08caf10d221c43898cb317a2073cae58d8104a6236a438c869195e0c0c34987450bc20a541ae832b1b5232cc5e88c190ec61b2c19f88709b53082c95e813d06261d14349835d06560a54340815f06061a242ef8711057a0b0c14c83d7097e4be44bb833b31c521a66578da90e8a1a4c1ae832b04160a5495e813d0606177c1898e0b195a2ddc60c82a9066e21a45884e0b8d024af40af86890e2225b4161829907ae26ac90e4da9995e1a040af86890d26177c2f287132d1a2ddc18797bf03863064129833711b63622657c68129d61a2434985df0bca1b8c657830f0386382cbc897bf1b520a2c129833d319a5b726d4c2a91b51382e65785e50bbe0c3c0e186930e8a1784705835d065637ec19b92f3181d382e349868104a65b74c06833b1b6d36be6d798f11c15603614d96dcaf23177c2f08b7316ee18945b652bd82be1cdc3978799257a5e42be2ccb517a6073c5bc57bf8e8a4fda95ec72f0e8612ec0af86810d121c442ef85e307a24af41ca5791ad1a3902b8fcd791a3e3364a818d3cad33578470a55d1aba235cab46ccaf0bbe17840a9986d1965525ea4b83c7078a) (ReplayFast.packedGroup 6 0x352c00a800519aa2fdcafd95b3292e11a43208bf72bf656cc7178e2301ca57d4aea9503294e34e40ba95fe802b19045fb95fb2b66001471180e51a96525c2ef85e3084257d4aea8395079211a4a5381632bfd00166a58bf72bf656cc32080051c6616c400a80e306c636ea00ac641000a16c46a58bf72bf656cca4b8d9308d204d40da803b0ff201b440f88a1117a3894a53850d2bfe1dcc00a816319a5005670a963f2a06005469b839d2a165a62287d6d9015906d6320800517ee57ecad995d4800b57ec5fb95b3292e364c00283f31416177c2f1839500ee352c32080450ad206d4b148d110a1e0cdc4f0450f88d2143a505cbf72b66190467a8a832bbd0016afd8bf72b66525c6ab8d930009251641d819b0c8111a6a758da4800b190409a8bf72b6601142ef8dd32afa389423488a9115a20849918511128a001468b803b2c5601b46a980492b82027c6794005911a58f4002839b0c4e297c2b38a0a9c4b190409a8bf72b66385402784c70996389469b81751aaa529c68c557d97ee56cc9a4c6410bbe179407280e32bbe36eca468de99a3236441718de89ba704d428488b5112e374c07280e319ea38546dd839f19d657826e9c50911764c04b068e149b2755f45fb4d578c8204d45fb95fb2b66177c2f085e31c4e576c0728d57079248341ca84c107e64c026abc641026a2fdcafd95b32bb6355c66d8e2701ca525c70e804f0072558a6abce1d009e19045fb95fb2b66389c07295db026a525c690803b1aad352e5fb95fb2b66525c32085df0bc658149a48d931a9638c47138cdb2bb603942108d21072a00ec1e48e1d009e355e30787f92bf2207c95e962b1ab9352e5fb95fb2692364c32096052b66525c2ef85e31aae374c6e88ccb1a1a16c4072842100760e541e48dcf009e183c3fc84cb103e34b4b1592bd1a95355eafd8bf72692364c39b872f0f3e1904b0295b3292e15a4b3896731c46346c66a80e502c61ffc07d8d56ace71dd413785b12baa0b7c6f4567197ee177c2f187430e5e57eca438395079256cc39b879f0c82013c70b8e150b6259c2a53c0fb0ffd4d269a481f903f607d46d994b11b094d266eb81f703e6370ca588d949b274d2432080dd17ee57ecad994971b2658a46904d9397ee57ecad98d932692190406e80392c0a525ca5396731b9d364e9a487370e5e1e7cafd8d932ce2346a6c9d3490c821cdc397879f2c0a2fdcafd95b3292e529c6c996718eea15a41374d939b26385aa53c5df0bc60f24a5353498c8258145fb95fb2b66525c2f08e2f2bb657549a48dd303f6364c70b920d09d6540c69c4d9383f6190406e80390bbe1794027963d0ff2202440f963f05c200346c9968701554d263208bf72bf656ccaed95d51c5e037401c9605292e01142d88dd103f64d24b388e15009e1fe440f86890d225a4469b8053013e1152b38c64117ee178490684eb2a0634da9a4c64117ee57ecad98e2f01ba029caff96091c2a11349a4560981f659c24a3c20f2395251602385df128e189c317894500d9251e02385df0bc229dc4a3863900d94c061e1846926021422b03c0e301ba33226d2c04f009a3692692c1351a49581609a81331ba533d60728cf4abfb060c22855f99c62581c70e557d879255f269acd41077634d2a29c2f1297d4d0607f93408c8335f4a298bf719ca1904afc879331b157e65fb945319ca34146b3864105c256ec6b046418c8235846828d7785c635aa541c09700a2178c2f28045006a1a2434887430e8a177c1ca938b0792058c228817f021919066bd8051008a1a2434885df0d0217842f285e32bfa35d41e295cb1ace07ecb048d0529624e2c01d812f1aca57e438a842d01ce03a404b803501ee59e46bb86410ee61ffc541830514f519061e98d751aca039cafc8d7b078a01142f096050a2e14b4906808d1ae607f402795d10c8159e66b38d7b0e6e1cbc27d87750f3e5812b04cd7b2b96359cafe87370e5e12bc6bb879f0eea52c4b02c6890d0257e438a8152abfb572c2ef85e52d0e359c0fd843d1ae60eec02785df0bc60f441ca83f325fa330c68294b1025e359406f8930abf71d0c39784b8abef60b4720557d8e86177c2f1872f290e0e52a29cbf70bbe178ca298d7307920e541f9957d25fa594c661557d8bbe178c1e483950bc2483405f86890d221d0c39784572b6a13ac694957d07e6330cb40880930963412acfc14b2bf5514e5fb94532b3d57260929876ab471a243488454a607177c2f09302ab3f177c2f18d7507a24bf41ca8cc307e6594a981c70d2605514e1cb80bf0d121a44a2955098bbe178c1ea94a78ada0e52a21c3390f654e2e3a185df0bc61cbcbba8394a69356cc02286890d221d0c3a285e100ae48349c5845709d6043297ec5df0bc60f44c634def8d4e37ba969d5a325a6131c2648d34a5a7385c2678d38a57b014c0818d4ea5371e4432f48058122201293ec6910d12115a68ac3cd31892fde5fb8d1495b32b5c56c4e079b5209ba6ffc0512885378609380ff2a11373641492bc9b971c3ca7742a584ce0a926d7c3d70a6536a62ef85e12b91368e0bf84f49b1b1c2432f4d6d8bc2178c94d4d4f8bca178c02097e299d707fc13f927c97ef2fdc6e682df1bc132cea5895e8995f07e4b1e4bf7ab9637841718d8c91b7083c3cb94a6910f03940c94871879e1142434c04d03de)) (q (ReplayFast.packedGroup 6 0x326405c92311c3d119e0028bf708ce1e5cc6c4467a6922fdc00283d30bbe1784233865f0cc6145c0f38209241a24c432088072c520edc4564931900e37441708d9088cf05245fb800507a61a242ef86810bc21b8c38b87910cca01d423348ad900e363c1708dce90174d24320819b900e04b40cd44678c82201c096814917ee0014257938b07e6202c41d88a908ce36ec434c0e30335202e3408bf7000a12bc9c58691085a1904403812d008a1a24410884110161152420c8210d022fdc00284af27161a442168641100e04b402286892b6a115c405c0972d0a49aa403c14917ee0014257938b07e60f4c32085df0bc2347468580e3100e4834ada98c50a2e347c68185a3024e202c32f86e308ee34640cc8d4308cd202e5fb80050bc2201c90685170a2619042578d1d2b6a347c2d1826f02924e2c34486811a425d5c6d4480797ee0014257938b07e619040a48d0b01c6345c4038d19076e34742d7880b08e222b44208194901705240028d0b0bbe178437186e71a464a6c69048078c8205245fb80051a16038c257938b07e6177c2f292fd197a202c69088db1a1a04cc403819b10724c44057822f046e29bc683480797ee001432084af25fa32f446d8d0d0266201c6708d1d0b46110468f48078c8205245fb80051a16038c257938b07e6201cb40480b97ee001497e8cbd0c8212bc0a48d0b01c64e2c1f989311a1a53ac4348d0901da202c6704931877605245fb80051a1607e497e8cbd00721904257804f01c634749c583f3026658f4ab188090b465a0468f844119c121a61dd814917ee001468581f925fa32f432084af009e038c9c583f3008a04f44348ce100a24bdc1038d07046e24c40b38127013e340a434cbf7000a0f4c09e8045246234243038cbd095e0524685938b07e61a2434985e1017e5a04132828d1012266c425808d2a26081c0cf8d0682932fdc00284af27160f4c02286910d02278421680f3260605246908a5f1a2e21a40fd81ef1a1a4dc46844a5f93c22fdc0028149197a1a04257938b0d2210b41f9843d14bd21a6320814917ee00145418d0d0266278465e80dd00720f4c34084af27161a4421693031a4221a40279828950719044f08bf7000a052465e80dd00720f4c34084af27161a4421693031a4203cc1f9804530fa486c6708053008e015cb408d031a2e202409394e082932fdc00289e10c82052406e80d7197661f4a588ccb05c233120a4ca8302921902541c8690d022fdc00284af27161a444f0842d0bc233e466a8a8319a2334e906847708ea145c7034a8399f233546698641025a2a0c5fb800507a61a04257938b0d222784216930307e6011468d9681015a023c003800d0ffe33ecb328d1100a6631493581031aa5344669a843d19c533ee0028d1119e656d467d4d11887a110470d4cf995062fdc00283d30d0212bc9c5869113c210b498183f30c82011466d8d1b2d02357467e80510882027c67ace3b2cca350266ac04f0c8204b43408bf7000a12bc9c5869113c210b407983f307a601141dd8cd32b921ffc00680ad197e52c40298cc524360b846654cd38d022fdc00284af27161a444f0842d01e60f4c02281fb03ea07bc6698ccb26e2331a669cbf7000a0f4c34084af27161a444f0842d26060fcc320968128b608bcbe8934719d6339a541cbf7000a0f4c34084af27161a444f0842d26060fcc3208d1d19ae38dc66a812d01ba386402783bb15065a04056945b19f200341178ceb0ffe5f449a34a8397ee001425789e10c82335c06e8d1d029304b40a4886993c22fdc00284af27160fcc3208a8319a6335c06e8cd51c3221a46888d5899ab2fdc00284af13c2335c340938b0d2210b41f9843d2ca633e2434c64117ee001425789e119a6335c06e83d30d024e2c348842d260638dc541812d00760fcc1dd8cd519f25a0440493112c7a21a40fd8dab29d6375266acbf7000a12bc1e9868127161a444f0842d2606334c71b8cd715061904022805119d6027c6d595a91a75334e5fb800507a61a04257938b0d22278421693030c8201142d18cd300a210f467594b1268e3354220809f1c76386c1dd971e99ab2fdc00283d30d0212bc9c5869113c210b49818cd319d652c49a3843d0c82168c541812d088238ec6ad8cd91c3603741dd960899a733546698cf49a370374688d62b28f6596267acbf7000a12bc4f0816699ab19042d18a8317ee0014257938b0d2227841f983d30d1233ec66c96811012116c41098c52d2234f2669ca8317ee00141e98681095e4e2c34889e1085a4c0c0798641008a56d40ba8cd3197633f46798ce30776540c0fd81ef19da4dc46744cd395062fdc00283d30d0212bc9c5869113c210b498183f30c82035cb2995c119b6334465f83bb2b9207bc9e08cc695071a045fb8005095e4e2c34889e1085a0fcc3208d1d197a168c68f844114bf594c6704a0b81f6582a4f0c0ef17ee4bf400283d3008a1a2434889e130fa390c90d49e18bca177ca4695e8928b0edc962450d87764b120dac81f10720652002d5fb17ee5424002406d8bbe1794aec948d268d005634985df0d021794c698d82800b00146a595cb29d64d1a002c0051b26385c00a864117ee57ecad98e2301ca38c4afa8d1b007658f44a24015800a2fdcafd95b3292e19042f08e2f002a3354036920d09d634e4a8195d480db) (q (ReplayFast.packedGroup 6 0x9de0248eab009a3e947ea8d3f1a7a0a1414181a904ee0772287c50f0dce3eaa13bcfd5009a3e942a786151fce34fc0248eab050a0ebc30b8d3d05060844227843d1fb207fc7d587150dce267c51c89cb0eca09dcbff8a9484ef012402683450d9a09dc92287c08a9f3f540268fa5050a34fc0248eab1a7a0a0c0d481e4850b0124755804d1f4a3f5469f8d3d050a0a0a287c6e3009a3e940248eab04fe07fc07582c50a1e3ed41b18fe88a1f01247558fd51a7e34f42a782830486143a2a7c24b0a1f3f1416e8f9a88cf00e402495ce88b3036cb3e427d85c23d5a0a1c6310d8a1a9c3a992bb126e59ac9518d992abd027e04f800506fa1d0c39792f3013e025c3a187450bbe179408681431a0a339406c8d65291a35dc6b04149800a0df43a1872f0979050e02085e50bc637fa04fc09f0286038404b8d748287027c06f80d5012e33946b28441087a025c2388ceb2ba235ec6b98d29000a0df439b87430bbe17846bc84f9099e3184a588d70813f330c04bc06501ba035c0a480972bbe32ec2388ceb19b6331c21e8cd10c0e027c65f8005087a33441b88441197a336426784591209027e06e80970292577c2388cdb01ae32ec6758cc7087a3344303827d00a2027c0a1427d800a177c2f0804314ea17a4662414382ca025e07285e50292177ca468de9000a035c04b814319e60dc40a4847119fa17942ef948d19ce17a4020806501a609f4029833307ae04ec046838503fe223c67488972c410cce002837d318109f606b8cf3000a05242388cfd0bd21cdc3a185df0bc21794671833300ee0f5c67b84f5099631843038ce904fa567c0c2433381ae338c0028371029211c467e85e900ca0ccc67b84cb2cdd0cce06b8ce3000a17a40a4806301a6177c2f093c119d25884303889f14ee213c90d81d519d9050e0a480d7012e1cdc3a18d6d079610e40a1833309e6170c9e9870f19fd0cce00283cb06fa1d0c39798c50975050e02b800506fa1d0c3978143318a12d20a1c1870296353a04bc0970e5e058c002837d0e8612f204bc14908e2025c69085e50bbe52346ca82e31bed025e2f281490bbe52342338441087a025c67580050e6e1a2434987450bc2351c6a28d271aa658840cf817d0c0e227c3eb83331aa2056c427815f0686544a04bc09700a20104935850f02fa050a287c7430e8a04320a1c0d10bca05242ef948d088210f43a2872f0e6e1d0c2a786890d261f5c199815f0286345c6c782e31bc9050e0288041012e49ac07b814919d617942ef948d00b2050c6848ceb0bca177ca468d8105c636820a1c00506e21784303962102b622640a18d8b06860d045904143800a00fc2ef85e1033e17a43f6814318f911c61ec930288cf025c028804124d61d0c3a2811102190caeb8b81128293038c07280d30e861d1419596071b76014404b804124d6052408884672cce36fa233c0e32c0e0cac0728dbb01a605240288041012e49ac07b846708823702233c5a3032a20dc41495c30982133c6b68db88293342c69592bd1a9205240cdc1b52c55052669584411b824af46a480510082025c9358d0b000a1a4c34085a70b4636f46df8dc507ae04ecc62841d033658ec6dc94ab1b86416c6cd962b2c422274411400597ee19040a480052c0e4bf49a440058c82201c0968005032100560f381f903ea00520cdc5df0bc2202a004c5df0bc23632002c83917ee00144038641103e58ac00484af27160fcc036969103364bf423392bd1a6e16bc69d446780122fdc00284af0c8235542d78d58833700245fb8005095e190466b8cc1197e168c0ba8cd880131904403812d007605245fb8005095e4e2c1f9800925fa581c2338471033620e441d806d199232bc668419b8c822fdc00492fd0292581c0cd447188ce00245fb8005095e4e2c2f08cd288cf19045fb800925fa0524b038807025a11c4233850f2c85202e384929a8a1f19045fb8005095e0524b03880727160fcc0368ccb05c256ec66244678c822fdc00284af00124bf40a49607100e04b49c583f308cd11c63208bf7000a12bc00492fd0292581c403812d27160fcc46d846799b6590c036d311103e143a004c14917ee0014257938b0d221a04216934908ce00242388e271b8601b40fb8dd688e300240a4880b08e207ec0fc8db290170f141dd880b1c2a20ec02b884088e34d2440396290c810026340846726922fdc00284af27161a44216893110420024036c471009e0edc0364821829217842f281e703c25762036c641100e04b4a5395c91aba4af46a04009926220841db804f000a04f4340814908ce4d245fb84af27161a442168641100e04b41f983d3008a02e4918806d294e57240048d49257a34aa410c931115a001409e86890d020524233871526922fdc257938b0d2210b43208807025a0fcc1e980450bc211c405c92311c0e575c0048513241a36e2238c80717ee001425783d30c8238dc70e95b5318a33d2004c03b078a1b9c23888a910420022498c8ad000a04f434486810292119c38a8bf7095e4e2c348842d07a601142f08dbb1c4e07e405c92311b4e013449883bb1c2a48342898e06926319045fb8005095e4d24340938b0d2210b4403812d294e57246aa92bd1a6d22b600287951c5617845fb80050a2e483434084af0f2a149c09e86890292119c38a938b0d2210b41e980452bee) (ReplayFast.packedGroup 6 0x8cc0af85730d52297c3a9982f067a08cc244814102be4ae496a8a5f270e5bbc4ec9807308226d24ecc15b2f6e2762543c5970315297e1198a0f02be1ed41378a1d0ab24ff449489211b32473452f935512e628e452a8573270e4b5451e8a8728d6188ca334a5f943a179c03c8043008a01f403f81530cd2123c3f4846125d246e2119ccb7141e057c3da80790082010c022807f14be09bc53e8a1d0e9e180c53b87e90d3a1aec0a9848f046625ca52fca0f02be01e4021804500fe297c530874f0c0629dc54186850d7629a4247855112c2510449091cd2f4e15bc9584a5f82be1d4c65b8a0f0f6a01e40208043008a01fc52f874f0c0629dc3f48a830d76123c2a88cbd12aa285ca2086c5295e249c490829511b247349ab87770b4a5e9a119c6c508c23a3c85991971c521ba41fd82332d9d32f63a98045272e249c49088d925421ddc92b84fb0976124424c8497300a289a54ac46107e1297e65b8a0f02be01f403f8a0d14be2a543329397124e236492b97b7145d297e50687b500f201f403f866914be29e265dc5732f4d32de507807b00f2010c022807d00fe188c7d48a0d14c229f454a8a79091e11844e18313060e32be8488f4305c6449254ac04500863ea453e82b302be270cc03925d13cd283e0af87b50082011450797470fd1283e0af8a0f1482188c02191f3195e29843188a9514d132be0af8561141d2a5635a896c8ac32904311804323e61ed402080452e8e158453d855513f22a545178a7928d618a453a4a958c4618c43138a3728d62a1253dca510c6229222b0c56114312906311804323e601ec020804500fe09bc53e9747060a2a1ca358a3d0a6655ec25b856114a9283e02080452e8e01f403f804323e619a403d8045141e09bc2b684b7238e14cc2aa91f914a9283e021807d00fe47cc33490bd1ef6057c3a98a0f195e29e2507c043217a3dec0af87530d420d6e17182e13141057e021807d00fe0d6c5078a9902be2a4c54a8a41144247cc53f866914f631f43f48f7b217a32be17182e1279e4dd263ec041008a31862b38c16950701ec022807f15052fde7a482e3225929ee1ad8a0f15321d644e84a4186b6057c5498a0f15322a545208a592802249c46c8a7a952b01ec03c8043008a01f403f86230c623ea497c4a7b86b6283c54a8a9894830d6c0af8a93141e2a64021804514825f3c49388d914f63ea43118a95acda274253dca9915260fcc03c807d00fe29fc3348631242a29c452fc48f0fd211848dc4a418ab24854538415f86b61b5453d815f144229042ab8a5882bf15440af8a5f26ce29642aa8a70950712dca9784bc94f70d6c5078a9914ee29fcc6a89d105920c1cbea4a77808601143a786b30c05297e2b08a8f245d290690a8a0f1473158c50cc07b008a01fcc1c84b6941f01143a68cdf06b629644e88a0f14420d6c4038a710aaa0114b078a410eca15c4249942912ea0b24c584a0f86b629644038a71008a583c5208553274223144958419288225d22dcc5d726490d6e91085b906b6266e03d804500fe1cac4cd49f589fe1d5c3bd49e1a6aa29e24e5c69d0d4e1a84b998a78933f1a843d845b9808a1f7c90f93990e561ce449885b90975266e39c876f0a6612ea4b8c46107c9259e35693b692af400c171902a9263011446dc72b0e7212f2456c747097514fe0fa83c12a0514f629e853f09260f7c50042318d5e0f7cb8a82312d41227e82c9074911f03442fa94fc908326e41838a5490431abc6ee480b8fca173a403c56927051c06517857714911bfe50085771405153e2a7895a8c83281c2b98a028a9f25d42ba89608a1f034400f8043008a0ec465b93650d0a5ccc2ff874b0ccd106615496fa882b15a4142c0450a2612da13bc05500a21a64346829280bf01340248fd51f4a3aac13b828500be398c320854f0d6a1ae482e84151f363f9c30b8fab046e25c44b3850f0bd23f6420c8fd28c2f03acbb9454f84ee3f542a786b30c2e1bfc7ec804d1f4a190413b854f0d6641747cd805f1cc610044ab8a0f046e17a47d587011fcd1bfe0268fa50c8209dc2a786b320ba3e6c02f8e631faa0f2c38386ff309e3eac7f38fd3046e17a44b3454f80923aac7ea854f100e3f9c287880a900f201c320805f1cc60a1413b80491d5601347d282030be217cc7e98f9b0802255c11b8fab01d60b12405c8070c82017c731827712e228642008fd30bf23e6c11d8fc4900f190402f8e63009a3e947ea905d082a3e6c7f3850f14f628642f48807309e3f4a320c05f1cc609dc0268fa51faa1af435b86bb082a3f9c32083cb100e3f642878a188c8309dc35d86bd00923aac7ea984f1fa6153c7ea804d1f4a09dc35b86bb082a3f9c35e805f1cc6143c2008a1880bf09dc0248eab009a3e947ea843d1fb2017c35e824f0d6e1aec7cd84151fce143c3208a7a882b080c1e786150cc5017e7ea80491d5610f47ec82770d0e19fc69f8d3d29560fcc20a8fe31f1a016c02f967a900f0f2c1e48fd908023f4a142c04d1f4a0a149138f9b1f8a0b8c78447ed8b5e582a142c04d1f4a0124755827f1f5609dc3428fd51a7e34f430a8fe7050a5ae435a86b320ba52ac7cd8e63046e259c320c5e90c2f3f4c143c3c9309d0a167ea804d1f4a18547f380491d560a1c3418fcf04fe3eac14286e70a9f10f47ec428593962a541a0925d13e9)))) (q (q (ReplayFast.packedGroup 6 0x10660af875f008a02a4b0787b90f760d0420c815f0ebe1ee42b780450152583c021807d00fe3ea4323850f003d23463f891f0838305840e047b7876a160602595c88383057c36286af045e1d7c02280a92c1e010c8f8833b125255e4bf094dd11de0cf411281c11f52106638086df13cd07060af86c500fa188c0e086e90dd6117414a8418844b02a400e80450d0e0894b9289e6883302a40af801d008a1064b9292d10e0110662b7801d0cfe1a14145953b08a105860b08419015262649c1441982c202a40af80452c1e1d3420c89b5137a1d742ba9899097a124424c871b137110660af875f01521d3420c89330bae01149fe8551097a124416489088833057c02280a92c1e106429e8499313254b220cc15f0ebe4bac95d91f128ba254c2c0896e82c305843db830312424734054815f00f2011403f960f0e9a297c00f876911a21e6c32484190ade14f49ce848f2e1110660af875f008a02a4b078921239a1ee4362841891a302a449091cd008a583c52f815f0ebe23442b787b90d8a1f8c20c48d1815224848e680452c1e297c00f807b00360484468815f008a02a4b07890c91a3057c3af80450152583c49091cd008623443dc82f10d8a10647e98f9b0c9217a47f3490d988614f23dbc80701510586054880702be297c3af80a90e9a0114b078921239a007c0b084190d8a1ee466f853c8833057c49091cd146e29a42ba92eb27ca27ca00fc15f00f601e400f807d00fe48941d884190ade247429ec7b7145615cc513441982be1d7c97587bd25aa0cf44f6822529f9058652f841900f6006c02280a92c1e04843a687690c92058427d87e30f310586020804501525d1c3b485e102be1d7c49091cd0a7a05843dd87b9068215d43db86df13c514f6054874d008a583c515853d144e126448684bd058e1544bea453d9402057c3af8921239a4a842b985530f7a14f419e8141308d058605486d519620e5c9b181c90ed217840af875f1242473449388b102c21edc97584d1092616044ee47b78aea15dc522416182be1d7c054874d12561fcc493886f0932243416382fb06821edca59970902c2117470989e294bf02a43a680452c1e24848e692a102be01044da89d913925d1c4d889e10d9227143b4864914be26f49d08cdf1371297e3a685270fc21e624f0c75d0f724d742ba89b9242a26f220cc0a90e9a0114b078921239a057c20c894f136a4d544e489d98d8a15749ae89bd197a26e24b5c96f26c625aa20cc15f0ebe02a43a680452c1e24ac3f989270bae1ed420c895b05924c9424884930f4612f425d895f12c2153c2a884fb0b661174b8448418d8a1a84abc46a993c225922c0c2b324b902a605485690b02057c4ec91f1124e23643a980a9008a12dc14284fb0d521dec90a88408d53297c0af89d90d5250044948d990aae27e43a78581015228bc660946694bf331c054858113b21aa452f91f1198e02a465e815f13b21d4c49388d910821de252fc15f0ea60114a00892711b2297c3bb4cc78152318465e86a913b2010c02286231f523304a248a7a9983188c0af855713f228bc3189449146d318602284970a2612ea2c0c0a918c24d542c0815f13b231849aa82b301521f9c53b86a900fa01fc2ab89f908fe256c38c98010cc9318635480a902be010c022807d00fe31847d4874f0c06199c35d896f0d8a32f44af89073002256a65ec0450932156c25e4c618152318420c8581a42a257a2a3c4990ab616042a34c61997a318465fc41912c932f6a2e896e98c302a4022815f0d5227642c68a5f89f615a425b458d8ea655842c68914941f15dca1a49d9815215a435480a9050a28f40af921523ee2952483c3df0aae4f5a354c0a9008201143548c6114391aa6054815f0086011403e807f0d5231f45068fa90e9e29dc3118667142e1b1441685510ab6280c4fc9801140120b63a98045096e0a1425e84fb140212643bb882d14051aa60548041008a31842eb815f0ea608cc27d85130d52244c4909561142e4d548f889548d5328040af91cd115e485450186ff09264b043de880305ee26c2119c045096e15442ad8a0313f21a9c3d58a011252125c97084bb3002160c3958a13313e13ba054ca0f0152281c52f823302be26c4c0389d50d52155496b8a028d531a9c16483072faa1eac4aa892726aa2364b5b8a168c73601c0ad40a98d522764311823314be189c31c8a0f120e4d5405449078bce01e403f848f2e1229ea31cc07b008a01fc25b8a190a6651ac52640a994be241c11989d90d52057c3a99397124e219c3138623015251ac4b589c5036e0cec31bc30705920b92054c07d00f60c4c9cb892711b218e431b801b024232f40548563108132f64a791dd12b502a60db9397124e23642ac8041006e010cbea8e731e4a1dec7c982c9059a02a409284ff196f012c9d349d98466179c50789d902be1ed403c807d00fe4d54334848f0fd228e602080451d26467c20091b893b31aa452f82331472257c4dc94672a5659b2483c6a914722912354c07b00fe08cc52f89d9196e14cc27d86a902be1d4c2f3807d197a1ddc48d89131b324b848e685ed120e2994a35866926aa06dc4b0490782be4b54943885d120e15bc19e888f872e07244474cbd8c46189ca358a64996f057c02284b70aa24e544fc89211456473424b830b14ca4a1cbbe89bc93b3) (q (ReplayFast.packedGroup 6 0x38a436282850d42007c47788f70dd21bb431185e91f5229f44cb82612b390a7e1198157050a157400f80452c1e0b92142c9330fe24e5a119c037003e264c054855102ae5f3c49091cd252226f2054c03702ae1b8c3da807b00f201f403f80a907e6123c11987e915061d3c3348a39053e0a14137429f8ab211848da42338152011425b84fb006e055c3a6960f097a126429e8233061228ac4b88a26846724e495c87f327b22912054c037008a02a450382330e9a583c25e8a01093255ec5014233806e02a40ab8a83143a1d3c506814314321902054c03702ae1b1437187b500f601e40208043008a01f403f91f3084a1174054856f273a14f4b0787e90cd208cc5208561050b18c498242338d42010c3748f7b217a23fc17187f118b902a603f81570dc600dc0228041084a010c8f984b709f61ed403d807d01521d343f485330cd2130411991c9233e10e4b0c91a68467010c8f9803702ae01ec03c807d00fe29042b0988b260902a60228041084a117402191f3006e055c3508a83097a583c24c80a9307a188c11940a982ae1b8c47f88fd0fe2473418480a9145662145134233808a12f424c80371506583c0ab8041084a0f8421786bd0cfe010c8f98931096e08cc1428625053e186421c843d1cee42dc85594b91d7d0a1603c86e3003e01f4162804314c229244cb89650aaa0a6c843423380f2055c371801f00fa0b140208233050a2984524899712ca155414d8e7c850b055c02080450c4a17a414f8e8b08721862119c157008a08cc31285e9053e186421c82851ecd0a7e5328a332af62932142c045233a1e5417091368467055c3628a61145e29244b2875d04764a5a01bc041008a15a460b80450ad212dc27d8037046632f463082ab2706055c3628043143a20b4c4586231f522832119c0370e9a1d3c1428567096228741198a0c850b48543a7874d006e055c0208043008a12dc14284fb053e0aac1fc8a1d151e47c4ac8897287f31d3cc458c7d14190aae0208045182e1bfa14fc157124e248446c91cd053e1d4cab087012f4d0a7e0ab86c5147a4d7452a4037806e0a760ab8041081a5f3a01bc59d100e0fe43a78403242a249c46c892911de055c35086c50dc6007c01b898f14aa250c1558a7b0ea6130437586e90eee1de414e829f08be04dc3074403900e0fe43a7856902ae1b144838045096e0a1427d8a3d0b1a28ba1fcc921239a055c362801f18c232f4155890705cb262494889b4855724848e681570d8a007c4c78a27252227820abc15705ca0aac5349397124247341fc43fd8eba24721fcc01f133a4a444e442ab82ae0aac20a8a368557007c0ab899d0d9a0b94483921514a105b619d86ad0bae06dc0b691cf055651044948853125e23da155c3f90806639433e416d86761ab446a88dd112a23c442a892704820ff4a20415794ee2434172801f008a21dc155894b132e0cec8f889291b32519c3118157131e283c4c4960f28d6268cbbc899882af01042b1815702d90aae48682e5055624f449987f128024e5c4af855f12c124f6948894e85570aac8f88921239a4a444e142ab8676084c36682e526ea0aac4948d99127a0fec8e7493da6ea24a442982e504261ab40db824090ef0b94356887712b6254c49e89e692b70cdc42c493d8bae1b34356821323e224a46cc885311ee0cec0db91cf125f0fec120487785ca1ab400f8037127a252c4cb897f125e0cec8f881b7042a05841658929124e3664429886711b2473ca33823d312a62dc175837f03f604bc5ee887692ab1d4c3bd492f803e01143a9875d1346583c4c4490d8082010c48148fb8eba15d4abc42e5803e010402182e5121a5d344c18955125e0d0c47d492f94ee2834353801f13060104021968911f723ec4ea46cf8d9e32c2486c2e50086285c4b791f30d7a29e4353890d003e26741a289c8921b007c4ce968913e6087caf74547867224ba172c6af003e151c3af82e5133a0d1436697b085cb01f400f801d03ba010c02282e526c617ec3f182990d6a260c5068a1306764dda172c01f0086011448691f105920c1c19d89271242219c46c91cd05ca59b494881b70c463ea44cb490d80820114ba38a1c8a8f24344e4833b0d5e007c53b89b912b628744c18a0d04661b3410985132cd60aac37f83dd0a8d26e619d86af003e5d3450e89830d9a2144b3589d50dbe19024adc56726cd243648689c8923b15d43dc490d8fc60a6435a89b08f471acc3d1485b8686518a2afc0410abe05ba3d1c043008a6182354c0450bf64d8c53a454f859216e2287d2bb0833216cbe742258e9618020e0cf1f1ede16c47ba41618ebe5a0a0afc3410672382a054ca79061228ba00fc161003e02a43a680452c1e057c02189c3136a3ea48f985fb0c4626c44e489cb0d8a27644838937137223bc65e86e908c226f200fc0a90e9a05840e08225197e057c36280a90e9a0114b0787b500863ea48f986030c8e1aec4ad8955120e257c24c8cbd003e153c4b0893908c21fcc70942258152010c02286a90bf6180c35d896e838302a43a680452c1e05840af86af03822344499822524e20ce497592e5125a1ec42a89383097a126429e422582be10643608673045e1d7c02280a92c1e010c8f882c9044a249c99284910f46007c28786471f51143e05489e714f20d2c3f182b319621924147843d0e31) (ReplayFast.packedGroup 6 0x286633a86732f2d0cae2b98a190f7a1efc46291fc80271aec72f400f83d6004c40a80c3001a003c195411581fe132408a4a21868651fa50ec75f0ed6145c9b684970a7a0c0c31182fd02224c6a50cc939125615cc2aa9470942f1b2464f4a1387be50042ab924a941b120cade4a07813602f2501c2210162053499e4a0187b2123a309c613244d27ee906845493e70a6cb7349ed81765bfc9fa49eb85e63782210c039007a00fc01d8f2d1c9e108479449e78d424a042ae49e381de0b12449c74b0fca14743b587990f3a195c32c831111264f0c4b948938a3a224cb1b82848ad715ac2e849e18f2e0db24eec03d00760cdcbd0401b8036567a4ecc01b25ed275600d93dc893f006c24f49d180362a424e7c01b30ad121600d84849397006c93b49c9803651324e2c01b264d270e00d973c8a37006c28d43ef80360fba1d6c01b075926f600d96e09373006c90d49b580365a6a198c01b066126c600d9210833b006c0ce49a7803656124d1c01b27f5267600d95289337006ca404999803652424cbc01b2721264e00d93a2931f006c9c442bb80360aea297c01b0a5d12fe00d84be9313006c83e498380364a2a1f1c01b07c525fe00d929492f3006c93544a5803612924bac01b246125ce00d922a806b006c01a408d803602324a2c6cd128925c6adb834506862e224b7d66d2a96244a4b5c6a727fa5df494447418f4a5db21acc01b0e820b4c168821f28990ad60a7835925250abe369847f0b0a19f495880d10d320a3c1499365055e0ad41d1922512cb04740c649618522586a4afd73718b9254e00d83d725cd253e094811292970f0c7104855809e2152036c0dd00d9057e357815e806f0b2c01b49458eba49224a1c573166519f62cb867c927b1ea4966445980921162498c6af288522163668884925f0f84c57491d867e3252486c3352b8923761da966080ff0f3403f461784fe185a250c4a12f911256250849489bb163c26e405f8096017a43dc7532d7d045e095811690ef4bf4a7d48098e62552238dc5730e350116b3185a92e19002e200800b101202b400380110089215607289448ce3049407c84cf0e02574a18ec7f110fa0b2ca918671063920c65de9394905b0aa4ba440b580360e4c24e929507c602d421748178ee25c62403c05700a61dac28b849709e91fde33f868508a91f562d590648fa31e243bf881a8f47006c90e4767803627aa380c817113a030400883988dff0dc41da8384868f044c41883468d53125c3b593128d3b0214041866686af03443708357279519f600d86e10ee20ebc310985f186e076c945938f023e13e2320c7530eb6321a2ffc74d097116361eb8dca8ac30ef41e291928abf099c13290da8a973b3c76282631dc114f63b5874d2591117e3528213053608f2175c335042a0b2c0db86ab1252249c4908d9910a6219c90791cf047a6254c5b82eb06420f040fb812f294d1056164830728b10fde00d873b0e8e3124be4803487eb04ac08a437784a2095c0d281c28557006c046921b041a1e6a14ec3772cbd0a1600d8053268502a606d80c480ff138cad28031076101f6776826d21c901ee10a87f726b101e600d96e106d1011601f8401077a4f52021d081063901068c8826d21d500de19b97de803f1a64215401b803600dc1558a93015227ecb4a80370556006c549801f134e01044ba829b015227ec10b83370d8e24a442988ef26fa0a1453f404180820a54b7d4041806e007c15589a7015227ec10b83370596006c54986a10d8e01ec03c807d00fe1054538829d144201044948921241e0c840a080430d764be460283df0a962962021c6a1066e010c020c041081a1eca021c037082a29c414e8a21003e269c10b892911de00dc350801f134e1b1c03d80790082010c022807d00fe1bb437586230bfe4be4602863107ee0fd454c87e51d190a76020804508ea0a7220ac0370d42007c4d386c700820114a91892911de1bb422e846114420a761f0829c88071cecb6b43f98d420b9619f968885570d5436e82ab0b0e1f7c3ea42abae7e1d9c4cd42998ece1f4213ec4930a8100769e3966c8037006c3f182990cfe01040218903003a00dc19b833b12a655d44ba401d8fc60a6435a80450bf601040218903003e007403e81dd26c609f44bc894f138626c44e282130d9605b213ec2c900fa007c00e81dd26c61f8c14c867f008a17ec020804312061b8c01b827d12ea252c4b589652aea073c43d907b0bd2434a13ec07d003e00740ee87e3053219fc02285fb006e01ec03c8041008601fc13e92f90d52265caba81cf13ce39e483d823704e109f6021827c803701040218903006e007c03d801b003a01f41558a9912e61f7419d81dd0626273c53b8a7d036e4dac485812085570aac172899b28150b9615586d123a90aae0208043120600dc4ba80370676007c4d3807b00f20074021807d00fe07744e88313060e423486581b7039e4be43d18a8a84e3085c138415782ae2fda14fd08b1e7a0b8c87e429d8d7a10aa142c74f00860114b9986010d3a5b1a13ec7e326c1098616f8f328467425c1718f4a82af0b7413e40a98082053c0b24037803e00dc14e8921239a02a44c19291136102a62b680a8806f08cc01b8929272d00de03c807f006e055c37183f3091e010411984610f6a0a7c3f48e8f008a465c1fd80432166))) (q (ReplayFast.packedGroup 6 0x2c1c3068af70f9e156c5818aef0d8a211c56d890715ce4db429e98011359211e3068af707de172e293856708ea16242e5460d908e15542ac860d15dd211e42386df15dd211e1f786ef160e2ae43af885b02820b24c568ae70a7a211c195982f126a24444378649143a2c02423c6ef160e0d14423485b8dde2c1c2b9875f28650fbe582885b15ee0fbc57781c995721bbc58385550ae61d7c38d91e524da05043778b07300e2b2c1978aa703924a421f7cb0515721bbc5839807159625a41f7485b95721bbc5838b05300e2b2c42d8aef0ab725a42ad833090b72c1455c86ef160e601c5658969055e2b6c1b483670416159cb6b97eb062614a44c442af95721bbc58389690d5a155ca0089f91062249c5738aa730022c0494497bb055e2c0a423c32f154d1f3e4b4852731ce123424587a30f421c341b541b9833e07a40dc88472d211bbe37787cf0fbe2bda3e7c35510b61bbc3ee87db160a1f3cbb8892711b222c458184ff24ae4e6c3118b012e721db41cb94a12ece2bba3e7c5510aaa1f3ca068aee90b7595c57346ef8b361bba3e7c55509322bba377cab90dde48dc58246ef8f9e2c044d1958715961bbc42d49a3a7322a9c3e78b01160622be31497ad25c2246cb36485b99462bba3e9c6e123b51bbe37787df0fb61f7457b8b051606155448887550d8618a4be795711252249c57392e111b21dbc24b956a8ddf4e6455383550c0a4a743e98ab91606197c582833f0c5246420e4c49315ce1c9c49987f1126a236443787530dde15542b99771286605041978ab9154e0c1cb3683450c460bec0e481cf2dee2c02377c49315ce24cc3f8940115b615b457b866d8a264aaa1f7c59107dd18362538ada8bf70b4c0ac832c8aff1b2c30644fd9eaa0b8484f44d3860e1d643bd44d18d46118437744ad8a9202f216bc08928210b363fb87168203134416b82cd020212442b685690ac615442568c3918f62efc60386ad07be0b3c19b82db286a19b43d98b650ade0cf449080d125425c440c544ad89a20b5c1668101092215b42b18551095a30c45cd8be30ae20b3c19b81970f5d12b626882d70202158c25698bb17f912b62b1810105ae1ab416684ad0e721244398855105960cdc33687b3067a24a44938921125623bc43385b90afe4c9495087f313ba19cc9d08a5b14ba2ed46418c8905b62d6c2698c8d08c21bb498c86e903f225fc27e856f2fdd13f62d985b701c6140427e92c689af1a8c230985a89ab1ab49d893a089a31d1cb6b42d78202125c5d485630202125c62b856d184e15a416684a9095a154416b4347877e0e1216bc3df0d5a125c5218c5f0e72124439882c905ae31aca1788c3124e15043d98141066e268c5f842d785921b6416b8c71272e5f2c4938c6511b259b431192011f52186c35d959685af5f2c63286472dca1e7c9008fa904023be2166c101092e15b42b48563059a309c62b8c5f170a0b3424b810109221d1c2b68c270ac6315c1ef86ad0aa215bc16b8b4f01a24fdc5f883370f66248495091d10a810b5e166849702021d1c2b68c2717521ab42a882d705b70cfc01b42d7adae2fc2166c765020215a45df81010ada158c3b28bb50eca15c45c28b9a820313540808563092e1d1c248856d0aa20b344d788af18aa30bc2ba86ad272e512c4938921067a47343dc86730d9a4c945ac82cb275a2fea166c4d50ac612b424b8747092215b416682d70ebe1d745ce8573170a2e3216bc5510e360b5c2ba82d905b64e5c4938921239a1ee4339932505922ec42fd8bac85b730ac2fd8c2c85b310642ae42d78e36307462893970bf6248462992a1239a497c16c834105ad0b3626a84970e8e12442b1855127fa24848e682cd0aba0b6c38d97cb05960b6216dc4d50aa24ff449091cd059a15749508497092215b42b1875f05af2e74c028b8c859b154426a93fd12424a842b184a9092e1ce43a384910e6215b4166875f0eb61d7416d82d70c922e8a16dcc53300a308a16bc7990fc62e92166c55127fa24848e6892711621a9c38d97cb05920b2c16682d705b215d4a2592d50f721b043668baf0c320e5c26b84d102560d1a16cd6d717c90b5e2a897cb27fa24a46cc89270d4e188cc3c82d905b60b5c7ac87931e7d13562b184970e8e12442b6856909a90b6616c85b889ab154442d980f185213545a88a3d27ee2fca51ec337298e2eaa42dcc1f189e1ab41ef87ab142624840a092a1241e14ec2b796d717ce216c5a38351240526be3ae8c55115f15cc9f9957b170a3092401d7191511134e322978085ef049c0c841018ac6125c3a38a3d148212a4256874709221cc42b685690ac615442698101185213545a893f705ed13564188baa82031d4c08044d3926a24cc46c87f127fa4e54be78c29185630b44d7925685ef1d4c25484ad0922154417b81018aea04043dc892128dd0bde2b4856317e6044ec038baa820322bc3a984ff0aea135426993f109a21ee43de85b50b6619ac3398127076e03943d58803124e0bdc08088d9297e044c92b877b1eca20bc0fd8e0094835b5c5f29807173928f62a8856913f2125c3a984910e36500c3a396d7173e601ca8c4a398a2e144c1374a378d921b14a1e4a33843a5a72378d4c91f061bc43104a2f8416081c1284a2b8d4623bcb7c88f6944f1d4c2b987b889ef13dca8a874505a6272218ec3370639) (q (ReplayFast.packedGroup 6 0x2a4a6d4cf1920760b8c8054da78492091412685fd2c661b7434d4da183f207c40fb8cb12129366e91e93212ca13656b2d8033034653426c9c1291e21363e6588d8e9b2317943a44cb183ce56846584d8f83e607ec844453f9f623d0c8a09135212214fc7404d8b8266362a6c6c1f305c23c1453b8f631e6e012c1e094951e01362e7cb8f2b1cea42a4858804b01f203741e081fb0ffd360682b85811f0d35de3d2874925661a6c0d682d49ae7013c0268f9e99d301340248ea280c30184619cd71206a07d4801406188ba415c66c8061186635ca66cc45d20ae336469f812f19d216046bb4d79a12607d48a64d7780163e126b9ce69201203840054c3381c211942318e6f1cd617a46194d7183e607ec8084d5da9620814bb7965a922324448034d5b80aa07fc0464d539aa63e4c1718fae92af255c16f82e1200935666ac8f4903ea3c926acc1f303f63cc26abc1571e6135567898f1105ba3c3a6a9c2df05c23e526a8c4c91a9f132c88f844d2211352e1aa8364948b16a42d89116935b26b45224c5598aa13d26a4d6570a65351e07080e51ce13246648826e9a8b09dc4314d358122598a651c0e51a6904be097812d024a3e0264fcca3193d0ef61de83848c7b43f487782df1e7918d631e86350c5a329a53cc05114f1006600c80bc9a8701540464d419a6e394472a8e4b1cb207ec01f83c12c6934fe78c90571e223bf47268f211e2e04a40fd800a9a7b260c9094d3b9a7634f407080db1c8934f673680d51d6134ee06e80e501ae391a69cd1110a1a441a69bc133024e3bfa69ac0d71ddd34aea2b8eaf1d9532463148c909a4f349cba091149a4f16c42d6910c9a3f49a4b564d1d87b614ca050d2df0dae028401a4cf18d4233c21bac37508a9028604d80a102cd2a865508a13154533b60968cec9a371184b564d178dba281a688c0d91d61342602b83c901191df672b8f051ec600e402581270ef929f62d88a7c99ff33fc2d785b1237933fe8d985ad235933f609c8ce299f704e40904cf980923a9a51ec237147933debaa883699eb0eec2c04cf38b2a14ca676c131024a3e22060d5e7018133ae09381351e0d1436027850c99d3397473583c10b01339e0768c0499c7040c0904007a622001c0554cdf81e2123a66dd3d32b5a0f5c25d4cd99e4216047c74cd78d6a61ea66ac6bb0e9648024b6c96d0566234a669c53309825302668c3cd09c6332e09d8532998f0d041a18b1a88571a04348842a8dcf1b9c1534cc18fde32fe98f9650997b0924b7a4cb1996232f40fc81eb219d32f665890bf03de43b2658c1ed03f607dc8634ca383de07ec8094c9fa03607b481a4c958346490263ec2df05c6423a635d4e50dfd31860fd972298ab05d4277427f84fe31460ff81dc989f50ac01a4c318ee213d2513c57328a2289a4b4c307039e25a24eac32d251e275439d868f2e31275619791e913a930be2ec862912dd003e132800e985704bc3ff4c17877a002a300c38b0c0130161e8848e97ef035c76c4bdd8a3a4d2a5dec21b1667177c35d869a8a8f08542a3493ba41e4734167834112750bae4948d9905d6519a583c2150672482a582d26f25212c0e23083df0dda23fc93a984511e5276602889d896030f44a774af7834a06fa577c3c326812b9e0fd803b025e58f256dc5f72d5e554a566c04b29da030400087ee959704d49984ab98bee56ac24b874887c703b4028813d0ecd0a060d1828100aa0f542fb905d2fee0f8cb194aa7810e5f32530c6e131011bbe3708a608ab7156c377485b835607821bcc37910b60ec254fceb1202e09948104a999ff23c341708fee94a31ed45478a50952706ac3104a5194a22bb2548cb470aee2d42547ca8f0ae615d45714a8f95ea15c45754a8bad4a12ea544c75f0eb61d745d14a6585962992541c33f06862e6a377c6ef15a529fe5f8857117f929f61e1851094f716c47b94a7981d6023253bca771cae03947264a7781c2037478c4a7586fa551c002935a94e30f8436c845494d306b4116802905a9224e2c1889294cb0b245c04a6181a24ef252fd1fb2a71296e0d381c494b308549284a558ed60ebc1d193c494a315dc5724a4d82ee0da2524c6850cfe014402b845a948b53d48db4a41847628f62f481c8943b31041a08b9293bb021404582c492471dac49149af81a2234a4d6c5a90b4e46ba4d1c46118311bbe54f8345155d156e2ad86ee931326246038bbf067e2d924c4c989165e0d145c0498986860d0458e42ad953a0cd458a428bab2e071c156828a92d31d7c17d4911a0a217a4822485b806200cc16a484785922dfa3e7c2c917151bbe560833f1559156e1a1834115390fbe249890883930fbc565834d03910fbe3778b0703922ae41a88aa7067a5a4c0a081690aa2156a157d09922460b847a641c98392310c57741c9855e0fbc3778b0715721d7c0e485550ae62c143f18b03257624cc3f89770855f0fbc3778b0715721d7c4b48af70fca15a43f38b051606601c565833115de0abc56d884715ce15dc2498309126a24cc46c946524ea0c1c3bd86790a8613ec3e7484787de2bdc3f28b0512d215a455c86ef160e601c565833115de0abc3368ada8f9f0504196928f045626221f7cab90dde2c1c1f78acb0c1b0cdca63455b8ab615b456d455b8ad22bdc3778b070ab6158c577455b8ae62b321f7c3ef0dde) (ReplayFast.packedGroup 6 0x32a213dc74f316600d2127c74f2a19091e4c18454834f093c12341a5851e1a6422a40a1866e2b42005c7df01421e54005813b0626022cc2c853282af04b496340e1806a25fc1bd40a18b360d5400580a10fb61f7cb2b813b1a3a14cc04583d31efa5974b2d40a186aa02843ed86e30d06038432f874f0eda180c2b4867f11b61f5a070c7db0dc603842b4856d199203842b487db0142002c66886832826114c285817101ee028c7d48569064e055c0728c912c16355a0abc4650b522a640ab8f551e5e0b747a34157a7fe042691f962a8147028c6578f4f05c2426a070c0a10dad02be170913c81430d54b2b80a0814732bc16f82dd1e55028600587db07a604ec2f8406382ae428202fc12d294d0176099887480171f6c005805d027a345a02ec6e30f4a1f6c050800b00ba1f343e284591a9212c4254816506ca52c41028d5d0e92042ca6683db0be6199c0d393eb25be090c4cd405d8fbe0d543418467001602843ed87a50a7e595c0b7836509621b8c2df869d036213ec14a94b1040a596c0e3816f034a08bc154824b0aa215b425486a1014612f40c687510506017407084f900be018c31a819110724c4405782ef19d102be08485a908c202bc748410984de042436386eb120223643bb4109b0f22d7202fc4f90212136c963805f14ee037417794bf1cc1038664f80e1205a40ec16f8f1881c3336423280e1192239ba02fc56100be09ea29fc6e30fb6119c00583550d0616fc97f853e8b7f0f6c961453f8dc61a0c3a792010cfe1a143eb876f014648cc29980872cb600ccc5c44db807600fc01c8e54897b596ca668d9088cf028422cc4af02dd028e2e4896080c30f5c679400b8fb612f42df8ca7097a02843ed86e300165ca4599405d8c5615848d083b52329002e25e87c90f8a1f342df80a10fb61b8c0b784b1095e0d9400583db24a6028ca0486030d0e017426d86152e021d0202ec16f095e12c4301868528121b8c310861708a9002e0b2816f0ada12c425783651a5601846a58fa90a7e113402e84f910aa35040c88459107a1df41e2800b08ce3a5a42ad647096514feb9c81791a9614fc02ec05d00d6215229fc4f91a96064422c88391076207cb1e853f0966012c78140618dc629a426d8d11089a018405196112812180cc35874080c33ea40308d3f205a35c46c04a698dc629a41ed925301461884a0486030c2e1fda534cfa900c25ce469f8a691b0134ae0bc8d3a99f3013c67c4b338b7e16544b0412f825e364c77e40a387b619a405180871a2112f63ed84bd1a561f7c5994b0b8c622c2a695c35f097b1f7c25e4c179b42363a29fc6350c561ff225ec4bd01421f6c37183550d06197c6a4856d095e0d942c68d5509f234ac29f80e5032220e440f84b31ab23da460b8e588a7f14fc7b882e12161116627c8d3b032220e441e881f096635647b884591ed134ae27c83651a961b8c341865f192218d43158d2b045e0aa4911805f0a7e36346c5405f81ca16a402f92c69a570d943718d2b031935560309049205a3e1ca298f189a9700ec01e80391c9d3526050816e9a6f18943188bca9a57616406887409993595c4b047c3800a09446648db71b8629046c144bd8fbe1b8c3ed83550eda12bc25e476d8d061d3c7d4860329e619fca0744bd8dc61f6c1aa86830e9e1db43e18fa9097a125ca7947c38dc61a0c8f9874f0bbe1e94a6c96570f86258490694f3276a17f23b6c6830e9e1cecb2b876d29e617f268bc207062534461e6936e99d33f6ca5f8f70994f165431dc13d0a6618ce04583128ac30edc2b0462b8c6618ec3158ca6985f35e40f981fb2171215627c92c70322356442a883897ef124c61742ef85de44c47e582f321b10bbe5fb8fb105de3e825fbc2f105f243323e5c2f105f2404a050c59b01421f2c0b188db2ffd1f2e3ef87db0f960d7c599c13d0626022c6a44a938d0e6292534c6e30cbe35c431a90348f971f2c6a54957812a030242ac81f0965043608689788f970d840c447c781ca035c1928ebb05c63a623a0c9dd154e14ca36bc8db28251a76acb984d2485116622c8e9c89675a446a944ab809633a20d5c1ab0069108e22b841388a60fa41d8427b81ca064c41d883d0ffa21542b04109809635ca050c0a1017602cc1be80050f4a09ec3e496ed096612ac3e28749035a12bc194822d0846104c3d28749021235da1a7c0e31a5509ee05080bb09660f4c25587db04f604f41a796570be31f7c299427b8fbe09ea192c0e517ed09ee0508423082602ec1be800509660f4c25587db0f4a1b8c1928533010e0d3c2f880b901760d9413d82c48be31a0c9068c12869f0df400287a50f961f1c1a783532dda29a43a4432586fa00143d28324821304240b44329865205a2192c7412cae1f2cb76832506a629a22a4c6d71a550c9e4ab8d5481431f7c1e987db06aa35241e984b3064e1b8c3ed8355016e0df400287a5027a0d940508da689f304b469b4119824e04640c843278dc61f6c193869d06fa00141e987a51f8e17c468b4327896612ac25787db152603bc14885490ede0df400287a502d2042c3a087cd064e13e414396390eda17f2549c4af131d1a7614892f50d391db633f83550fad1b5e0738d1081430df400284b307a612ac25787a524a60d84106876d0dae48a40b4898f0d0619a40858245049a0e2c59980a1088a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17be70d86a70bdd101e2ac84069c9b5bcc7128e512b1605ec7264e55866e3402728d84d049e0e2c0dd814d029600d2726d58b02ee393425b83d12c65393625b8e19850e364a693c47908e61e8a2cfc59f1c31296669394931c9a408243ec87d14b1393e1e283c723512ef63708bbc953f2a7c69385ad21c609947754e4d8b56408a725c08530e138a654487b8959f0cec5674d8d9c5236342d585ad2091391e34396d29c8b02dc09f808c99ff33fc83390750b5641ba721ce4301c6035c7664e43a046036475940c181ae03022cfce430b4e167c8264e43a30a168c8254e3b81e20f9a71bc1291f1138ce66f816e9c6340e48aa85ad22ad38be1e5816e8233132c08c43cbab5a12da1bdc3d107960dea713c48308fa1f8c7134d418d5e3502714cd8d22fa16bc8254e278f461e84712c7090e1a0db207ac0b701e9388e10081dc9b1b46148bf85b1209931161118d8c8c732e5431c8c449c432db458f8b31300e2daa70ec7532a4a1de2203d3971252229420345ef926e24d46cc88d90bde0cdc16e815b277e2f8224cc4990971386e19b8bda8fab1f5470d4e159c2a3872709ce131c41386682791870b5a462a4abc957273d383e7078e189c4345b481f85a722e538768b6903f0b62459a398c7310e721e6270dce1b1c3a169c2d491a89c3741ac83985a520c5385e8128235201d1f5670d87d49c27385c7094e159c2a16b42d791649c3f087401a4e1da36216c48dd4e19a0ee46fc2d391c492af4d3483885ab20d11f564ab87d520d9383e7078e189c37167c2d185a120c1255e2d685af235513de06b895686b303c4503421f8f52087c35b835909ee05eca034e19a0f216b48e04e178b3e168c81e4e15a07a16ac81d4e13a08216b48b74e0f8b3e168c8384e0b9a02301a703c6b7251938062d485af231537fe342868d0e2d37a670397a2941b165c4c18a0c85ab632407182d49bcb325c5ff9807176d37766508c03300e2eea6eacb4315062f8a6e9cb790d9632d26e8c34d0311373e63b8dcb8aae30d26e2c9371b3260448e74c17982e2f626e1cfd71fd6181c7d34dc18ab22f5a378d62703461bc259ec5590aaa2cf26dfc133306a63226dbc6af1b6d36f63de89330fe20c74be94dbb87b60f5c38a4db9980e2bfc5df981b192d36de10a8afc9b573d7482696411f99369e2ac85551859368675682651f4d364e369845a9b230a2436a81db03ae4ef26c7c3db07ae1c626c6c1d70519362e8cd96192349360e00283c1076a38724e3c607138d3606972969e9af3014402b84529aef4694a9090e89ae74b740ad4d7197f22d5c9ac8bb09abb1b4c9ed4d598eb64f3496a4d578d5a21626aac6b52eb124fe5068685127d35268ff88cc9a831a9c0e44d3f97f20d045d84d2b8d3e5552155c0510555347635088589a2f4ea468b90690b4646da68bc5a10b5e41e2688c6a124ce267a67cc6a12d4e267a679cee304c6099c7634cebb00e2c72674c3ad2c3d011604a804481db03b42af4cd98b52064a444c9831111332607f95c298230f846084cb1a9be20f2657c29b15a50d663a28358994f035c0c9404581ca01124afc6c512bd252e2d8894a90b7056442d4a7d826a29f23e7c2cb0f9d28363698a0c822b04d408a49f38d4a27ca0eac1e903a915862b0927c8c031d3c3004adb825a33aa32cc20915b516362e4858c8027196400944a187d21282118c557046131e62cb8c788a371f9c28d465d8d8619724e1c771138526d63d489b490330634b6d810300691a56345869508b50a8613380d9018a206415046179962185a64fc59708a5313e9ff819102663d12573c83710764c7c0628ed31d363bd45738ee6987f20dc9ff488781ca582a3e5c5af110d0c3678e8f8b206203e43e5830c834b1b840d24c3b878a18fa2f6d5370bd929465288a8f15fd08de11b855a966725c45998c1b067e2f4a599c97116f1116622c8b329853601c5d642f1987230a42bb8c1e85ab4bec0cc41bd837a093a02ec2f100b906b6b1c82d5035a094a212ca71084930ae7a98f4505ba3cb2009c1bd0025305e2ab8bf28357015cb1683ab03552cfe93186ec93f71a7c35281c8884b0f84a7389fb08492cce7078c3e815b03740564a998ad2174253bc00b0b360d54a274a69825a049c7854961825a04cc7a548db95ee1a6a2fccaf70bf21a6a43ac0d701ba3922431cb510aae2cfa42dc15d05a200d242ad0371f220bcc80e41dd835207723e2c3e110c51dbe3b791208efb049c0998fb68edf432430391088a9302e40b5434f869e15223b6c60306cd1d0620f84548daf28242ab8a468d3b01dc03985328c6b628c890455f87ae123a057d0af015e3db2155c0eb0555152e02f8f3c8953157c2a5863521fd0bbe17784b1095212bc215874885df052417744d58aaa1352341c3e12749003e094800e87cf026405e401f8d0e007a052c3e7014919feaca85fb189d18d613690c4821b1d143a1810c894b0874252400f85e6003a315c04b19f1188609d8ce28c2f305c6d0908303ea43b2301c13d062517ce04594f08be341546b38c2b1a0916fe1068a788abf157c2a54561ab6a568a29fc3e1283107fe0ff885a84b31a0434982588a170914126869a89f30d540c444db8d021a4c12b44678d0a507a232c67f2f0909ee4bf827a88b318c43148c3a825f13e409742efa9b21092141c5d70bb2) (ReplayFast.packedGroup 6 0x4d4100945d034908060ca883d10c208bc37182bd21f2038c16a8445054607c41a4409981320cdc7054099844641cc8dd8135032a20ec991809904021dcc2889335078e0ee48cc91c323460a1c323920c8133065441e886110764c8c09a822f0dc60af488d80e305aa1114151806b03f2144404c86cd1c39088e19b8c1684031fa48e241e180ba505203cc2cb108d01760b480790bf2053c0bd817502f205bc03e8615131205340a5805d03c203bc4de82b307e60f2c10087a309560ecc8b6903f1a4a459a100c4ab0bdd0786370828f05121a641118201006a07841d58a61056e38ea02ec36706ca04fc07789bd0566264c1f084730f8a0a2c91a87e90d721dcc99484ab185e40fc7e19129064a017230ac4ab22ad17e603c807d28ba05a40a7817b02ea05e44c4904d1dc2035c6d545ef8fd245d203cc07902d116ae5ec8c39300e2e42254c3650e0a0d9a225c4ab2676305c6e797990596531c57e8215156d0d261a1981880f301e40b741a5a676305c4318dcf06860cdc4af4099866e301a03cc099028215bc0a7844b02a205ec0ba8179029601f41a484ab096e069403c8387006a12a44c487c5044648340ed94fc895340e47dc8f4d064a590203cd33b182e26f403c87e9063e17fc431832312fd069625b84ab0dc606941f983870d0600d4254898905663642254c4ab2072454c8aa891f095236e20d2d33b182e26f414b81a5063e218a1a4c0bb28ba4cec60b8863096e53a41a48dcf066e34721a4c6d3057a5b3414b83810fc61bc41a444ab86764ce2254c7531b79112e0a7807d02a2112c1e5446d85962bf2225ce2708ee09bc99d8c17300e2eac2ab8b90888b21a407194ba88435fdc994430d82560c32001d4ed159a1fbc40a800308d9101e00092c68693530c3a0430d826e3e02156ce4320463acc8178f89001e4062150c133024e3eca145c20d12e61f1416241ada37e3f9426591a480fb01f40b4411781ca378207aca59153e16bc2d58eb304ca4062057c707057a0d62042cd0114fd01f60b7807d010a1f5420d84b680fb021407a844b02de0f840bc8175029605340bd814f017211144ab8117035a1fa43b9828b06c604fc03e82ad07660f244ce9329015e0a8419342ad825e04fc6c6808d1ab6079c102820d0956108467f830d0f8e393c963407d825e04fc6c687c50c5627741628d5b03ce0814106842119fe0c343e38c4f258e2b9c1e2807c8517255c3f48d8d1c2a29641b2834f046a1e8c3c9878906920e3cabf8406835b255c1f086d319ae1154476920d006a17bc1f086d308aa363470a8a591aaa5d2c11a86151b2212a4aa682ad20fe0be47cc41179b1a255c1f081170fd206b41b1813f0ab61f14370899307660f241e78a93133a0a2c0e480a30542227a08bc6d319ae23b401a81170bdf0d8c09f85ee8897021407a844b02dd126eacb8af729f9112e0bc8175029605340bd814f017211144ab8d8d0896126c1b1813f0bde1fa425b94e90e9a0e343cf820d011917be1f086d319ae0b046848454893738544ab8a5906ca08d42f787e9061e1e4c3c487a3071e071c24d45ef92ae0f843698d550dfa115448c86452afe126e24d8da90b56403224dc5af0b5a42b2225c4b7070e0e3401a811706c604fc4c9855a822f0d9408b855b1b221fa2222c47707950ade23b836506d2349c3f4408581ea021415b87d4810b02140b74117861e1e8c2ad81a50dc20e949de408582f603d415b817902ea05340a781412dea0f9c0428083022d101e70b85b1215d0d268358ef115b606441338cf6822f310c4ab8e151b1a29641a781170ade12dc1a487e9035a17fc11a873f09360e542f7844b088a17e420345efa66e06949f48a89146e1ee425ac8d112650d2625b8a5912ae363470a86d30fc60a5c3fb8455034a1c541ee83e90cb250742489337069208d4203ce17215e16c485a434995420d0c1348ac7144e2b4208bcad7096e08d408b87e91b4e17fc14d897f167a0c8e11186e1051d045e14b81a5022e2cf419f83450ab22f8a14bc2872e96483208bc6d30fee069438a8b3d0cb2099c14b8eb91d7a045c75042b79c7605ba150c7c70b62313c8a28fdf196242d20d6cd8d12ae29641b2834f0f2633fc0fc81ad05423ad20d6c1f915b606441a4883d04ce21843738eec81eb310c0d684072e86255c3f482b70f2639443ea817912ae0adc1b180f50fd20c3c188808d0f261dfc0bd8d8d28ba05340a7856f1c2a05041918dd5066e303c2448bfc864705043ea856f0bfe12dc4bf837d079208743fb8253036253dcb168a371c5224cc19184a92a3e23045a942b78faa05ec0ba89570fd20d9415b816f1c8a17fc25b83d52a4d101e0d68e2e86eb1ce425a43238aaa3704663831c843f0d0c19141ad8d6e0af4b7984070faa087c0bd814d029605e4a2e836506ea5d2c13d81ad03c628ca1bac2bd0da60e0425b9547050e0dd2203cc431c9a389c0a7845d2de618e47078e130e120d7c728859f2d76240c05384b706fa17bc2038dd48bdf39542f74903857a1adc4818257145e08740e145efad7605bc25b80b707a20a1c2f7463988ba5bcc15e856f088210e40bd945d08fa120cbc587091ca205bc25b94e90bde029c1be9511314e079499d840709522d0a2f7c45d02de12dca7480a706fa5444c5384070c724b5449987f10bde38c49ba8a1d17b5)) (q (ReplayFast.packedGroup 6 0xccc12a8791000a0df47068d5b0f2a00fc2ef85e10bca178c39786172c1e30242fc81c503864c1c0fe822f09b63694058803501ee17c4c3781331a163484b018d1893c3001401f8d0c8bf30ccc12a87952bd1095634083330d12357c1eb89e10e260954719825506661cdc39789e10f3604f43408d5f0d221a4c28e85bd02d205bc71d82530bf2081c4ec425593c20ccc39b872f0f36357c1eb86810d121c4c34985c319be095211cc235047233126afc9e10e6e1cbc3cd86810d26357c12ac2571ac609526afc33313c21cdc397879b2b961a0434982531a5352ac2b049e193c20cca681c12d024e340a686c133258d333e2b6848e826704b4099492582f21582099c1331a190956349868104aa00141be85df1249017e6be8d2300be357a17acd6105ea63740e44cc384b200142ef8d28947b00142ef8ccf1b1228f46fb40df812e359406f8cc29ac717941a44d5b812e35d40738d6499fb33f4c6781f11b0934a66b08d6b198629046bd4cfdb19e36ca224c07700e2123a070c449019e0382492c92530ba0722427c6890d0233f23fdc07700ea29b20eacd631a52027c002803f2b821fec42795d103a934b66968d67025234a2696c127026634b2672c2a519c935661ef94049aaf460c2d891888deb1bd4a394d25825204cc7c849738cbe392c334897307b229c267ec4df19f934764bf84b881c311340704cff964a2c6427f8b1c99fb36ec66546d18e32083c36892ed0c6633f24e4c02b004200a411089c88c6702243194cfd8e3253e438b4ced8f9a0d92186c30d054238dc8174adb84a25f5c12b415d8cfe057401a48db95b6236a674c7532a9e1dea66bc5a71eed2b9e3ac8ae699ab00ec01f8f6a997b21d42158e7099631d3c25d4af395e60a6c5ac4caf995e2ce24e2c2c1138909d63668274938b014c4e2851a94031dac28b8a00994b146409f4237846e4272648c7530ebe3242617c74709e92b9e3aa8bcc95b7098c6174a2fa1a243c41328ed681370ccc25d872d0135265ea4f8a2f15cd04ae56d812a90b7216c4cb4c918eb62f2a640cda309dd11162d29022825733b4222812b1df90c3609a830c98fb1dc4674452383de07e4861400f801e43d2290c5230a420232627c04b00923a92007d1271f823b6c00790d4987331f479382dd1e8130be1338ec2985316c457749b58a2e125c3b58c5502ba26d25b3c6290c622d9a307c3c30c1d28be2d385a5207524468b784cb1f89236e8608ec88d5728bc1bbc6bd06ed181eaa682090d72236a120d0511222411c80a8607194906de0db86ab04812b9e8b485b120812b3692b9571122a19bcc314aa1aed6554254fc3431b02614a53fc29b19f1065e2498571032d29f65fd981f1711296627f939a946f1b34109927a94671d4c28748b9876e22e232bc4cb0b650e3e3a58657071d1a7e26384cf1f8117b634f85ec944f195c1c88cd49443014402b8d92943b0a6c0e4486d8bb21b2cc3a4487839e0d1436485d905921d742438909298a21b4267830091db1d744764a018e9a1e7a4d8cc57168a4a445ce49af8e9a5152243c6cd068a0b24a1797bc885b121c35a842c935b149c2b385cc933b1b6cb8e48ed8ebe23b24a5c6a50536084c11f464d8bb235621d2c6d9074a1934b8e491f831a338c0c549198272545a476c753174d237e3a9875d17dd23463aa888e8ad711d42b5488f8d8618a4b87888f0c11227e6148c80816b47ccc1981bb016921a63a99752908f45848af84c91f7902d635e80b48b73236434f86312f3a16e23eac8df2de11f1e1aa98648f3b1d3cbc0477f8d721dfa3c6c6d92dc51e2639d879c8eff0e4c3a796d28e8318c4a33470781a21bf64d797b48df71f8cb2746f1a6ea1eb435781c88dcf18a4678468d8716391a342d45d131119564d898308ca7301c597883117011916a8582888c731d9416793248c570da43ca83648c2b2314495899e843f28848f6821e89fb13f489540d98a5a14ac4c9400f81b2003a2fcc6891ada116a2f7c6850d1a1c420ebc1d7051110d621a9848894b26248ac444b84de3244b3a444595b633b478d442b90ea035475b43cb800a0df42154349840e06fa192c70f18090a2e19289ad05150c964d6907086431954329808c814b089c052431f88ee1b4cb2695b085e31a84a2342d581e61c3450042b78f1a1e0c3a442a388ca0e02145d0790b4a41a2100ccbd049200ac7df40af8df602ba0f0c7a707d6129470341a581de142c503405dabf6017204cc14f02d1024e4bf94170069017602e816880fb58cc70c405d829e05a404981e1028201f4255805d1c1629441658db680bb01f404984ab00ba41040ca883b264645bc04c81a500ba41048b782010ee629f4717916884031fa48bb41a58dc611dc4a59168813301f404984ab03c2050402e80991c162944165821506424b944969441028201f404981e100ba0264528814b2676112c0d28a9106a252dc1598cfb06c906964288e0a813312ac0a091732082065441b931f182e4cec255831f10c6034476e80d70189024eb7981e100ba01f404c81a51c160bc4a2e820122da40fc09a819510764c8c14585ef0ee6141c288933514fa13248ad916701262c040b98cfd06c90a2e81f8195107a218409a945d045e1b8c15e90f701c60b5422282a303e22624c0c4201a676355c43141a5a2e645bc820933b182e) (q (ReplayFast.packedGroup 6 0x1acc19087108da349e41a982b30da1128e4c19893006908e625181db047105b6109816c8e27176440041fd875e07f237ac75928e91b5e3638a7e8d472f742c1848108f60ebc3d1890e8d3f188c31498868d3b211c34f89108d372e9c5f783f916991a4eba888fc8d23227c5fa4005800a2722344c0050de9181e00286068d03001448c41a5800a06920f0c00503c10ade00282b6815f0014057450b800a142a1acc00506b1197e002958c884300142104655800a545a0d3c005034d0a0600282808c9f001455c4617800a281a307c0050fa117e6002893c8be30014bfb45e9800a4b42085c00502151796002961c84b7001412d45e3800a206a2f0c0050f15104600284108bbf001434d458d800a1d222afc6af0d5a2b822a3c37d2d5912f625e815282bb56540ae44db972e601c5ef44bd991a2ec4c038bf889131164ace446daf9e249c46c892911de1a849cd93170cba5bc4b85804d03d6118c236448587be1a84be78a13284624a2238d565175d11b609b860e88d31b0cbd4445999365eec0ad44358ea61de2215c7330f1105660ac89b4879704746524333866e11b2192c57526e50c7e3668a9e85eb10d422942ef8b221952150c31f0e3101f69a9807c848301c450642399af22222047c2c9011d017e2b3805e83fb193cb8e41d5814e10aa0e2c0f3064906ae06a880482931d4c5734133826a0a82086c55725724aec1ef871f2ec214ea06fc6a31605027e50c975a812f20640c5408f868a25a202fc6b90909006e59e886280331cec0d540158d5e151a004c74d151500160028148800f1f9c2e84005800a15a4003801900e601dc0308332800f00643fd805700aa014c39b87430bbe1784624869d25a628fc5168a31146a189cb0095d0800b0014659801b000a001c1b180092962025a004c0190d121a44238887131bd001e00285df0bca5234af485df0bca52341b181fc800b001401f86930bbe1a04004805f04ae037c04f808f0f8628f411c81c929160f0400a81d50bd21b8c6628d07054e04b442f80072b7d017e004805f0ad200141be87370e861cf42ef872f038a185c177809f097a490c117808b02c602c44bc810d066603dc68a8d831b4a0bd4371813304810bd66c18333003200141be87e927a6002c6ad81330be10bbeaf481c5ab96006c0b1800900be1a24349868104a6071438a841d29560d7c0c541c580be006c39b856900321a241af87d70fd1002602f801b0032002417785e50bbe1a4c340825714de0714af442ef8032177c2f082ef041219941ed833285df1a4c34082530036006402f80090ada11620e2c0190bbe1784b1883cf2bb9017e00d85690d121d0c340872f00be071438981fd013e336c26d41c58032177c2f081c50cbd017e34486810e2e00646f48e3f1c5616a46be401b80be32cc02f83630bbe17940fe948d00360592155c0f307ae26e2152c13d13b1075600c85df0bc207241828b0b16110716c708e24811f1a4c3408253000a0df42ef82f480bf0ccc2b4801900be213c047809f09b602c4155409f8bbe17940e2408f866615a400c805f109e1a0434481d51b7656d4ae0809f1b06023c67e89e1048335ac68282df1acd023e00c813d00c3165c299405f80be15a400c858d2b9600642b4833300be1fa42c6813d00c2075434985df0d02094c04781650f860f2c11c85df039215140a080190fd215bc39b87450e7a0bbc0058add09122bc2047c3330ad2178c349868104a60cccada80190ad2017c2c684690fd21f340ea8d83000a00fc1be85df0bc2356c2af84df2a1615b400582912bb252ac05e808f054a055c6b28ce504810a966858d13054a33822afc5f91a51017e1b681d50d021a2438983332b6a360c2b4869308d207f46b184db254a02dc0b1855f2be6356caec805e8bc70f5c9e941d5866600642ef85e107b629b4b1881d48b1b33b43f44459a95649f21e5c3cb003200141be85df0bc2636c2c68df708b230f22b0c6d7265a156450244518672208212cc7e30891075610495e88387294419a8d008033070c00c833304b21e4422880550ac2015c0298d2d2962178c6c185611a5a359c0ea8d608bc7015c6c18005007e011c029809f258d16360028d890bd237da2b0c56103f607bc6ce45619bae07b46d6445188a2006c0b4445184b2070c19984510ada1632228c1490ada0ccc002837d03861a2434885e10bc6583c295852d18120aec2b08451295624940b2425983861cdc39780190f3611c498682588bf302cc155c16302190966199852d03861cdc39780190f360ccc1ed84bf27a1025e12c8a40803305240e194b104160ccc3cb813d000a00fc1be86910d020064ac789d108d2360c04b82ab07ae1074a75828519864d1c04f8cdc85570ccc0e1820b027a00141be86910d02563c4e887970f2a1a243888a610589025e0e18019296202ec12c4019838652c410583330f2e04f43ca8005007e0df439b85e10bc61cbc2fc960f0a56302415584691b0600646618d0d012e03cca758285268e337668192c6948300142ef8dfb1c8233745208d969a1b1584199401981de00622fcc1c306661e5c09e87950e6e1a24397958304aa14ac155856084ab0f5c2e194ee83fb37ec69182e31b2d070e0a4856d02920ccc12a81c307ae177c2f285f9038a136c3f195e48267001401f8097026661bc9308d0a8387) (ReplayFast.packedGroup 6 0x71e1718e9e80db0f640f3806d03d63b5404180f3050a3ab426583d901e60a14a608eac80db0ee40f684e903aa3adc09680390ff2224498882e10ffe01b4760800d07e60824055822f0cb2071c77285e70dfd0a860f682f3196d0a7e36995ac836b17bcc4b419f809a4ee2084c833105222f440c408385f23b440da9113087a020c88c81091f5a0be4768829f1fee05e488f84c92052169c0cf8e7f01ba0a84884429f85f23b440da91132052067c73f80dd010644640848fad024e03fc21e91091b9a584a0dac083223204247d682f91da240a414f8ff7185206d46a7429f810644641e190290b62067c73f80dd02123eb417c8ed102f2447c2648aca833f18f40419119205204247d681270c6a20a441b819f05f23b4431a882f113a0a7c21e89ad220918d608486351f5918f60848fad0106446417c8d511da1067e88980e52cd1020e8148083222604247d68127033e20e40728190833f207c17c8ed10ede40a404191130b52447c0bc819f1fed020e17c8ed1010618f23b7c2f91da2020c3b791130c7b276409e863c8edf04247d68f3d01f2221c814410982123cf2263c4c71595042617c8ed102fe447c81481090ede222488c85a7032922268148083027622ca3b7c10927fe40a2084d02905f23b440b881091fed0be681482f91fee0da40b98fad01ae243a321cdcd120918d64828f3c8a9720d4b22441f824e13da17ccf3d20520ae609684f685430ee456541b589921694577419fac563cf2041c89f0105059e027803f076a558a041d0ef205206d488980e5041e059c0cf8207211600f4041808b010e25d4864804d03ce107c962883d0542058c2a58ff685431f2c88e41b5a1de081c1078167053e18d4882819f20524484041808b010e25d486481b50542123c1f982b922120dc49ef9620857343bc1078167053e081c0458083036a40a415093d3223a067c845803d010e25d4864804d03ce10e421e911f1da2168c06b841f2ac50a86103820f0c6a44140cf908b007a020c045808712ea4324026912103ce06d43718f350da60ae41f3892529563fdc7689499102a223444d87fd2c42190c093813522121dcc7d68cd122310a7e0da95ad0da60a7a0cfd121036a0f141e083bb2226441488495ad06e60a820b3d0ef2052081c845803d0106022c04389752192013410791211cfe067c4bc8167223e060c76882f9078a0eec444911285f303740f38cc082cf43bc8148e7f01ba081c845803d0106022c043897521920134107912103ce1dbc88c82f90782441448884af02cd24460cf90291cfe03740b9890f1f590be60f390ef0106022c043897521920134103908b007a40a473f80dd12f24b1a0cfd0291cfe081c845803d0106022c04389752192067c107912103ce440c17c8ed11222107c4da4911878a0eec48849b581ba432402692c68edf04d41e385a72ac50be606e90c9009a4484048826d2c4a2054425951b03a60be4302876f1f5a01fc88c8135301126b646e9108913f227c79e49119222444a4bcc41f205106d60da8fad30423fdc0b9836892d305f41b4493d81ae538a286c1fb0a19249606e80d71cfe52ac7684045825a011248cc59d2c1506d6814859d1e7a049c0da94ce922310f4884490f9e7a23f69ff8839118b207cb4848b381ca035c88989d91da1227e16f90fc911310e4884441f825a3cf214fcdc701e2106c1e888712fba0a7c1f49553083d0a7e6e380f108360f444388dc7034e0a7a438c6170d663f1a431c7532865217e53d8f76909f16c48a348478b52169c89d482d81765ca2410c937126a23bc46c86e931221dda0eec6d9250a177c93f81dc9037145c6004819906e14240328192900b099c69848019d8e0bcc75645258a52149425f47fb8aaa47aa3ebc58714ee173e2b485ce8fab1f54bd647d18c52189460647cd8ea64cac23f862327de17523e1c33b066e2b1a3cdc33b28b108f6357800b2d1608f23c5c05326f1100e20195728f1328e41c9856d27c1094e41682a904361aec1818253036262da3a2c8d909a5126e24d9597040a5d722e6c5690b991b462c99869184e2e34aab860d17a9164e3c48bd50b261d14613459386aa1e2c3c48bd52a46249c46c8355171a164c59d9221184a0c1cb3686230da2308cb85973518411b4691083550fba1f1c4b684410da11e2e35086af184662d456a4593983e0b9419f91eb0d421554611859318391e260a7834d2dae4784197873b171a2b5459d86af06761d24b9f8c268e930d143af97628e8b18345c64743a95a24ec5b14741a5aa2a1239ec76b0e9a125c2c64117918a1fcc45995b90b6a16cc08b92c08e6f47c419d947c80171abc3d640078ace19b4a54800b0fca10b49579215000e2d4c5518b5716b21cb68f88db10e81001e00587df0fca10b400392af0ace026459c8b2b0aee2cc459a8b3902862cda2b5c72d0e7e12e2182c743060a2dbc3188b70801716242b540078ace11d42c48007066e1cf42c4856708ea1cdca548aa90ba2002c2e647378e7a1cdca548a9c8e6f1cf4a6387368e7b0cd4c34873d014e085423a8589062a4abc4d68e2126ea24a442981b68e872dac5b38b688e7b159c0b746b5ae6a595c1d8442d8ace0f8421687e70ace0f8435a86d311ae4d7cabb80ef2d2e14a49d74737a9522ab2110c2211c3d1cbe1ed85ef24651c5e1a1946c8e23)))) (q (q (ReplayFast.packedGroup 6 0x6004a3583db250a080c3b886d92e32125cbfd813b011a5b1424b97fb027651ac28b87710db25c641ed928504060234241847913b251a4a8e86950e9e0fa41f6858d0bc600d41688c7887df2cbc5958b2d31762ca2182d4ab02ee059216bc4ff0ae24e842a988c3254222c446688bf29410a662d4844484e30ebc354421d925a5a520cbc3e10802065a0f0c6bd043a177a0ecc0bb0a7d0736bb29285075e0e940ec8d43023a4d420cbd2ff0c0e47ca0c7c7650aaa065a05fc4030b361b743e3835523aa616414c973f2e6a1ce43a880bf04de5ee4138818f17ce056c5c08bf717e5063e350818f173e2eac5dc84930bb25dda0c7c6a1031e31d462c849305ca5ddc5af867b01a20ccc0a0818a831f1a84137818f039a0784493969484e3300c63b8c9918b62eec16784930bb22424a178915124e500461a856d3066571c4b740bf8b360d54b9f87510e725cd436e829930b247543e38403017e054c16b8271060a0fbcbdc841316de321419f87fa8827054c1838337123a265c5a58b570c7615c489543ef8592056c5f685d909fe0fba182c0bf0b361f1c2018305170d0b5e1aa86dd0532166c3e380bf02a65cfc3a887392e6a616420182d702b62fb45c385d909fe0b241f7d7b909a62fe41f7891485af02fc16b83550dba0a642cd87c702a65cd4c2c830508262d2c6338307066e2472209c3550dba0a642cd87c7017e054c27f83050e8a0d542cd87c7017e0b5cb9f8739080621fc20985510aaa503419b8d708827249c19b87ae860b0d5436e82990b361f1c05f81532e7e1d4439c973530b22e945e484ff0bb20b2cbdc8bb10aaa15c4249811711e90b5e1aa86dd0b361f1cb9f87390e565cd4c2c91d501a252dc0c5891f0c420b5a05fc0bf0b360d54c2c973504e2034453b973f0e721cac36e91d50f8e247c16bc2d71826483425d427181a24ac42098089123d073644788e3120203440e696f10422559a0e6c5d90d8618a444788e111c623cc48083dd249902fec2c859b06aa5cfc39c872b2e6a1b7414c8403017e1a940e6829b04e2056c27c87d5060a0cec0ad829b0d8e344436b86230fa2117423084d517c10c162a88555281a2fea138c1cd017e166c1aa973f0e565cd436e829930b20c1414d83390a0631a41388ba6860b02fc0e6829b30b2166c1aa973f0ea21cacb9a86dd05320c1419c85030a0a09c49ac8c8725ca4bc44968551290514162cd985906aa5cd4b9f872b0a061ce436e82992f722eca281c33905361b1c35286e719e2002c311863112522484477920f307e1bb49ac8b9508ba2f0426ad48918210c162b884930d4a0ce42aa899f12424a8429d86792eed073605f86a5045e61642cd83552e7e1d4439c97350dba0a648ea87c70806073459b8b4d164a2dc43309695067224a449092e111de483c28191d30c460c140a092ff306213545a041cd8d4a07340ad8b490a0a2c820e6c59f09fe33fc59585ef059e24c4a9f8450817f61641aa973f2e6a1b7414c91d5080602fc294985906aa5cd436e82990d4207345b8815b1692141627f82efaa464f1c26941cd8d42166c1aa973f0ea21ce439597350dba0a64c2c87c7039a2cdc5558b4d2d2a24a497088ef05de140e361860909ae1ba41cb85e916810bbe4d28623060a566ca8692ff071606ec5a0833705de135626a8b58839b1b0c35086290b3e141427f8503130e262c2f79317295e1eac0e68929277623bc07386e88bdf15442aa940d1689167e314939b0eee15442aa8915281a1fc4b4a8b2c8a5329dc5908b2519fe14a49cd40bfb0b229dc2cd83552e7e1d4439c872b2e6a1b7414c91d50f8e100c05f84f90b3e2f2c55d8ba30d4214a427f87ab2ade249c3118d3711b22f043bd959b06064bfc1b283371602265a2cfc40330b20d5436e82992e6a5cfc39c84f9042e1b1c2cd87510e561e942ec859f157e1a84b4a8929124e23dc2f7886707ba188c69b8bc52a1a06c42f898b706060d922f7d2e111de182426b86e9072e17a45cc459f880661641aa86dd05325cd4b9f87390b3e13e22f4c45d1821167e31486c714ee1a842949317295e098c01b45298e721cac2a885550ab25034a438b8e89f3056c5be8b890c5213fc350939b2ae21544a068b7e817f0d54b9a84030a5202fc457815a817f29dc2cd83552e7e1d4410b833f059e167c2a897cf1252249c490924710de483c475814109f2062c08880bf05fa4a64b51418f859e0cfc10b86c711ca18a4bd681cf028221cc47381110fea53540c74529b0b20d54b9f87392e6a1b7414c84032f721a8434d82e502b62fec53e8555124e5f3a0f0cb4716be2d44c0f8b1c800b1adc3d3800503c113a62b69744880302ec2b6983a8437086c2f4421f859e1d7c10f4383870e172454943758a5212da1b8c1f703f61baa17cd8a90f5902ce1759522814b02cc05242d58ada024a0f7c2130479000e02580db00050756395837480db3b7c0368eb6838f31ac087406d80ae3ba402a8ec7004a01d40e38ec1037e4c1c11785e705f2392443a8e9f02de0754772837109d207bc0f583831df6020c1f984011dde01b416a85c31de513a602b8ee91dca0ed402995031d59075602a8ec70bee3bec0f781d485f3071c760930700ea00940df80551d8e092404181eb01c63a7c0298ead00ae3ba40ea87b71dc9075602b8ee900a63ab42fb8cf51df5) (q (ReplayFast.packedGroup 6 0x642020c04100060cf4007819f1af215bc023953912721fcc028806d00ae018482f953d0b22327c1a88991131a265426585550b6901866518cf705ed011e1a889aa800701040078d7900a201b402a8061000605ec80e841f1fe5000e030800f00a201b402b805500a60994041835d008e417c8348855206e0edc0f681290005011e007805100da015c0238ca3024e06440608837000253b40e582f3258e44e41db914280c3003c028806d00ae015402380531fba3e9c7eb8da101b60edc041835d1f223edc3be81ed080e0302020c00f00a201b402a805300c207a40208fd104da3e9a030c061001e067c6bc856f00a201b4013807100ae015403a89ab0a0a54f42c886c719e627fc5398a5d0106085c06f82c52ca6289405d8e8904da39ea020c1e90d8a003c028806d00ae014c282953d2f8e05040208345037e414c0378d5713c90106007805100aa07a41b38057193e54f4282806d00e601dc08c806f0a661e5c1a1878d008245ec4e390de8233003c028806d00ae015408c826d0686438487384cb13b50466007805700a2414c8bd9189194604620f4c6c500c2003c028806d00a614144c097c7028225ec0dfc341122e3f448298219024e03020cfc59b1af1018602b80511a89009e007802700c206fc0cf850500a2015cc24827707d6178c0f489ff13021b3464f890713b507a60288057309209dc6bc856f03d2327c16641e986860d044bd41bf80c2009c0df805700a2235cc248a2504ee26141a1850513ad06fe013800f033f166c94e4061801e009c0df806103d24d1439c873b0f4a1b8c039805700aa011c028805300da3f448c190df22f6036c1db846b1ec222a401d8125033e1ff48c881ed09aa44ca0f4d29d0fb25aac039807703d228a452b8587148e14cc27f918883d307a402b80510d3261220f4d29d0ade5aac96f829300aa437c9c389b7131a073c51a41bf804e003c02b805500a206fc46b9849144a0f741f582770d5a29744d5940100da382486f826b125106fe013800f2306015c8bd83b700a201b406d805521be014c7e886e3008e009403a835529363d8401d8125084a11ac45c88a703d607a49888083214e5a040df82491d11109602b917b00a63f441db805100da036c338918f0dc6109440a88a9293211bc7ff8559128646342a2925b149d1096029984b1fa10d5602b917b076e014403680db00aa437c0298fd1260e429c0f485811ec10d3e2b492048633084c436402780ae0144013856f08a5009e013805700a235e4c2483eb06aa235c5128a5d270e165c52142cda70e290a013c00f004e0cf446b805100ae61241f586d3059a1fdc18c947912661fc41a784250ac2510415e8958884b014402b87f7067a51e449a88d90ad21f321a7c9330fe224d446c939725724e5452385510f990c6652b8a1f25724b543de87511005009e46b80570d9e0cf4007807300e2009c028807500ee0bd4c24865107ba1a641f58395100e0c641a789330fe210942b092b927fa292a212c56926d10d3e96a87bd0eba28d218cca15140a2844368875b0d924b54353849312664fb432691d924ea0b1c18c958928ee275a07ac71f09261ef495c8592801f35e42cd800e80c3015c02884dc801f35e42c880f51af214a41a7800f00c214144ff87e914ba201c52184932d2a0b2caac857e81eb14a41a787e91af2003c03084550aca1b142b7805700a201d4282858f2f8e05042b68503100e10943e28a710176278c1b287951c5203d4499898913ca270443e89628a07141428188c1126660ac4ef458f9af214a4007834f00c21fa422a856d302635e207ac05500a203d42aa899088ab164422a452382a25f1a22ac56f08a9140e36286a100a2014ca9c87b9067a1d7c0c28141255a26ea22ac6c5100e115449983090f7228b43688b85145111562b087f12f9d0d3e00785291af215bc3ee87e3153609bc02b805111ae612450f83eb14ae4ae45c289430f720cf436682a71349018602b805102a629ac3ed8a970b22327c529957b1475003e2948d79001e1dcc3f487c90ade015c028858f0b2a11541f0856100c25f3c49587f3069e2824523938714590d3e96f834f142a2964368434f88c21974c058a3480c3286c52993871475003e2948d79001e235c03042ad93be26ecb49899080c30a9c3ee805100a606140a78060854f0154028931c80c315bc0288053030a05040a88561054e01844ff886313bd0a9e5128863140901860298051030a05442b081410ade1ab49ca89212542483c0308717026723ac4e94061935649b44c8400f9af205ec0b48d790a520d441a6835f06c20cf43ee806111ae15442948d790ade003c099875328961ab44eb9807136504ce53989ff1356289427f8217272e1ab42b18503125221b452e400f80a20d3c3718d790ade0154029800f055a04cc0c8883b107a0a9c4ff89d306721d643698977304e17a2153c86100ae01540238753289652742f486af0d5a1dec3118523054e25046308d3880c31dcc039807700c117a63bb956f293a1ab45124505869a14122f1ca5d13be0d0c4c8429380aa014436a82928b3f015c029873b185d15fe02b8055151a1b64a1f45298b1235e2282c14f2f8d140e02b8053151a290c24b8c3089f30144029985489df144c3c544d5856e6272222d4e9283612dc277874f050d104e3b1857e8807) (ReplayFast.packedGroup 6 0x127a0d6c003139d017e001805e8343000c4e5419f8006146a0cec0031371065e0018330826f000c0ce41338006269a08cc003239503d6001899a81bf000c4cc408d8006264a03bc003057501d6001852e80e7000c25f40718006260a037c00312fd00d6001803480db000c046406180061e8a02bca4522150156522910e80a7211c427913e80a301448c385b1230101462d398aa808f45fc700904c80833f847c885b11fb9009635087ab124e236449488ef25c217643618629262e4e6c3aa96f12e1600941b886e9026e0f747dd88f71092097c0d081d0804b1b0c31484692ad21ba2011d02705324082010c3f10f59003e3628b3e8007000c01083510b125b6a001c021001e014402985050b1213e40c38141055a00842c496db067a01440298187028214140018475004a003c4418023130a275c47589b2804700842c496db067a014402981870282000c23f80250046003c0868557128a2682012c0210b1201bc28289db0046003c03096db02820d444db821f1319008e037800f0ade008c2bb80610282053cb6d89db06a226dcb49898c804715bc007805100a6015428281872db605041a882ac804301bc007805500e2011c010800f00e601c402a80230082293c96a89330fe25a5452988d7272e2812010c0750926003c3ae8071000611742aa80df23fe140445188cd0b6e00842b6800f00e2155400180230082117402884490fc601b406084f70122482439486c91429008603885550006117400784930eba47fc46685b701be140427d80230082015c028805300421f8c01288c109ee3b9c2658ea880eb01cc038805500460104037800f146a28a496a8555257224cc2c987f1310a1ebc518833908022572039c06f00e614144ed40738a0a003c03880552af6277a038c0710a0a2792038c9c100de28b40078055148e15dc24980230082299c2ec875d06820b3c9e68a1680ab014402981510b22061a012c5750f6a15743a040239886003c0378023147e1d4c516805100a628a42b985550e3628cca198a3b0282061446b833d01e9008e007802304de310c523857713f21584007802511ae29ac0a1811914c5008e6218055001e1d7403780230e36295a02acc4309fe003c2ba875d0006117403885b300aa233c46686750d9a1b1493a91cd25b21ef44c88a53067a0a9a038c55509fe003c2ba806f00e6000c6d787b500e201d403b856111ae1fa45298e35064a622c21f8197149504a62b980df9a9216ca037c59709de165c9d5805700a6165c278800f00a2037c28281872db601bc4e0814106a25a4c4ca40df8b2e003c02880530a0a061cb6d8141067a0d4415685730aaa27ba030c05100a6061a02ad1fb0f71011e2ba85731451010636c805700aa50fa007c00300ae0144029800f017e01042e085c909e2290c06f8a2500c213e4b6d818714ba05040a783df092615044ff88c725ca04cc02340df808211d40014061817e2894030855714b9018690a8041817e000c53980610082037c2248a251442154c1f58a5c81bf010405f8a7301be155452e40df80c24e72020c1290006037c23b804081bf015c03080510bea292405f8129153629cc007800300aa014c2248a250e1e1bdc38480df14420a3454683eb1356297436582d714861e2c21384fb1c22182c5409201095e3e8ca608f388253003c0018259017e000c2bf8a7308ee04a2030c00f00c21f8c00180bf00c215fc539807100ee123c094c0bf152e1814001845d0d4204a497f8a812a6a189448088ff112a1fc42f5937527fa62141be855114ba076425393368253009403a80770cc60466200877e81bf015c02a87092fe9018605f8a9b0ade29cc001845d00ae014c02088d7144a4e5c2ac892b0fe616cc27d84ff101e290a020c0bf0fd2003e05f800e804f1abc177402394ae124c51f400f801e1624007800300a2014c95f8a4309f2061c52e81410926284c23a8a24801f02fc007402180ae014c0d6400f94e6310c52e855500aa003c8748e3900061174039804100c2290c4038497004e2a6c01080df09f6167c4e984d52f550086403805700460084012805100a601d403b856f18fa199cb0a86d30bea4e1470840df8aaa015c1f28a250726362a030c00318862974007804114e6155402b91a500a63f9471c845d0ae2132c8e283e5144a10fc0cb404194e6155402b91a500a63f9422e8a8127fa24ac3f98041100e290c2b88656808329cc039807715360104521853313e1010603a8077004e19a433286f3102d009e02b80550c3e35dc546400f800601c403b8ccf001e310c52e8a73004e000c22e856d0f3a28941be8d1f272d009e0078a730c46194454d856d144a4e5c49388d92cda274a007ca73188629742aa800308ba01cc02b805500a201d454086a727fa24a4477800f144a235c54b9535151a15fc36c89730c39003e5398a5d0aaa2a049fe89212542249c46c8929114a175c4a4805100da117402b805500a601d403b83df2d5a1ca49d0837f01aa290c403928515362a3433287550c4e1de46e193c921d604a4150400380ae0144a9e819f004e000c0078d790ade29ac54b85052f8e148c4fb814114a6155446092eb1399003e013819f000635e42b78a97067a14141a889f713422734366875f0f820c744994003801e0144029806d000601047c88fdd194602a498f883714d2))) (q (ReplayFast.packedGroup 6 0x175c0e340398002377c2ed85d90bae130427180179bc60ed4b0b4001802e36d40008de701ce1404022803902e205cc0ba8d6919de376c4cb82672e1a02a2022c0450073353401c8d0e808b00046f380171b6a176c08181730c4205c4ad28ddb098233bc6f182672caa10c405440399ad2005c6da80011bce039c07d8039012a011201cc0fb1ad2005c6da80011bce039c01c804599de05fc6f985a92c1500e60008de7002e36d42808045100a37cc0c08dda800335a40008ded02760f4465c806b0b3a030c09080391995030e0008ded09be37cc2d1807f895e37c2035cd0f00d6378c00b8db501c600046f68501032620dc44b813b0bb61764b0580f7024213041d0406b802e36d407180011bda04ec1e88cb92b4a138c03f80f7020e0414a6d89191a1d000601d8000809b15a40b74001800237d41e380171b6a07e46b480e30186378c21c8df30b4e140421e8cef0092558a000cd69002e36d465c804d0002367c0358de30076030c0fb81f11b92361c09c81a32996184c3278654807700ec68740c3809e038c28092c5107a4ffc687406b86e610eca8280ee800307ac000404d802e36d46b480e30a0232e403583b91bc60dcc21c843b2a0a37cc2d380ef1b3e013406140efaa7606a421985de818717742ec81d304c609946ed817d19dd000607185010bba17640008cef02fe05f46f98ddb0b4e098c0e9804d909a0662000c04d0bba176413281d31092212c3f788150002030a00bc0171ad100e612d8df8802f005c08c8dc91a1e00e46f681d9040a03ba01cc01702323724687815705c2361c6fc870f04fe232c2908df5007253243b981c484ff343c280883f104a329c4098cef02e2353201ccd0f007237220e2c5010bb6176428888b52646225c41d839b194e378c0aec43d19dd055e2ce85ad1be237e420b81c48233082c079403999720ee46f1803901df0b846c3403986e610ec2fb9553081e108200bc017007213046b48de71bda16c41e180e51bda35a42809330807335a46f380171bda16c407285010bba176c687803b01de33bc024811901ee040c6a68095007104660778cef0092343c01d8d691bce005c6f685b1078603942818dc90a024cbc2808cb9101a1ff46fa81f303da361c1408d9e81df343c6b48de7002e37b42d883c301ca140c6e4817d1bb603bc09080890a4605fc6f185cd06e61ad40ae80d1131103be01d802f04fe367c02681ed02ad00e63f5978e802f35a42818dc91bce14042ee85db02760f4c1ce8df5041a16fc08c8cef01de012466680390122149409080f7002e343a292c5db0982138c6f18d35086259521cec13b01ca14042ee85db03f60f142928d87040a01b453c80ef19de333402480392a0e02441ce87eb01ee0482292c2e11a1d148e6f68de70b6203940bf84c71be503ce1e880f305090d1e6f685db0bae0d1a290c5d90bae1dd40fd83c70c7d146e2ed85d7070914160728cd8873b138c6f1804f0a020e741dd87868a070d8c6fc439d8bb6176426084e31bc60eec1ce45019ad204b468744f985aa2214bcd449f94ee127a277c597075e0744b6281cc89470394b06449f8fbe162c2e7446d8bf6057207ec0fd01f6150200bc0172be111562c197fc82ab08ac0aa928e87df12e440484b6855b127c2368b2b08aa128c59784ff0eae14d415683ef0c4613bc97f8b3089df15542b88493310a5f2c49582c9022d13762aa87ae89ab02e403644a388da2cac2519215165a15dc26a44a3a42a2cb425180071651128e2369387165511b62368b2f09462cd435084552f5e2cb42aa87ab1242473465d84d5817e2ce2236c46d2fca2cb2236c59d08aa128c59a84c112fa001c594855708da60040ad44bf8ad24a0a251c4a3165e160c2518b2f094f1f9c95f44a389465f6459c44a388aa1d4cbd78b2d0ae61c6c24884a71662128c49a92b911b2166459444a788aa5ebc596857309826214493892111b2473496a97030c4659b458a44a3aebe27a222ac4a316561154235cb3709462cac2538b3509aa24848e6846b097e2cba26ac4a7166a128c5958b3709aa4e0459844d588d62cbc2518b2b310a4ff4bbd8b2c897f4ccc59c857325aa35ca253c4a3165611542358b2f166e4ccc59c8573094e143c3af8b14894f128c595846b165e15448fc85551659128e2358b2f166e4ccc59c957b093f310c596446b8b122cdc234c7e50ad2485a22ad7af1659112628e85cc887f124c2bb864c884f2edcc028bac884b1b64c33441f8e3e14ea203c10b02c9100e8c08e01209d0fc6107828480a7014c817902d0b4a40ca1f2d58307b25b321eec59d191632342b88c6e86ff15440cb437186e600d2120c6d30b2e203c61b811d023e0a64120847d00d90d562ba9257291e4b52198c58306410c963a994d286430ebc20142d7858606fa0ecc13b03b10b5636695e2859b16ec2e385c50b990aee3f393ae855b15545664005842e0cca001c00300090aae0018524816b000c05a42a780060b52150c0030d45088600182208533000c251429380061c420aec00302b90a3600182aa81c3000c07042478006091a13dc0031a3909de001885a84db000c29040d980060362135c0030641024e001809284bf000c693405d8006017212cc0030cfd087e001827a8433000c69e41e98006251a0ecc00312a50746001867c8397000c3b341bf8006) (q (ReplayFast.packedGroup 6 0x448b881350062012c4088ede8097410c0188f590092282c0b88ffc8093004482180e501ba035c8b58e871dbe02a420d841d096d00460188011208618847ac819b1ff900c682180c322ee168c8ba85a722e216a48b583d70022167409d8f59025a12bc66a8ccb0e9a012c6fe8621024219547fe80310bc21e14b15884522f244bc411850d22c50046024915d002245ac06191772086013c8b885a701ca13041df8aca8023013c8b89043026a130406191770b4e01248ae83bf0a124c8c41d801122c610f46538ede8093030c8bb9043009e45c42d384c100920fcc032916b08361382032c13501ca4c02024d043009e45c409a80c322ee169c260804922d60f0c28493231076410c09a80c30a0a45da024c01122c60dcc143874f2086013c8b88135018645dc2d3843d1dbe012441b8ca68093030c07391772086013c8b885a71dbe035c008916309da130498f88c9293203142be8ffd04ba1ed40b9827709490046821804f22e204d406191770b4e039c26083970772142445a88b7112e4c4446e839922ba0044032916b00ce0124354826e80cf410c1f9841b015a3a1a024c06522d6130402791710772410c09a80c322ee169c28488b5112e0e641b788dd22ba0e7c45d80492c1a038c06e80d721fa3a1c0358ede8093079c317804901e645e4041955303e2428a032c4c1009e45c41dc9043026a030c8bb85a70a1222d444b839f0c0a23748ae88bb11560e5c91d8dfd01ca128c23781e70c5a1b8c8bc873d23cd013e821807f2086030c8bb804f22d616a4072806509c6458c26080672086030c8bb81710a0a3ff441c881f2c563d62033d0431dbe1c0441e8ca6809f145c09d80e72086030c033804f01c6037406b804b21fa3a1c76f890b064204dc035917908ee00fc225406780fe410a027c06509c6458c02784d909ca130482180c322ee37f403485a322ea12bc2588f5922ba33542c688dd1132225c44887ef0dfe079c03385e7299a428a034c4e322c6130409d904301b6064c8ba8837095e225c46e915c80cb138c8b1813b0982410c061917700ca01a41db83b522d6457425791750b46036a025c0dd00963a1a073c0c3257d036e82180c322ee064c41b883d263e23242bc85371ffa05cc0b891591dbe1c0406283bb04ce45e409b90fc81ab10f476f40c382fe05d47fe90431dbe0ae47ac4049a25e07cc02490a2815301ac04194ab088637f421b81a7214607c421e9163088245dc82180e301aa02a48ae80c30b3a059c09389691f91030e07680c322e10356041904301c611048bb8443045e1b8cbee80c322e20f8c6df912e8187169c1dc84c6815303a42208c050b9e03a4602806b0b8629340b4407f825a3d62035d4ab1bfa01aa025cdfd01ca038c06b916b21fa3b7c02594ab00d7091412685e48097035c76f80e522d610748ba85a3088245da024d12f03da07ec86b982522f1011607280d722d6110476f403f8d721d3c1c9959325fe0f842b69889085e49cc07883d90cce01b429684b68077105c2b494ee80734c444744017892e1112000c0171bda01240008d2f1a1e03e41fa882b000234bc4628d0e802f00fc00b8cef008a378c0008d2f1a1e176c2ec84411be6133c1d088a11066241200bc017199a00046978d0f01f200ec0258038808b005c66680011a5e343c07c803b007e012c21e8cef007303540488044802f00046978d0f01f2005c6ef803f07a2140465c841b01e202a466f829f10e21adc087807f103a37d444b80391bc60a1c0359550815302a400b8ddf095e37c401f8d0f000234bc2de8d691be6133cb328de301ae0572054c0011a5e53046874039877600e203fc03f002e377c0788d0f197221dc6c382e11b9204f40e5406b81e2106c1b995cd087610cc0d38616809300fc0008d2f0992132c6f984391bc500fe01d8de71ad203940008d2f007e37cc2d496411a1d00fe0248179007d012601f8de7000234bc6778d0f01f201240488ccd02c637c40008d2f01f235a46f380e50fd900fe6f380011a5e353407f803f19de0254024403f9ad200046978d4d1bce039428086730cf601ac41a803f0b5e1f2c99f8837119201fc6f1844d1be614dc2bd920b028d01fe6f38d690a021f2c41b88970bb617641db839a807f005c6ef803f00fe37b2035c8391ad200046978de701ca0bda01fc03f1ad1012606d80011a5e012c022c5dd0bb62f3a01fcde701ca16c468780012c8234ba00bc017068e35a40008d2f1a1e03e400b85db0bae00fc2ce960b00ca0e1201fcd0f007e379c1eb80011a5e01146e4813d19a61e546fc40459a1e005c0008d2f0bb6175c1c286ff297e53041e08de305e613046fa92391b3d00fe00b85db0bae0ef201cc5db0bb20e6a00bc88b104e000469796911a1d00060008ddf007e17742ed8d691a1e005c6f9817f02ea33bc6a6804901ae025407d87eb187d005e00b80390b3a35a465c85a90b4e379c6f68df907ae04ec665825b0241005e01c8d690002377c2ed85d90bae130408f80451be6169c6f695a5002d011668780011bbe14042eb817509d635346f180fb038d00e60228d4d02e233bc0008ddf007237b41df8d690a02146c4488839194d01160008ddf007237b41df8d691a1e146ca72962a807304ec01c8ce31a9a35a4687812101ee00046ef8501008a378c49e8cef087a221c6f340458a02) (ReplayFast.packedGroup 6 0x2adc0798239157a009415c8ab70aae10b45584239804a0ae455b82d505ae08e455a85570b962ac211cc23915662b0412d830912661fc435082e12a462aba170c37f00490b5616a8ac105af0ae43eb8ab685ab08e45598abf0eae1a84012855105722adc362825b061255e40a181c900fe065c55a88210aae188c97f8ab082872afc0a1825b84722acc15c8ab70aee03ca11cc02505722adcbf28ab50aae2ac42898551255500960128239017e2b0416a8abd05722adc55997a501e7485455a402585722adc01284751562117416a8abd2fca160c55a81d3157e197455d81d10662069c2e7402585aa2af420c80bf158203cc559875d05aa2af40128a9d05722adcbd29753156a31b42ad40f381e608e649987f105c103ce05f8ac1004a0ae455b82d5157a5f9455a81c515761d6c0d38a9d2ea6156c079851f04b5009616a8abd05722adc4a6895105ae2acc37082390b062aec0128449157d0b8616a97cf15790b5e16a8abd083202fc56082d5157a5e94b848ab48473115494283af0b0608e216acc43156a0ae455b847f0fce02fc56085690ba2160c55989f9069e2afa15cc0bf05aa2ad42b182d5156a0ae48fc8ab283bb0f843d4874f0d7200fc2fc81dc85ab2b042b9855505722acc24b859701ce2aec96a893325721fc455893fd007e072215ccac1188655ec55a41a7834e0b3415c89330fe2317404c807e857302fc56081a70fca2afc2ce8a9d2f3e0ae455741a7817e2b043508ab70aaa15cc9568141153a1b1cbe782d90a1e2484559875b239a2aec16a87bf2eca069c55741178eae13fc08b42b9956e0b3404c4235846a429202bc0e702b50156acb954d261d008e01180550b4e015a157c9a317c50a7e3588318851f165c14c4131825a04c48254281a312463c2d3905284ff084c4298a2b129509de0a8887884d718940e441d5982a1e84aae81d4819b1b1434986e8814b053406680a4800f5ba4003426791b2219cb3696df0c6d01ee19c807a8033006430c42658676004212dc34d06d20d9c1058312849b09244f141a180de06820d4c6310351091646d8a2e80431a84010422da5fe4ca203ac0751015089e3c9971c80ab0154813409f8e461c9404f421990de0bfa0dbc8531b32175c10a8335239e519c9be81b70dca0fecc0b41fb84de497c195875f176507ce57f81f184de2adcc038ac883db1a2cbf441e7823e1b8410c828f09c613b411380de839b0ab46758b64838f2dfc5c08573171504160e58ba1038e2f0c05f8bc7020a2edc2c284a68397072c05f8105178d072e5db8589176e072c90a8bac83972edc0e38bc30f8e2f1c2bb87e7270e5fcc5c941c7838e02fc5e341c7838e2e0cb4a8921239a04145db81cb175a5e945d08585039a2f140e9c51d032507360e38b830d4204145db9695124247340e58bad2f4a2e842c2895b163e0d4449492e103a223445e041cbafca072a0e3c1c7020a2eda0e3c1c712661fc48f892070391071e0a781c7067a47840e4833b23e224a442993e500222c7c166972d1295072e5d0855d242a2eda0e3c6c52b3a54e494387bb178a15bc5e0875d17425ebc5d68573176e07442778481039904160e38b83020a1b7c5d64105838e2e0c1a681c71706053c2aa857323c208a40e491f10676248408291cd17424b545e081d12ec9071e0e581c71725072e2b28bad0ae615542b681cb0392214419c9483163e04144908ba1239a074496a8bc08397517405d8b1f02d6050427c41c7a72e24848e692a10b3a310c5d684272af615cc2488ba125aa165c0738bc0838b160c19885cc826f04dc2ba94a2838718c469541b58b2e1aa20d4d5310bd5069e19e82288347249c49a91e2833756bc84982e3225106660a7816a83271f942e74167976a0c1c6474047808e100c2d085a32091057628c851500e5055e05487e306d50146028904b161e413a0a3c08d06c904de5ad8571169d049609285270aa21f842ea848d09160182092c5270aa21f84a74929e82331fa4008410f842a0cca083c341059e1d7c3a141058eba124c8ff89210f6219ac33793d682074b3c01f40fb875e0c8440740f7866e0042061c4cd082502a6054856d018502a63f182c3058202a407b82d7018a1e8207bc0890fc60b0c16080a9057a0acc0ef80c500121e842158651072a58cc01680330d125b5c11640f38b0a1122077c74f0f11019e3a7806681d300cc21240e786425592070c7b50385036e44a85b880e301c41fb40d590023b52061c2c30582030c062c52b0a5a01b2061c7e301525a942ff40ad830a03840c440a98fc60b0c030865b0a561cc43a680a906220b0425d8d09071a0af417a81b502f25cba054c2c308fa018203fc33b066e2aba035c33b156d01a619d8ab480cf0e44135978080cb0cec556404f820a569a025c7331159012661c82ae808b02ec12889ed2e760f4403b40318e6a1cfc2794011806245ac0088fc91eb2410c07288fc806300447e48f59024a00c47fe80452086059420e80a909ee3b7a022c169006300c40088fc91eb203e40929043008a5922018c03102c63a1c8bb80111f923d6407c81250092458c087843d103a32fc76f4049a08600447e48f5901f2133cae18829106e5292018d17700223f240249163099e00c2024d1751eb200447e490430b46590406b80d480633d6400894c11f9100460248f592086))))) (q (q (q (ReplayFast.packedGroup 6 0x2a62050c33b014101ee13781cd03e62e044288bbe80c70acc19a80a90dc601ec149814306ce1c2c25581ef26520c9c051819501ca20f4455846f078a018a1aac989009107be13780bf052a3e740d881cd03de07ca149c33500f6050c1b184ab0021050e16186d30b121f9c2e6872f033a0d9a03dc33500f60aac0a1407b866a02a405f826f039a02a405f81f3042609bc357835d06c20cf416186d3052a0d54a4d8293007e02241e58305137a108c2a8856f02f651b40b28c07177e029c03d435583e609bc6f284ab2d610cd623f84ab0e1e0042190c473256d0c7636c8b7486332a549cb42ff863a24cc19b872125b647ba166c7a92dae1ccc39d868106cd00b613e802d15be0b346218af2859b09f455582cd280100b613e8aab052a15b42b28af3005a0b3649091cd004a4a4413fc0bf162500b635095232f9e2b442aa834d04de0da41b2846d005a56542fd814f2dae066494787332ff202f41c1809284fb1b8c05f82650432026405f8b3304ea1b1413e8015171109f613a80bf166612d4ac04275817e2ccc352823d96f25a2460d4219859a1fa20d9c33b0073084c363829b0d4a47c4b59892927da08f4429924711de1c743ad81b3129609d44f986ed04fe5a0401c8c3a840702fc638820317de18345d34203840602fc6384203974e080c9038ae884071abc19d874927ca2d320e2c7f109b906b63118e5e833f47c457641258ab215545c740fb839e0c1c16491f10e6e249ca60821881970f7c2ab861504f9023e31284d724ca4e5a02bc05716f501d605b80ca80af02fc5f1875f00ae0cd405f8be300ae1b140478bdb0ebe01d40ad862501f613042c18513024a154400b4125a7fa37bc4949619288901d602b86e3011e03ec2c1946b250a07141ec820327c615a4240807481f71b4418c80bf17c6015c0478bdb0ebe124cbd2854f1269015e02b8c4317ad015e02b86d1017e2f8c5ef957b315a2f642a8988c80af04945f08bdf011e2f6c05f8be30b2e5ebc5eb805717b211fc3f381ad0c4603ea02bc75f0aaa1c6c4b5849100ad03ee0928be117be023c5ed80bf17c603eca35815b12d6154417f981517b103ee2cb80bf17c62f7c07d82b30e1a067c1568bd9160a0a2c190815a81f7165c49f8355055a2c140ad864b01f60fc41b6435586a203440e886fc824b2f7c05f8be3024a4a4415681cb81521f8c1a880d10e0e19244b64125811e2f6c49987f127fa15440928bd9310a15345eb408f811e2f840e58bdf0da60d3e05486fa8397023c5f080bf17c61d7c0e5833597b20d2c19a8bd6869715cc2aa850e866b0cd41a3d7af0da10cd65ec80bf17c60b64198c5510a99072e44981cb0da2124c18cd21517ad0c4e3f289ae85ff154405f8be306aa155436891f917ad02d61a886ee811f02fc5f1875f060e023c5ec831315860c645ef86c505fe1eec674887b126a1a7c43786d10dea485426284c917ae519405a85891c790bfe05f8be3068a0bfa18cc3131586023c2e98bd88627023c5ec91f10676249c490886711b2473431b966d0362188c1898f9d17bd0c4e31180bf17c61d7ca6e92bb08b21a7c2b7924f0da247d4bd28bd6811f023c56191f10676249c43388d90c6e59b426981b10c4613fc7ce86d10d3e2f7a047c08f17be0c4c49a88d92cda134c34f84ff0da1023e05f8be3062624d443788d909a613fc368975f02b6023c17f4313817e2f8c94882ffa8ba0ab20ebc74f04cd072e0e5849f17c5072e293874d0dc61f940e586d1092e4db43b5889314aa623a0e5c75d242a2f5cbd2893516f6149c3f285690baa173c2a7943708722f6c9f4815a81b702340eb81e6816b5e9449a88d90d8a1a842bb966b09261d4c16682ff00fe2dec06d80b503950bfe24985772f4a24d44999275059a519433c91df0a850ba624d827b84f64aa4b7e40fd9836306407e8b8a85c30044170833b15e90b869038011066e2ff2157c0a70e5106a611496ef251e0cb4347822b05a6270a078c0f107ae01820a1c7e731cd03f635086e301fa15442b681010ad2158cbe78be3180e2ff44948927055e0f7c45288d9080a134cb5b837d09f632c460740fd81fa06a45f18143124e0b820a1c3070592050c43388d905d259b4b5b81b10c46093c60741a9860e0b2407e81430d421d6405d853f08020df40d440fd8eb20c1c07e84fb09a624543f88c5d266e0b8ca998c0f08022f8c170d3972802301c90a8bfc81fb1a843ac8307096e0df407e8be3072606a60d48c0e81fb0b8462e972b01f90b863ac830705c654cc607874f093212e45fe849105af477c50940fd896e0df4350875913fa317431b8929124e24841ad81f5114a2364950863109a6303c3a7849917fa0f7c2ab96ad01fa118cb1142d587b604f403642b9857241dc8df82d50ee613040ca883b2646141a15bc32f011a07b4144804f056d0b567f282b9237e0b548c6817302fa41dc8008ef701ae04d4a7142d5867a46fc15c84c120ee04d40ca883b264614241e183c7077246d48e391a510860da215cc5971c1d096e9fe97cf18c508e637c8705034907e63068be683d73c4c7a885b11e9d069e7ad8f5f0b4e3c520cdc1f903d643720a1c73715a503ce0cd8c2a804b0ae455b80f30fce2af435087df1582096c3f28abf0d8a59ac0a181c9004a154403f8197156a155c0d38ab1069656543bf40f38572) (ReplayFast.packedGroup 6 0x7bc0394041801a00ac15e82b3015205c40bc880f087a0ea4236806680571f74b554029815200a415580ab00563344020817502e2114a020c029055602a40158cd101560af40b481650ada0b34b7a809d309100ae0158259013100ae01480ab0136003416080a900560aac27d82bd0566010430180630aa212bc3ce932906aa01ec00680a905660af499480490ab62ccc16483071a820cec17797d5072a303a03dc2bd2652003415980a90092156c599832701460c1c19d973080c70af403180a9058200a43018094808302bc014809b001a0b04054802b05560af4159860300f601fc0128095095e158c166879d028205e4994810509fa010448681c6812b00a404d82bd058600344c7822d012902be014800d058202a401582ab057a0acc16181850c0601ec03f80af02c60f9cc449329012902be05482c10052180c097809b057a05bc257879d265201047898e531b363a52055c00d051a562a04dc2c10586003416a870b06cd0106a5f8d5280571f743b64029817e02ac12c802900e602ac080856d057a0acc006804102c652acb7a809d030a00ac09c8c510da60d9cac584a90e1608e4c24809b0e6a58ba020c07302460af415982c1058600340b280412b161c3c1428335015e0a04075843920a63d847e88cbd0432190a057c2650ab5010615e80af02ea05e4031813f06c60102057c2bd056602a4006806780c6014e4cb805101424cdc0a1807f068a0ab2014c0ab011202bc38786f90e0a014c0148ce302c900a6080856d057a0b0416194ab2dea00ac014809b1a12091a029c0af0156158c2b480670e1e0d8c15e800d0312053c031899700a64cdc07082df0381019e057870b0e1e0d8c15e80890586019c99483b30156158c2b685690aa20acc054800d0ade09641bf839b028203040509337028601fc3e18759055a015c1a28d5881830c341f381791a9607ac69d8c4f0966208c40f92c510724ffc61940af81520034319836681570af4161800d131e53a4b4782bb00b90256ac58327014616bc0794091890e056a006c00d02e602bc048824902c9024600680af012a04ec0558091024102ae00680af040a02540ec817d09c6327a04ac00d03020d842e78173069a02bc00884ab051605940958200812300bc7df400d821202bc0608249055208bc1b080951a4a0d7406e8cbd001a39c40d58eb6801b092411782f7106e003472494ed05e6060a006c839262220dc41480ab001a02444a794f701a9037605780c1049202541b0801101ca03fc06e82df1cb503fe1b080af018209240728d470486092c6bf85e520d103960bb8109015e030412482a9045e02541b0835d024e03947388fed01fe57ac984894e824f049c73389eb030753dc73d412785ee20e49888837105202acaf6800d129e0bcca7b8ff2821302bc0608249045e0d8404a8d251f22399406e819110724c4405595ed01223dfc0bb8eac818302541b080c102120042060c35106c202540578011024e0bcca7b80c0824f0d840088115869a01fa084c2df1e15039664a885481af1b8c4f140af812a0d8405782610021030616f8f3a815f0b74008409586ba0d8481b809502ee05cc76a877d01ae3eda04ac36106ba40dc7fd80af1f6e05f476a809512c20302057c35d06c23fec81b8127015e060c27b8ed4815f0d841ae9037024e04447fd823306a20d3411d8e831bb245440c38109015e20dc4148cc90982133c89c843d089e111c8a1850b0b52018c4f180e50be502be1ae836104763a0c6ec9037032a14142d19143229e107405782548213454481b8127229204542d384c90211035e06b81911072207cb488f4a84770d741b080a7047609340b2423b86c20d7481b89611b3508ce1ae8361206e0d4400880a904663a0c06e823b12c2064211dd0371d06037441b8839263e4c441d7822f04762a9c4ee9097040a29e4b288ed4875f57ac0558ffb012209360bb8ed4846702a41b0835d06a200441268232832716240c9424d840a09321d0c33b15c908669d9917a81d705e4075819d0501051637187e880b71b8c10c405980b2016c2a58144873f57f4c24439d869a1f8c0548368834b06942564259829e0d34903825907370614166c56d2e5d09660a7834d2dae1cec1688259251e08ac1cd86990e661ea4166868106ca05942b682388737037c25784a0851f35043d540cf8da6033c1474399963255ec663439585660ab4366856f0152237c3dc89330fe20af437882bd00c66224c618056871b2b240b68bfe870b1b4c23e872f05150dfe0f9826f0566019c4c4807b2652379418397c2865f0cdc562426d84da180a171cf7905c642ea13ac6df191e555c1378555029e0cbcb6b834d240e54545bc8bd30e764a3c12c8b130676510410886af000224a449380e9196a374c0f281cf286e23dc29c8ff083431f9c0a986a106fe306cb4a8337125206845bc8275042e1b1c58994a9242a00046269875191d06860d0945d162506861bf8c1b0fce054cb4a8921241e0cdc16595411b6e0cf4bf840b18ad202dc05881a086ff1f9c0a9814f065e09f49038b1286e70ce46db405f89aa017a1b7c49307be1c4a149c29315b10d6e49684dc85272b5c2ab8aec83df11f4c414093afd6024a095c165083a05a2020c04102563c8c73894d71d6d04ae020812b1a76592c42f4143a66e601c03f40e58b12)) (q (ReplayFast.packedGroup 6 0x34cc002412787020012091c1330009048637194ee823f0afc002411da6a60012088cf350009042e0ef80048213194400241078c92001207fc7e3000903ce384800481d71c0c00240e78da60012072c6b700090376359800481ab1b8c16240cf8dc6123a064c4830009031e23e8004818311dc00240af88fe0012055c7e7000902a637186be81471c54002409f8e32001204ec555065501960a7806504b205a2032d6d70e660b1c39d86df2aae019204dd28f2dae15a41944065829e0d34947868708da47a411480bf000a01941a6814f0452055404d851701bd01960328b65163a2a943628a910d421d7c9bd4065826e4b8c4fd806516b62a8c5a286c5067623ea032c0650aaa143c16c809c80cb2c9c0328b4f031e317204ec75f1631026e05f87e9013347841b397f92e260da204ac3150285006639d8018810b1c7404f40758b3a021200bc7e5002d01ce2b3866c80cf15a41ba40638b0a074a024c20f05a901062ab8484807704b4b24401b8e9a0fba00bc51d0541001600b95570009005e002801b0b0a144c2b4866d002d006e0208153000a00ec024806318322fb446f8589092615dc8fb8057003611d400385d70b9a1b3427d935d126a22c446c9325170e0bb49604063800a00ec024806318de124c03383f32952025458885d70672002c493863917a1019e0248493007600142b482d71895018e0208153300e2e940208153300e018c02491f709b5018e00294a9000e214401240418056001201dd869000b0014c2c8062800b018c00281530fd200ec020806701ee3062033c063000a054c01d80410fd2053c90c82651621010624b8049008247c4a0080730aaa15ccc4287af0f5650cc19b80670282486400d407395f620b461a4041924247340208ddd1776053c948803f16c20d5cb6881ff24b90106024857325aa2a1401fc59701cd00ee0a9875328722f42002c0630a2e1d3471680630092001401f803b0cd619bc35686a700e602542aa857300360cdc3d781c5124224cc950841f0f7100ee28b874d1802188c01f837d009200ec6508c190aaa548c19b8def1252025445296ad08ba026a01dc03f007605040208c030c1a2eea020c0490aaa15cc956403b8a2e00fc24b80490076300c4ad984316c100160318005007f00fc02093e516ed010601f8159008201d49f28b6080eb01242aa85730f5624848e692d506562a1419e81a8807f05641be80410f521cf416885170e9a125c024803f194215543d589291b324864588834d239e4a3c236868d195900fe366803f17761d7c1a293ed0676486457d404182b24864033403f809200ee2b985550f5624848e692d506162a12002c063000a06d200dcc0b007e015a002c06306220c3c04c80491a1200ec29e835f06c6006c143856d01720ddc2a4804100ce55fc0a080050aaa455c87b82371d0900165b080051805006e031803b0a7a0d8c1af830f0622342404c85170e9a1dac3b98497007e006c03a804100ce02745b08ca110b2300a04ec0630a2e026e2cb89968037012429a8439087a0c2c0c581e3029a037ca878041048a006c5bb846b020e2c8a01dc3c9072e02641be85170e9a125c31187930b2e0c2c52a8923150a00fc2fb81110136154404e828b08ba4f4c01d80a312521ebc12880408147012445292e12d5a2174625409d80e62d845dd82db1805026e0248e0f1b960ae204cc5170e9a125c1878099016a0c441b182b103d214f204cc35106220c3c3b5809918aa267464084f507aa0ada04cc6db06a20e9c684808d0192031c21481ed075a042c08f818480cf019c6a04063817e018a04acc4b007e32b2031c063009214d41ee8555012a31bc04c8c4b007e15b4656988512424a848ef95b881334e1c024409580c6012429a83dd0aaa62b404a8b8525721ee43668b4b174a4f949758bec812b01240318555315a14d41ee86d1007e096c49092a124da01ee0a0982280c7012462d849300c630d42ab80bf194215dcbb0934e80c702fc62d8049194215dc031882d15f6053c01f8c930ada0d349f296d707122d843998bbb068a3714a304063994215b4601816f177602ec0b08afa8093310c02486ad0d4e0252024c07b18ee027405f83dd0092054c64684bd00c64f94bc18b5680f7485404c8bf9066e485404d8049013212f45fc888106a62d5c10b833d24aa4b94496807a813348549658c8d062a018c04c404998860124031833717f101269998c8d009202665fc93e516ae0d3404d91e115e21abc3a4404980924ccc6468099005631da024c315013634fc19f80488133026c167809d18a61d94bbf8098813b5ebc0548af1013a0d340518c8d01360cec0a793e52b2a06a45ab81e526fe3212054d2070139028e15a809db0b25ebc5fc97af191a183404dcc43176101ee9ba87ad18fe1ab403d4099a6ea630c04acc7f00f700fc61640738d4e0bc401f8c9280cf00fca1840638676481c578405386da00341b3404996ae4884646403fa3e64bfc10483930d720f842b6803f08024e9421793e70db22bdc39f841080830cdc567402b8a4e064a014c041001a00a40158073023a5e4a015c04100520034bc98049005202a400689c5023e05fc319958b00565654067402b801a02a4319958b011200a4015815d057a0acc161805306fd0126020800d150e00a2020c02902ba0034020859712ca) (q (ReplayFast.packedGroup 6 0x17a02cc45d08ea33e42ab801680af019415640338bae55b416488d510ca00cc3cd404f8d420c24b358202808b15b400bc0bf008a015c07b86a1009e005c19e835102a9013e037801702d6013c0228057002e016410b945d168501660228057066e03dc16586a12fb6517402280171ba9013e037804500ae005c19b80f702320044b4a892910a60b2c3508ae1042a0dcc0a0805902ca029ca55823f0316061414a836503da013c3078cfa80b3005c5a197071295011603780f7002e053c9f29207069a5454022806515c24a3c02c86c705360cecb598687295e04640d68c4081ef005c03780f700ae00f4903834d008a2b84116833b22ad03de00b80f701fe2e6c0ae80e50306310435382e516860d440994183802e2e6c626833700de1d3c13389270f5e05ae2a8854d2675057600b8b9b0abe2b8419b8a23189a1eb449382eb03ae3102037c06f015715a4055815c80df555c02b806f066e1f94008406fb0d2005c62686a12aae015c5cd8569066e5a54177830705ca249c27d8b4310ce23641a886372d6e5c2c0d88c41188e15ac95494e90e9e1634b7e806f029b0534b6a4155ad122d0a038c0e703d5005e03880170f52053c903834d02aa4a3c11486870d1e1a6411681a502d501c60c380172aae01c40c18017007a481c4af953912661fc4147833b052501c600b856f0326053c3d493e52dae481c1a68dd12a2a1ccc39d82d302aa4a3c0c580f100e21a3c0f482988327555c00b41878dbe005a0c1c017024b053c3a79207069a5454236868d251d047e4338252819f00a407381ab023e08140f2806103a5005e02b860d019e015c19b80171722060c0928b8f0f5e5c84c56857312422c5c36891cd03a24b545ca4183802e2e440c18575068d060e0a8833705fe0c7c19e9787162d005e00b9215171d005e3da8017067a2a0c58b817fadaa51741204017866e0bfc95a85770ea61d6c3688b99002e2e520a3c75309fe157449a88d90ef60c0c02941358f320d7c3cf410981ba0424107411393ce2c644288b7c820f169c70240f9a39a24ec94882ac81af044c63d40a38052028a069cbf117520cfc5a7403d807a026e0a7822d02d101661a48fbf06c900f619e9595017e4f940a791e9065a0b4c36f8065251e08ac01a868f0d0e084439d82c70e66026c01e829518a23efc02c80d3041a035c0b240d38c3617f406983452d660412069c6a10d8e5acc1418c83020a32a419d91f1039e1d8c7f88929303a249a02cc6c7004a0d1457a8aff0aaa52bc0748623161a17f4135403d867a565405f93e5029e47a419682d300ca4a3c115868f0d0e1cec399809b06d20d940a2830f06220d2471187930f2a17f430d803d004a07241a28aff161a0a9c0478ae0807b0cf4196928f2b2a0d24032822b05a600d434c8747062a0a6c19d901f21ea3fd484290fb00b204d401e81f5078e508496390f301a60dec03640f18caa1a04078409b867a053c04d40f183260d92019c30303a900be1d29598803300cc01783b100325bf2076c1070486060a071c0e30d422ccc11e8c9129ba4bbc30680a117f660bc2ab826f2952015a071c6a117a62e244ad8b2481c31c9c03c8a13019f0b2c02b40cd8c8a0612027c4e702fe07b4144804f0cbd03063a98759171502be24e941c81074f9403240458aa2065c99d403b86a2051a018c0bf028900b61a8834d015e02fc1af8303067a0044016847b090211d42e7921500c213ecc39833700ae0ab407e86c719d2080c8fb8bfa805b0d7c19e80af069a0d44008800d010602fc22e803b0c665fe406780312a0204f4301863b040e4bfc2b6804513f600b499b80cd012a1a7a018c011001a020c05f80310ada0172018c3e1069a4e741a880bf067a00c4278843d08760ea40c381410296053401a81e1005a4cdc08a87c309561d64a16403b817e4eac01d825f061e004422e84fb2a021e143c783d701da03c4491816f0aa212bc06093370956038452f40c188ca119c1288d9508b500ee9d5825f1246004404180bf00ba154401d83370ca6015a057c35f067a030406380af01ce032405f800d069a0d449d5806101060044071822301f2540430181e5040e4cdc3e1857305c5088e707950103ca028499b87c3012a15cc02b85532389038e11180e281f301842a8803b01c709bc0e685ab23d62e044188c068077091c01d80e32982335c79140e38aea15c4170403b9ef241e407c80e30075091e7c88fe90b4e3f8203ec10900f909161be8d1a83af03740eb42438872027a120c14106e6009211dc45d0a8d08660d88218832b00a40ca4239818211d40a242378d5a1d8204cc6e3013100161cf800484670e14002422d84b20012114c39d000900a6014800481fb1b8c07e42199f3a00120e5c1cb0009015602a8004841f4c54002415782ae001208cc6e3023108161f28004840309040024003800600120ffc4e9000907be17a800483d70d3c00241e98dc6339a0f2d5830009078e151800483bf0a5c002407d80fa00120eccdff0009074e7128004838f240c00241c1927e00120dfcd8f000906aeb6580048353357400241959aaa0012076c6e301d9064e3718aa6832306fc00241838d9e00120bcc6e3195505d6c44800482c72fac0024161aebe00120aed81500090566ba5800482a75f040024143a54e001209dd6cd000904ceb5d8004825b) (ReplayFast.packedGroup 6 0x33c1c6401580720052021c039039600d613780390032002c2f3803501060ab41a88133159212ac8f8892710ce10545c0403584de01ac05f825d00ce02fc00c8c070d9a1d4c00586a7006a21a49f6893309561fc4021406b813600e603580bf003200e460386c51886002c56484ab23e21cb44948927124209bc5c08a651b32219c8e6874d0ebe5164a3387b90606188c40d8d0080d702fc00c8039180e310c416809080734f9403280392d66002a01cc0bf00724f94032920700162bfc0128af90c4a2c1201cd6d70e760d3423693e501d100d605f8c4300322fcc5d58c7b007a00d4ac089330fe2481c0cf4035817e00d46218c7b00322fcc9f28b510d9a2eac3af803d00161a9c0a197b115d900d6621801917e6481c05f8017188631ec00c8bf327ca2d44366800b02da2bb200cc0bf1886006401a860d18f500d601a882d017e00d400580390d4e0064621933b05b651745b24043905a500400b4035817e00e457f80bf0072006401a87650ec6317c64e8497007d00d619c8215001600641678043017e310c01c806b26760ce40058019059e175c19e8067006a317c249818a806b029437080d13086165c24a814b125e2594190803500da0234622406b817e00e419c800b00320b3c2eb893108a2249c4908067264a483c24996c93136317a01cc60d0033002c35383370072006442c8b1c80330064a2e8024803326fc00c4039817e2efa00cc00b0d4e02ca00ac02901fe0442005c0bf002a09bc0058de5192e00f49f2920716ba07243668324801702fc00a826f0016006401c8c0700e201aa061c2c9060e1d64433886f0c6e0b9c17e81b905f501c605f8401002e1ab419b8bbf2f5e035c99d823705b6249c08f8b6480d702fc00c8039180e0cdc13781f3023202fc19b8bbf0e9e037403591f0807302fc00c800b27ca481c36f8b6515fe00e463d811903ba005c11b8929053e058464e4019817e09bc0058019062a601c19b82cb296a060c0e687ad124e219c12981f331360dca00cc0bf00161d3c137801900e22e0406180170d72100413398d103e5030e5c0874f23ae249c46c82672cda1a7c06e407184de1d4c005874f007a4f94ba780dd03ba005c35691d727da249c366826716390066005826f024a02fc5c084ab0802005cbd78c17106251740e6400b817e049400584ab066e10046038be7002e47dc6218bf28017049400c80dd0e9e09bc03880c31702099c493800b23ae064c0f840c3817e601c5cf81751886005c8fb80d680e302fc1378125177e301c00c80dd0e9e310c06b8175002e08dc035c267124d00e605f978c803302fc00c8039240e5e3408c4039817e301c19b8118803302fc0a2826f024a046405f84ab066e2e045f3830700722fcc2b18019067a50ec4c44019817e1b1467484fb00b900560af8015240e01c400c80150ee601acbd786a101de0244306895b28ba2c72048c0bf1702305c34292ee80d7006403581f9173d01ae05f8071003200543ae803928ba019c035974f03560cdc5f9406b817e00643ae801500e2019c18e974f066e05540488b80807347dc0c94019817e00545df801918be00e463d8493240e301c19b80010c72517443f806728c62d9201cc0bf0f4e2efc00a807107d62ef45b283f90dbe301a00cc019002a1aec0389769017e2efc603977b017e1a8416d821b16c9006605f8bbf002a1aec03886a10ee631ec035882d002e0f7c9038c07066e0b6c3d98b651252509c452840b2c1d005605f80710d421dcc00c801515fe0cec01c93e516ca000436382132ed231ec0359441125261d40778016807302fc00a8aff00e2301c01c954125ca0872035c0bf01de4cea01cc0bf002a301c57f801900e21a844c4989b021d005605f801500321dac03886a10ee61d7c362803909565374abc833d131215bcbf780d112ca06d451c83a301be02341914039802a00640388773007a560449987f123e25f3c2a8819701de0a4a00ac0bf003201c43b98bbf004a01ac00a803d27ca00e458e4015817e01c45df86c514ca2e0400a83733136262200cc0bf00e200645df802500d62e7c3ae80c310825d3c18a82cb06e615dc19e898902825e1c5d5401980e200643af81ad07421834ba7803d17cd06b60388019035a0b243068ac9007a4bbc2a8819715da0a4c21f92cf15f106b603886c50ebe2c1c061c0bf0d8a1a8419d974f2af20cf401e89892f12340200cc0bf15fe0b2419d80c30ed2191c9f483a52c5a0eac36c95972e36493c0d28277017e301c00b8c5f18f64ceca1a84510ade0cf44c480d12fde006404b40c3817e317c3b282c915fe01c464e81ad180e00f49f28b6511f2073c42b886f11c650dc0618300835b02fc0388c9d15fe040c05f82150d860b2462f86a1002e0dbc63d81ab286e249c198893083571244bdc415f820a06ac07f81ad02be033c0e4415f817e325c0af822917fd06b605f81050356325c0d6860d17fd06b62a880ff0052065c0888c72835702fc0d58c9725de5374306855106762ffc0e4882d032e31ca0d5c0bf192e00f41a08bfe834b0d340a789d48327100400b400382a21644001418ba84a4dd20c3cbfb13ea2f920c1c6ad0d4e1abc00b8105080200920b5c3070eb2073caad415d905a005a0aac337055903de19d832e80df48545fd4067807a262202fc38f23e64bfc1c9820900ce)))) (q (q (ReplayFast.packedGroup 6 0x1062aa8419013900760a5811b031211340c2400f803a01040078081010e0294a2e835100021d342b680c505d1003e0008041010e022400e96e9001615cca2e800f020627ea007c021016a0a5454480d106a2003c22e87c5245a4834a7e856d1525010600e80212dd20344020808d08e61f141e6804d8ada0172020c3510002010404583a50ddd010600e803100020184ba44031817211e4b82402181a21b841a8859712ca0634497832101b601b200ec001002e0084031801c8043005c003801d801615cc086400781a20d4400087e50b12173c298891e800301040189557009e000407e8007003a3174a0080952852005a00ec0410062555c0dc80fd00020d440bf8921241e24a49708007008200c4aab80fd00020d44027945d0b125ba4bf388d10356005c0a08a1301965b24248806b08aa019a003c0410062555c2b480fd00020d4490a804f0d4202cc0b39523066e0bbc49384fb10ce236431b96b72cda5c2c0d880190c46035c8f98fa90c024aa41c880af2dfa053410f40018082013c35080070c460134000818b003a548a000c0410062555c0dc804d000e188c2c486a10d8e085c037819f05f2008457e800108ba12fa037c3f90099016605982e501d1013601880412aae03f2003c0310082555c07e80310b12010490a804f0d42013402c80e90ad2001c00b952305de24a427d88a50b9a08ec25b405987f20136020804f0d42062c10b804d28d605b40a483332d1218a4363831718ba33c4494826329790136020818b042e1a8419996890003010408f8317063631740208031242a02cc249804f0eae249c0009324808300c4aab804f00b224848e6959d00de188c314804d2f4a010403c8057300e01cc58c407986864a44c3f815a80e718a4311869f28d6601cbcf8b2080830134027805912424734ace833d0d8a00c4a2e96e92fce005c0a080410ad208444de87d2809b00c42b48031242a013c03786312aae1a4402c8921239a567419e8079009a2dfc0bf8cc6809b1d3c026804f00b224848e697a70ade567419e892711b2219c0189557091203e4bf784d30c6e13ec0d8827a809b013c03786310c4600c4aab92150f860134348406f809e016449091cd2f4e15bc49388d9125223bc3a986c500621a842b4972680b3317419b804f2f9e31743a980312aae485402c80170aae1f0ca2e858900ae01bc22e83ff0b9a13eca7f807280df013c62e80312aae5f3c02c80170aae48543e1945d00ae01bc039cbf5009a188cb5a8b7e809b1d3c0de950f01620132037c6c50c625b042f6891b05ba10d202cc059009e5f3c0f5855118ba1d4c0189557242a1a842c484752dd2173402b87c309f601cc34180f70aee003cc458a1c80b3013cbe781eb0aa231740189557242a11742c485cd09f61f0c039868301ee15dcc45930a8063013c005803100b2014c181806f06a20da414a809912aa024c27d80e281331b14350891b122a244c47787f1239a1bb4be785a12f4d01be027803100b2014c18186c5013201bc1b4833d2b3a33a449984fb0fe201742a897ce80df013c018805900a60c0c04c800b028e1d4c362806f0d420a5410581c32aaa188c07184fb052206744aa80d507a62454c2687f12a462fa2071c04f00b21d4c362803100161a8402e85512f9e143c494856f11de4964145409980b200c4005804f00a6024c48a89130fe24734be7959d2f4e154419e856f1a2e0da41468e0e8127046402c804f086a013c018806f066e1a7a02cc03100b201be9f2834d0131016602c80fc80b707ac00b404f809e075c0a1833700b60684008405b809e075c02c8142809f1a84027805b12b60b2c3068b2506a205fa02dc04f00b30cdc08c404f80b601bc027801700b2028408c405b80de013c00b805915a25ba413e4059a7ca0d340a796d72b2a11b494785fb01321ccc018805b0706024a027c04f27ca0d34aab80310131013e03786c50142317449091cd00b22fec9d597af0ade013a02cc06f0142317449488a512422b443628a0f021a15cc101856f00164fe425f815b08ba08c402c406f80de481c35087ab1242473407181f1002e1594a14897103f507c603780e300160b6410180310d421eac49488ef240e1b14aa1983f0c460a54a35836902b60cf492d40e380de481c90a8bfb315a080c2c2945d27f2038a037d20703d6005c2ac855700de002a0f5c0bb081907a634e8f5529823f12060c02901fe027ca808956817f02fc06041e1817e08f2069c0bf01a5038e05f80e282f302fc0bc40fd817e03f20eec0bf0471046605f811880b702fc02d41a1817e06820ebc0bf04e9025605f809482cf02fc0b34137817e04da03ac0bf00e9052605f814883ab02fc65741d3817e26c202ec0bf00b9073605f8b32839702fc2ad41b9817e1f3a0d6c0bf151d040605f8100835702fc99b419f817e130a0cbc0bf15a5064e05f8bd2831702fc593416d817e2f320b0c0bf16e5057e05f89a882ab02fc5f84145817e2d3a0a1c0bf183504ce05f8c8e823f02fc5d4410f817e2e2a077c0bf17f903a605f8b5a81bf02fc62b40d7817e3222059c0bf1769024605f8aac80e302fc57a406b817e2baa033c0bf1619010e05f8c0e807302fc6324035817e2db200cc0bf1905005605f8ca8801700e401a8229017e00e401a80ff0032002c2f38c0700860ab43668015002e) (q (ReplayFast.packedGroup 6 0x5d4c5aa4009801200340078921239a03e49488082801f000400598c3002e1ebc02d81750de100360008029002900260008029001a24848e68015001100360c187ac8013000400280ff001602745d988691635001e0a0815100e20dcc0774005800a014c31980010012014c01483690222005c356800b0ab2001c22e801100ba158c0078351001a00b49ca817b1252248445291cd02ca029c20487290cea074c1fe8020802300040148369069a0004bd78053000e00a41b4800d0b2e00b2006c00100a6001c064802906d20cf4088801701ce002c1f881e5002206ac4a187c2800f0004004802906d2002c145938d000200a4073856f0276044400b86ad001615640078006801300040298029000a002404f97f9009100260008029000a06fc029813d0a660da408880c904da054c00480bd0002039c2cb8c3719a200b2004c16502e605ec0164007867a0454a4281aa800b00040038005005206fc005805300120302003c005000e1e1402940078002001c002852d005200340e08190801b00040028029037e027c9c9800981920182003c001000a145c01481bf0e9a042c00780ed000e10e41bc8781013d001e002856d0002033c01481bf06d2014c182950100c203240f74005801600140008029038208cc0918061027e055c3d0800902fa01f2002c013020215b43a6800d0032001c000802903b2027c073800f02160a1c53a80050f060daa00cc0010192031c0918061027e06040ab4013801a000401481110035003e0008029069a0da2006c00100520422003c4bb020212da000c0130032007401786c70056002c2aa828f125223bc00081c905360cecc1f80170ada001c01e800c800f003c00c801d0056002c2aa80010d42001c02140018062004c007802f00320074015800b2d661554147892925c2001c00087a9004a0b24b3b818f00ce01ac36c81fd0e7900c6007802b0016004c01796b300321554350819705b60092017c00f0032007400380130d4200040488035005e002c3f285690082149c0c58145092600ca017c00f0026001c048801d006a057c00c8555051e0bac02b401d824a004c00781ab000e00bc0cb810f03aa0ab400e815b006224a462e4031839e176410986c700321a84429924730ea09cc11f401d84261b1c00c86a10002191c96780170aae08dc4948921114a214cc3a92a108be1c8c0d8934f003a15bc234800a805f000400c802f0aaa155c005805f002d00be00786a1000e06e400981ab00021ecc4948921114a483c018802f00c61da432383130002191c009800b003a565c3c640318122072cc29402f8d86176400c86a100020854c3a8103002d003687b800d22ad0076000874b003259fc1128245002d006662180070026003c07480712d66006400780b3002601c400380e90d4247c40108929007a069492388f901ad00561a880d10b2e01bc0c640078076001c01d93e50026003c0d586a10002002c00880150c461e4c3c8974900ba0a542a887b1125223bc2688044802b4f94009800f0356002c008835100761a84000802f002e156423087b112522294018829519f219d436086c3080a0df424d82250152007400a815b036e019a00ec00b002e11841a880010ed25c741d2962d0242023413c81db1bd6007407a403186a20d94039805d0202000418783510dc2034405a804f03da089c143804b0cbd00be1a8800101a201341b280312eba0c8c0178060809b00ec02680d9000100ee9f28013001e06ac000801100762804187836303a202d201dc07927ca004c00781ab002200043c9803b079e06d2027c28911a6565c72f4013a8ba0194903804f00b21a840078043006e000451386bb00261d343b5960f071601e403b806d016e095c34b8407044101e600083110795010e082804305b600d2032c15d0056002c02c808f00ca01e4903804f000251742cb827100c501e6363800f28ba0512032c02b0016023c903804f00b21a8400783190c465174031946b006d018e350800f02b6058416d816c806f05540a280d3006d016602c804f80b6013a02cd45d0d421eac49091cd2542481c015800b18861a84007882d002e4e8402c817880430164077400f809e019402d8c430042003c16c8079007a018c5f24079809e019402d82d91886008400792ef1739016e2ac805a80cb310c010804f0b3a003c000807900ca1574499874d0fe201fc56387a927ca0d340a796d72b2a17ec23697cf0e760a4c0788387015901fe0278065096a1572032c0791886008400780010ee62f9457193e5007a06cc03240798042310c00786a1009e0c543e186c511f6018e3068b9c8043013c010833d00c6560449b88ef00021dac3a68517092e04d43119543290e005a031d7af00420d341a886a1001e2c6c4ad8b7e80435ebc010800f00c600f46638b7f068a015a031d7af092e000428b800f00c654e4ac092870ade11c2031c063009e005c2ac841880e718ac000406380021d3428b8497290d00860318021002d018e027855908c2165c06894b700c601be19181e680c751749f297af001e1b1414a87c319f1013e015800a8083018c000400f801e00ac005804f00e6165c0208573021a005c2aa803d00de20b4012807f022501ce0058573021a005c2b68555231600f4416806f00fe45ca037c75f0695013e015800b067a0102015c02b0001) (ReplayFast.packedGroup 5 0x740b8812b2e5d007600a800900360624000800902a2050422e800500ba154407f800b03ba10f40688017003a07a407b81ab01421f0c27f8757092604a200ec009001604dc03a81ad042e1ac4199401b923e04e40c640158002002401480e7002a0474096845708a61a641f683e9053a077c91c8611012e056402a804b035d0056004805d001601444cb80150012002c06881cb0672158c03a4015800200a40058023132e0144004805d0aa20c0cbca80010012001407f800b0396073419c80bf055a51041348927124223648e689f50f720552004d7af0011004e00080dd0c461dd4550400d83ba000401481630176078c56d801e801300040148009001a00540098071240e07fc00b86ad00410036004801d0002001407f9207045e002c2aa8497001a00fca2e81ff002e1ab49cb81e1124e21bc01291eb021e05ac00d402591b2062c1568161066e0c1c9df80c2801b0004014833d06ca0c0c00280ff240e125c00580e7007e165ca2e81ff2fda073400b9397029224a449388a511b21dec3bc84fb0c46049c006845d055e071a00ec001001615540048497000a03fc0148019124e21bc00e827f004a00fc00a8067012205ac01e81ca803b000400585550052007401e822d069a5b5c09290ff22ae296c11a401d8002002c2aa8019124e248424b84c1000a03fc01481ab007e005400e8143021e015c05f80fb02b5007600081b90d5e2364433800501fe002c2aa821506e611440e6801d02da062c2ec86cb28be14e4478401d800206e435783072cda1e6c31b86230432010a00dc03f02b500663d7828f024a06aa009c00100121abc04d80208013125c00480130032005c0008029002a0004356800501fe002c2ac87ab124200f40e681cb003600fc000800b272e24848e6800501fe324435685590ae60f7c04292d5146e056cc038b208037331c3e180f916fd006624b856d27ce0004004833d092e001407f802906ca18cc00c803f2c610066000819480270004004833d00520d9400980170176100435540138002001407f8009067a00a41b283030016016c072803d092e4e5c4948927114a2364073803f0b2e5174bf681cd086a255431184fb0146117400681c7014e1ca4663869100ae2dfcb5e815a801b0004501824f037a06ec3a7959b06e20802004c0010052005424b800b001a00242b985551286230403d80168013000424b800d12661fc449a886f001200a4009834d2dae481c0a7806906ca0b1cbc9875f2a89004e0088017105a1f0a008d3970015003e00080e7000a03fc00587a9045a0d349038199008e03ac0ee8358801b000400280ff00160274943803f0c82))) (q (ReplayFast.packedGroup 4 0x2400280ff000e23b4007863b00ba00342b1822d0ada005c2a883030ade00a400593970d5a068c490944b11b2473400d80030f72034400e8677019a05044b380e115fa061a003c001000a03fc00780090c7601740068563045a15b400b85510ade00a400581b9272e24ac00a945d01a206ac0668013000e064c08b811e802b1ab40048021270e00da007c00100520d92006c001003200a4007801506ca0c0c004800501fe18ec02e855100070004004800501fe002c001945d039a003400b9395124e006c46c8075026e27d41a180d2801b0004072800501fe003200dc001000a03fc0e680090016249c49088d9239a27d406988ed2f66007a00cc0010052003c00a83650012006c072822f000a03fc00580190aa218ec02880f328ba000c01185e51c46069c0988025209e44040cd9836804b0024005807523d604da011ce03020e35ba00cc00100520d94004800501fe18ec02e400f807a003a009c001000a03fc004800b004615541ad81c5003221ac48a818f040601ac1838759082a1de426980130071008e0008009000a03fc00580df00e203bc09984ff004d007e004800b055a0bfc3068398802b0004014801506c9007600480f7270e1f0a00ac0010012001407f80290036005414885f3027a012415289d103510056004801b002a) (q (ReplayFast.packedGroup 2 0x604c005c001000a000c1af834d06a24eac006816f02d205dc0b9812f023a000400280ff0012000c02e829106be0cf41f3822f00160094007400b80b6002a007c0010052446c8a5907303ee60da006c0010012001407f8003069a0cf41a893ab0aa200942b68017000f005447687bd12661fc400840038002) (ReplayFast.packedGroup 1 0xc00080aa80070004001833d0012001407f800b0ade0034007856d0ac6005c1a68351000d003e0b4800302f6002a006c0030aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36821 : (runProg 6 (evenMask 217) (s36821,get4 s36821 0) p36821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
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
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h62 h64 h74 h78 h79 h91 h94 h96 h103 h106
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u26 Z2953 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36821 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7394 u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z4478,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z5567,Z1937,Z1937⟩,⟨Z2610,Z6582,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z168 68),Z3594,(R Z7500 u64 64),(R u68 Z168 68)⟩,⟨Z1162,Z4692,Z1162,Z1162⟩,⟨(R u103 Z2065 103),Z5825,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2738 117),Z6833,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3828,Z7657,(R u1 Z401 1)⟩,⟨Z1367,Z5178,Z1367,Z1367⟩,⟨Z2249,(R Z6100 u64 64),Z2249,Z2249⟩,⟨Z2898,(R (R Z7043 u74 74) u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u79 Z750 79),Z4200,Z7784,(R u79 Z750 79)⟩,⟨(R Z1734 u42 42),(R Z5424 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u79 Z2431 79),Z6350,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3086,(R Z7191 u80 80),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7428 u80 80),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z4510,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨Z2665,(R Z6652 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z218 65),Z3651,(R Z7529 u94 94),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),Z5061,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z5849,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6903,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R Z543 u91 91),Z3873,(R Z7687 u64 64),(R Z543 u91 91)⟩,⟨(R Z1472 u61 61),(R Z5217 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2276,(R Z6162 u74 74),Z2276,Z2276⟩,⟨(R u57 Z2922 57),(R (R Z7080 u74 74) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4240,Z7821,(R u1 Z823 1)⟩,⟨(R Z1791 u39 39),(R Z5475 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2456,(R Z6410 u94 94),Z2456,Z2456⟩,⟨Z3103,Z7221,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3475,(R (R Z7450 u80 80) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨(R u103 Z2012 103),Z5697,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2691,(R Z6710 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3735,(R Z7568 u94 94),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1226 96),(R Z5101 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨Z2806,(R Z6958 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z599,Z3926,Z7721,Z599⟩,⟨Z1566,Z5255,Z1566,Z1566⟩,⟨(R Z2320 u61 61),Z6226,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z2941 121),(R Z7119 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z913,(R Z4344 u91 91),(R Z7847 u64 64),Z913⟩,⟨(R u4 Z1834 4),(R Z5494 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2488,Z6482,Z2488,Z2488⟩,⟨(R Z3237 u61 61),(R Z7252 u94 94),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3548,(R Z7474 u80 80),(R u4 Z152 4)⟩,⟨Z1131,Z4650,Z1131,Z1131⟩,⟨Z2044,Z5802,Z2044,Z2044⟩,⟨Z2714,Z6758,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z347 4),Z3786,(R Z7617 u64 64),(R u4 Z347 4)⟩,⟨(R u26 Z1302 26),Z5137,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2223,(R Z6030 u74 74),Z2223,Z2223⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7005,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4162,(R Z7751 u94 94),(R u79 Z641 79)⟩,⟨(R u96 Z1641 96),Z5294,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u106 Z2379 106),(R Z6294 u80 80),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 Z3013 57),(R (R Z7144 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z967 u91 91),Z4393,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5529,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6538 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3307,(R Z7286 u64 64),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7403 u80 80),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z4488,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,Z5572,Z1948,Z1948⟩,⟨Z2634,(R Z6597 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z172 68),Z3611,Z7510,(R u68 Z172 68)⟩,⟨Z1176,Z4700,Z1176,Z1176⟩,⟨Z2071,Z5831,Z2071,Z2071⟩,⟨(R u117 Z2742 117),(R Z6855 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3835,(R Z7672 u64 64),(R u65 Z430 65)⟩,⟨Z1403,Z5183,Z1403,Z1403⟩,⟨(R Z2264 u42 42),(R Z6118 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2902,(R Z7050 u74 74),Z2902,Z2902⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4218,(R Z7790 u64 64),(R (R u79 Z754 79) u80 80)⟩,⟨Z1744,(R Z5428 u91 91),Z1744,Z1744⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6362 u94 94),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3091,(R Z7197 u80 80),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R (R Z7433 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),Z4592,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z5680,Z1972,Z1972⟩,⟨Z2671,(R Z6669 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z244,Z3691,Z7540,Z244⟩,⟨(R u96 Z1210 96),Z5069,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2163 106),Z5856,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2759 53),Z6913,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3877,(R Z7693 u94 94),(R u4 Z554 4)⟩,⟨Z1490,Z5223,Z1490,Z1490⟩,⟨(R u106 Z2281 106),(R Z6174 u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7087 u74 74),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z849 65),Z4251,Z7833,(R u65 Z849 65)⟩,⟨(R u103 Z1802 103),(R Z5480 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2463,Z6430,Z2463,Z2463⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7228 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,(R Z7455 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,Z4626,Z1114,Z1114⟩,⟨(R u103 Z2018 103),Z5702,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2697,(R Z6730 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R u79 Z315 79),Z3750,(R Z7577 u64 64),(R u79 Z315 79)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5108,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2196,Z5982,Z2196,Z2196⟩,⟨(R u53 Z2817 53),(R Z6972 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3970,(R Z7726 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5280,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨(R u121 Z2945 121),(R Z7126 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z917,(R Z4354 u91 91),(R Z7852 u64 64),Z917⟩,⟨(R u68 Z1848 68),(R Z5499 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2497,(R Z6493 u94 94),Z2497,Z2497⟩,⟨Z3245,(R (R Z7256 u64 64) u94 94),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3568,(R (R Z7478 u64 64) u80 80),(R u4 Z156 4)⟩,⟨Z1138,Z4658,Z1138,Z1138⟩,⟨(R Z2052 u39 39),Z5808,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2718,(R Z6779 u80 80),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z361 68),Z3794,(R Z7629 u64 64),(R u68 Z361 68)⟩,⟨(R (R u26 Z1312 26) u58 58),Z5162,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R Z2880 u64 64),(R Z7021 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u80 80) u94 94),Z4168,(R Z7756 u94 94),(R (R (R u78 (R Z701 u74 74) 78) u80 80) u94 94)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5299,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R (R Z6309 u80 80) u94 94),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u121 Z3027 121),(R Z7150 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z973 4),Z4400,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5553,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2576,(R Z6546 u94 94),Z2576,Z2576⟩,⟨(R Z3311 u126 126),(R Z7291 u64 64),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3382,(R Z7409 u80 80),(R u1 Z14 1)⟩,⟨Z1023,Z4492,Z1023,Z1023⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨Z2647,(R Z6626 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z176 1),Z3633,Z7516,(R u1 Z176 1)⟩,⟨Z1180,Z4712,Z1180,Z1180⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u117 Z2747 117),Z6881,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,Z3854,Z7676,Z493⟩,⟨(R u96 Z1439 96),Z5189,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2268 u42 42),(R (R Z6130 u74 74) u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2906,(R (R Z7071 u74 74) u80 80),Z2906,Z2906⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4224,(R Z7796 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1752 106),(R Z5447 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6378,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3095,(R (R Z7201 u64 64) u80 80),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,(R Z7440 u80 80),(R u65 Z32 65)⟩,⟨Z1079,Z4600,Z1079,Z1079⟩,⟨Z1976,Z5686,Z1976,Z1976⟩,⟨Z2677,Z6682,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z262 78),Z3719,Z7555,(R u78 Z262 78)⟩,⟨(R u96 Z1216 96),(R Z5090 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2174 106),Z5863,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u53 Z2763 53),(R Z6940 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,Z7699,(R u4 Z561 4)⟩,⟨(R Z1498 u94 94),Z5229,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2287,(R Z6194 u94 94),Z2287,Z2287⟩,⟨(R u121 Z2933 121),(R Z7093 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z864,(R Z4322 u91 91),Z7837,Z864⟩,⟨Z1815,(R Z5484 u91 91),Z1815,Z1815⟩,⟨Z2472,(R Z6448 u64 64),Z2472,Z2472⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7242,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3527,(R Z7459 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1123 u94 94),Z4634,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2024 103),Z5790,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2703,(R Z6737 u74 74),Z2703,Z2703⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3762,(R Z7588 u94 94),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u121 Z1279 121),Z5112,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6002,Z2210,Z2210⟩,⟨(R u117 Z2834 117),(R Z6981 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4131 u91 91),(R Z7731 u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5285,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2348,Z6258,Z2348,Z2348⟩,⟨Z2999,(R (R Z7132 u74 74) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z938,(R Z4366 u91 91),Z938,Z938⟩,⟨(R u68 Z1857 68),(R Z5505 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2504 u80 80),Z6510,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3259,(R Z7264 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3577,(R (R Z7482 u64 64) u80 80),(R u68 Z160 68)⟩,⟨Z1151,Z4670,Z1151,Z1151⟩,⟨Z2056,Z5815,Z2056,Z2056⟩,⟨(R u53 Z2725 53),(R (R Z6792 u64 64) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3801,(R Z7643 u94 94),(R u68 Z373 68)⟩,⟨Z1347,Z5168,Z1347,Z1347⟩,⟨Z2237,(R Z6062 u94 94),Z2237,Z2237⟩,⟨Z2890,Z7027,Z2890,Z2890⟩⟩,⟨⟨(R u79 Z742 79),Z4175,(R (R Z7762 u64 64) u94 94),(R u79 Z742 79)⟩,⟨(R u1 Z1663 1),Z5304,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,(R Z6318 u80 80),Z2402,Z2402⟩,⟨(R u121 Z3039 121),(R Z7161 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z982 4),Z4404,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z5558,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2598,(R Z6553 u94 94),Z2598,Z2598⟩,⟨Z3331,(R Z7322 u94 94),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R Z7418 u80 80),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),Z4499,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1962,Z5583,Z1962,Z1962⟩,⟨Z2660,Z6638,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z206 65),Z3644,(R Z7522 u94 94),(R u65 Z206 65)⟩,⟨Z1185,Z4726,Z1185,Z1185⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5843,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2751 117),(R Z6895 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3861,(R Z7681 u64 64),(R Z518 u15 15)⟩,⟨Z1452,(R Z5213 u91 91),Z1452,Z1452⟩,⟨(R u106 Z2272 106),(R Z6146 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z2910,(R (R Z7076 u74 74) u80 80),Z2910,Z2910⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4234,Z7812,(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1787 u39 39),(R Z5451 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u79 Z2446 79),(R Z6400 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3099,Z7211,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3470,(R (R Z7444 u80 80) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,Z4607,Z1090,Z1090⟩,⟨(R u103 Z2008 103),Z5692,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2681,(R Z6700 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z269 78),Z3727,Z7562,(R u78 Z269 78)⟩,⟨Z1221,(R Z5096 u91 91),Z1221,Z1221⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5914 u94 94),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u117 Z2785 117),Z6952,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3885,(R Z7717 u64 64),(R u68 Z580 68)⟩,⟨(R u62 Z1509 62),Z5234,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2313,Z6214,Z2313,Z2313⟩,⟨(R u121 Z2937 121),(R Z7103 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z887,(R Z4338 u91 91),(R Z7842 u64 64),Z887⟩,⟨(R u4 Z1827 4),(R Z5489 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2481,Z6466,Z2481,Z2481⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7248 u94 94),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3540,(R Z7464 u80 80),(R u4 Z144 4)⟩,⟨(R Z1127 u94 94),Z4646,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2028 103),Z5797,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2707,(R Z6746 u74 74),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z340 4),Z3778,Z7599,(R u4 Z340 4)⟩,⟨(R u26 Z1293 26),Z5131,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2219,Z6018,Z2219,Z2219⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6995 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4144,(R (R Z7740 u64 64) u94 94),(R u79 Z637 79)⟩,⟨(R u79 Z1595 79),Z5289,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u62 Z2362 62),Z6278,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u57 Z3003 57),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z947,Z4386,Z947,Z947⟩,⟨(R u68 Z1863 68),Z5525,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6532 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3295,Z7280,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3586,(R (R Z7487 u64 64) u80 80),(R u68 Z164 68)⟩,⟨Z1156,Z4678,Z1156,Z1156⟩,⟨(R u103 Z2060 103),Z5820,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2731 53),(R Z6808 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3809,(R Z7649 u94 94),(R u1 Z389 1)⟩,⟨Z1358,Z5173,Z1358,Z1358⟩,⟨Z2241,Z6086,Z2241,Z2241⟩,⟨Z2894,(R Z7035 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u79 Z746 79),(R Z4194 u91 91),(R (R Z7768 u64 64) u94 94),(R u79 Z746 79)⟩,⟨(R u65 Z1700 65),Z5311,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6338 u80 80),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7171 u64 64) u74 74),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z989 4),Z4412,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,Z5562,Z1929,Z1929⟩,⟨Z2605,(R (R Z6565 u64 64) u94 94),Z2605,Z2605⟩,⟨Z3351,Z7350,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R Z7400 u80 80),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),Z4482,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z5568,Z1942,Z1942⟩,⟨Z2611,Z6584,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z169 68),Z3595,Z7501,(R u68 Z169 68)⟩,⟨Z1165,Z4695,Z1165,Z1165⟩,⟨(R u103 Z2066 103),Z5827,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2739 117),(R Z6838 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3829,(R Z7659 u64 64),(R u65 Z424 65)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨Z2259,(R Z6102 u74 74),Z2259,Z2259⟩,⟨Z2899,(R Z7046 u74 74),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z751 79),Z4206,(R Z7786 u64 64),(R u79 Z751 79)⟩,⟨Z1735,(R Z5425 u91 91),Z1735,Z1735⟩,⟨(R u103 Z2432 103),Z6354,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3087,(R (R Z7192 u80 80) u94 94),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7429 u80 80),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z4511,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,Z5676,Z1969,Z1969⟩,⟨Z2666,Z6654,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z219 65),Z3671,(R (R Z7530 u64 64) u94 94),(R u65 Z219 65)⟩,⟨(R Z1206 u32 32),Z5065,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),Z5851,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2756 53),Z6904,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z546,Z3874,(R Z7688 u94 94),Z546⟩,⟨(R Z1473 u61 61),(R Z5218 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2278,(R (R Z6166 u64 64) u74 74),Z2278,Z2278⟩,⟨(R u57 Z2926 57),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4242,Z7827,(R u65 Z840 65)⟩,⟨(R u103 Z1796 103),(R Z5476 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2458,Z6414,Z2458,Z2458⟩,⟨Z3104,Z7223,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3491,(R (R (R Z7452 u64 64) u80 80) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,Z4620,Z1103,Z1103⟩,⟨(R u103 Z2013 103),Z5698,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2692,(R Z6712 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R Z304 u39 39),Z3737,Z7573,(R Z304 u39 39)⟩,⟨(R u96 Z1228 96),Z5103,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2191,(R Z5970 u80 80),Z2191,Z2191⟩,⟨(R u53 Z2807 53),(R Z6961 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z619,Z3943,(R Z7722 u64 64),Z619⟩,⟨Z1568,Z5257,Z1568,Z1568⟩,⟨(R Z2321 u61 61),(R Z6232 u64 64),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z2942 121),(R Z7122 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4346 u91 91),Z7849,(R Z914 u90 90)⟩,⟨(R u4 Z1836 4),(R Z5495 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2491,Z6486,Z2491,Z2491⟩,⟨Z3242,(R Z7253 u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,(R Z7475 u80 80),(R u4 Z153 4)⟩,⟨Z1134,Z4652,Z1134,Z1134⟩,⟨Z2046,Z5803,Z2046,Z2046⟩,⟨Z2715,Z6761,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z351 4),Z3787,Z7618,(R u4 Z351 4)⟩,⟨(R u26 Z1305 26),Z5157,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨Z2859,(R Z7008 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z687 78),Z4164,(R (R Z7753 u64 64) u94 94),(R u78 Z687 78)⟩,⟨(R u96 Z1650 96),Z5295,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6298 u80 80),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u57 Z3014 57),(R Z7146 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z968 u91 91),Z4394,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),Z5531,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6541 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u96 Z3308 96),Z7287,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,(R Z7405 u80 80),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),Z4489,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,Z5573,Z1949,Z1949⟩,⟨Z2635,(R Z6598 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z173 68),Z3613,(R Z7511 u64 64),(R u68 Z173 68)⟩,⟨Z1177,Z4706,Z1177,Z1177⟩,⟨Z2073,Z5832,Z2073,Z2073⟩,⟨(R u117 Z2743 117),Z6860,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3837,Z7673,(R u65 Z431 65)⟩,⟨Z1404,Z5184,Z1404,Z1404⟩,⟨(R Z2265 u42 42),(R Z6122 u74 74),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z2903,(R (R Z7052 u64 64) u74 74),Z2903,Z2903⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4219,Z7791,(R (R u79 Z755 79) u80 80)⟩,⟨(R u106 Z1746 106),(R Z5430 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u79 Z2437 79),Z6366,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3092,(R Z7198 u80 80),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R (R Z7434 u80 80) u94 94),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),Z4594,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z5681,Z1973,Z1973⟩,⟨Z2672,(R Z6670 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R Z249 u14 14),Z3692,Z7543,(R Z249 u14 14)⟩,⟨Z1212,Z5070,Z1212,Z1212⟩,⟨(R u106 Z2164 106),Z5857,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2760 53),Z6914,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,(R Z7694 u94 94),(R u4 Z555 4)⟩,⟨(R Z1495 u94 94),Z5226,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 Z2282 106),Z6186,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2930 121),(R Z7089 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,Z7834,(R u65 Z851 65)⟩,⟨(R u103 Z1803 103),(R Z5481 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2465,Z6434,Z2465,Z2465⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7235,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3501,(R Z7456 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,Z4628,Z1115,Z1115⟩,⟨(R u103 Z2020 103),Z5704,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2698,(R Z6731 u74 74),Z2698,Z2698⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3756,(R Z7578 u94 94),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5109,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2198,Z5986,Z2198,Z2198⟩,⟨(R u53 Z2819 53),Z6976,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4122,Z7727,(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 Z1581 96),Z5281,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2345,Z6250,Z2345,Z2345⟩,⟨(R u121 Z2974 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z922,(R Z4355 u91 91),Z922,Z922⟩,⟨(R u68 Z1851 68),(R Z5500 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2501,(R Z6494 u94 94),Z2501,Z2501⟩,⟨Z3246,Z7259,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3570,(R Z7479 u80 80),(R u4 Z157 4)⟩,⟨Z1141,Z4660,Z1141,Z1141⟩,⟨(R Z2053 u39 39),Z5810,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2721 53),(R Z6785 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3795,(R Z7632 u64 64),(R u68 Z366 68)⟩,⟨(R (R u26 Z1313 26) u58 58),Z5164,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2233,Z6054,Z2233,Z2233⟩,⟨(R Z2881 u64 64),Z7022,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4170,(R (R Z7758 u64 64) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5300,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u78 Z2389 78),(R (R Z6310 u80 80) u94 94),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z3028 121),(R (R Z7151 u64 64) u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z976 4),Z4401,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5554,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2581 u58 58),(R Z6548 u94 94),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3317,(R Z7292 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R Z7412 u80 80),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),Z4494,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,Z5578,Z1957,Z1957⟩,⟨Z2648,(R Z6628 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z180 1),Z3635,Z7518,(R u1 Z180 1)⟩,⟨Z1181,Z4718,Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z5839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2748 117),(R Z6883 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3858,(R Z7677 u64 64),(R Z514 u15 15)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5191,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u106 Z2269 106),(R Z6134 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2907,(R (R (R Z7072 u74 74) u80 80) u94 94),Z2907,Z2907⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4226,Z7801,(R (R Z780 u14 14) u15 15)⟩,⟨(R u106 Z1755 106),(R Z5448 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u79 Z2443 79),Z6382,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3096,Z7204,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,(R Z7441 u80 80),(R u65 Z33 65)⟩,⟨Z1082,Z4602,Z1082,Z1082⟩,⟨(R u103 Z2004 103),Z5687,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2678,(R Z6686 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z263 78),Z3722,(R Z7556 u64 64),(R u78 Z263 78)⟩,⟨(R u96 Z1217 96),(R Z5093 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2176 106),Z5865,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2780 117),(R Z6941 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3882,(R Z7704 u64 64),(R u4 Z563 4)⟩,⟨Z1499,Z5230,Z1499,Z1499⟩,⟨Z2293,(R Z6196 u94 94),Z2293,Z2293⟩,⟨(R u121 Z2934 121),(R (R Z7094 u64 64) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4324 u91 91),Z7838,(R u26 Z875 26)⟩,⟨Z1818,(R Z5485 u91 91),Z1818,Z1818⟩,⟨(R Z2475 u64 64),Z6450,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),Z7243,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,(R (R Z7460 u64 64) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u94 94),Z4636,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2025 103),Z5792,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2704,(R (R Z6738 u74 74) u94 94),Z2704,Z2704⟩⟩,⟨⟨Z334,Z3763,(R Z7589 u94 94),Z334⟩,⟨(R u121 Z1280 121),Z5114,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6988,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4134,(R Z7735 u94 94),(R u78 Z631 78)⟩,⟨(R u96 Z1588 96),Z5286,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2350,Z6266,Z2350,Z2350⟩,⟨(R u57 Z3000 57),(R (R Z7133 u74 74) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z940,(R Z4368 u91 91),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z5507 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2505 u80 80),Z6514,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3260,Z7269,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3579,(R Z7483 u80 80),(R u68 Z161 68)⟩,⟨Z1152,Z4672,Z1152,Z1152⟩,⟨(R u103 Z2057 103),Z5817,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2726 53),Z6795,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R Z7646 u94 94),(R u68 Z379 68)⟩,⟨Z1349,Z5169,Z1349,Z1349⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨Z2891,(R Z7030 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z743 79),Z4178,(R Z7763 u94 94),(R u79 Z743 79)⟩,⟨(R u65 Z1689 65),Z5306,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2404,(R Z6322 u80 80),Z2404,Z2404⟩,⟨Z3052,(R (R Z7162 u64 64) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z984 4),Z4406,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z5559,Z1924,Z1924⟩,⟨Z2599,(R Z6557 u94 94),Z2599,Z2599⟩,⟨Z3337,(R Z7331 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R Z7421 u80 80),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),Z4500,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z5585,Z1963,Z1963⟩,⟨Z2661,Z6642,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z207 65),Z3645,(R Z7525 u94 94),(R u65 Z207 65)⟩,⟨Z1186,Z4728,Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5844,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2752 117),(R Z6897 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z520 79),Z3862,Z7682,(R u79 Z520 79)⟩,⟨Z1459,(R Z5214 u91 91),Z1459,Z1459⟩,⟨Z2273,(R Z6150 u74 74),Z2273,Z2273⟩,⟨Z2911,(R (R Z7077 u74 74) u80 80),Z2911,Z2911⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4236,(R Z7814 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1788 u39 39),(R Z5453 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6402,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3100,Z7212,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3471,(R (R Z7447 u80 80) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,Z4608,Z1093,Z1093⟩,⟨(R u103 Z2009 103),Z5693,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2683,Z6702,Z2683,Z2683⟩⟩,⟨⟨(R u78 Z274 78),Z3729,(R Z7565 u64 64),(R u78 Z274 78)⟩,⟨(R u96 Z1222 96),(R Z5097 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5954,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u117 Z2786 117),Z6953,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3886,Z7718,(R u68 Z581 68)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z5249,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨(R Z2316 u61 61),Z6218,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z2938 121),(R (R Z7106 u64 64) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z897,(R Z4340 u91 91),Z7843,Z897⟩,⟨(R u4 Z1828 4),(R Z5490 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2483,Z6470,Z2483,Z2483⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7249 u94 94),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3543,(R Z7466 u80 80),(R u4 Z145 4)⟩,⟨(R Z1128 u94 94),Z4647,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2029 103),Z5798,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2709,(R (R Z6747 u64 64) u74 74),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z341 4),Z3780,Z7601,(R u4 Z341 4)⟩,⟨(R u26 Z1296 26),Z5132,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R u117 Z2845 117),(R Z6996 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z638 79),Z4154,(R Z7744 u94 94),(R u79 Z638 79)⟩,⟨(R u79 Z1599 79),Z5291,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u106 Z2375 106),Z6282,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 Z3010 57),(R Z7140 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z956,Z4388,Z956,Z956⟩,⟨(R u68 Z1864 68),Z5526,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6533 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u96 Z3297 96),Z7281,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3589,(R Z7491 u94 94),(R u68 Z165 68)⟩,⟨Z1158,Z4679,Z1158,Z1158⟩,⟨(R u103 Z2061 103),Z5822,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2732 53),(R Z6817 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,(R Z7650 u94 94),(R u1 Z392 1)⟩,⟨Z1363,Z5174,Z1363,Z1363⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨Z2895,(R Z7036 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z747 79),(R Z4196 u91 91),(R Z7781 u64 64),(R u79 Z747 79)⟩,⟨Z1706,(R Z5419 u91 91),Z1706,Z1706⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6342 u80 80),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7172 u64 64) u74 74),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z990 4),Z4418,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z5563,Z1931,Z1931⟩,⟨Z2607,(R (R Z6566 u64 64) u94 94),Z2607,Z2607⟩,⟨Z3352,(R Z7352 u64 64),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,(R (R Z7401 u80 80) u94 94),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z4484,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,Z5569,Z1945,Z1945⟩,⟨Z2613,Z6592,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z170 68),Z3596,(R Z7502 u94 94),(R u68 Z170 68)⟩,⟨Z1167,Z4696,Z1167,Z1167⟩,⟨Z2067,Z5828,Z2067,Z2067⟩,⟨(R u117 Z2740 117),(R Z6844 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R Z7666 u64 64),(R u65 Z427 65)⟩,⟨(R u26 Z1397 26),Z5180,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2261,(R (R Z6110 u74 74) u80 80),Z2261,Z2261⟩,⟨Z2900,(R Z7047 u74 74),Z2900,Z2900⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4208,Z7787,(R (R u79 Z752 79) u80 80)⟩,⟨(R Z1736 u42 42),(R Z5426 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u79 Z2434 79),Z6358,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3088,(R Z7194 u80 80),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,(R Z7430 u80 80),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),Z4512,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,Z5677,Z1970,Z1970⟩,⟨Z2667,Z6662,Z2667,Z2667⟩⟩,⟨⟨Z225,Z3675,Z7535,Z225⟩,⟨(R Z1207 u32 32),Z5066,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),Z5853,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2757 53),(R Z6907 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R Z7691 u94 94),(R u4 Z548 4)⟩,⟨Z1484,(R Z5219 u91 91),Z1484,Z1484⟩,⟨(R u106 Z2279 106),(R (R Z6168 u64 64) u74 74),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2927 57),(R Z7084 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4244,(R Z7829 u64 64),(R u65 Z843 65)⟩,⟨(R u103 Z1797 103),(R Z5477 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2459,Z6422,Z2459,Z2459⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7224,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3493,(R Z7453 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z4622,Z1105,Z1105⟩,⟨(R u103 Z2014 103),Z5699,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2693,(R Z6716 u80 80),Z2693,Z2693⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3739,Z7574,(R (R Z306 u15 15) u39 39)⟩,⟨Z1231,Z5106,Z1231,Z1231⟩,⟨Z2193,Z5974,Z2193,Z2193⟩,⟨(R u53 Z2808 53),Z6967,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3950,Z7723,(R (R Z620 u14 14) u15 15)⟩,⟨Z1571,Z5277,Z1571,Z1571⟩,⟨Z2325,Z6238,Z2325,Z2325⟩,⟨(R u121 Z2943 121),(R Z7124 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4350 u91 91),(R Z7850 u64 64),(R Z915 u90 90)⟩,⟨(R u4 Z1837 4),(R Z5496 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2492,(R Z6490 u64 64),Z2492,Z2492⟩,⟨Z3243,(R Z7254 u94 94),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3563,(R Z7476 u80 80),(R u4 Z154 4)⟩,⟨Z1135,Z4654,Z1135,Z1135⟩,⟨Z2050,Z5806,Z2050,Z2050⟩,⟨Z2716,(R Z6763 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z352 4),Z3789,Z7619,(R u4 Z352 4)⟩,⟨(R (R u26 Z1310 26) u58 58),Z5158,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2225,(R Z6042 u80 80),Z2225,Z2225⟩,⟨Z2866,(R Z7015 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94),Z4166,(R Z7754 u94 94),(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5297,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u78 Z2383 78),(R Z6302 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z3015 57),(R Z7147 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z969 u91 91),Z4396,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1905 117),Z5551,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6542 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3309 96),(R Z7289 u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z7406 u80 80),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z4490,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1950,Z5574,Z1950,Z1950⟩,⟨Z2639,Z6606,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z174 68),Z3620,(R Z7512 u94 94),(R u68 Z174 68)⟩,⟨Z1178,Z4708,Z1178,Z1178⟩,⟨Z2076,Z5834,Z2076,Z2076⟩,⟨(R u117 Z2744 117),(R Z6862 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3840,Z7674,(R Z436 u74 74)⟩,⟨(R Z1419 u32 32),Z5186,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2266 u42 42),(R Z6126 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2904,(R Z7065 u74 74),Z2904,Z2904⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4220,(R Z7793 u64 64),(R (R u79 Z756 79) u80 80)⟩,⟨(R u106 Z1749 106),(R Z5445 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u103 Z2438 103),Z6370,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3093,(R Z7199 u80 80),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,(R Z7438 u80 80),(R u65 Z30 65)⟩,⟨Z1070,Z4596,Z1070,Z1070⟩,⟨Z1974,Z5683,Z1974,Z1974⟩,⟨Z2673,(R Z6672 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z250 u14 14),Z3696,Z7552,(R Z250 u14 14)⟩,⟨(R u96 Z1213 96),Z5072,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2167 106),Z5859,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6916 u64 64),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z557 4),Z3879,(R Z7695 u94 94),(R u4 Z557 4)⟩,⟨(R Z1496 u94 94),Z5227,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u106 Z2284 106),Z6190,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2931 121),(R Z7091 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4314 u91 91),Z7835,(R u65 Z854 65)⟩,⟨Z1805,(R Z5482 u91 91),Z1805,Z1805⟩,⟨Z2467,Z6442,Z2467,Z2467⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7237 u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3503,(R Z7457 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,Z4630,Z1118,Z1118⟩,⟨(R u103 Z2021 103),Z5706,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2700,(R (R Z6733 u74 74) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z321 79),Z3758,Z7582,(R u79 Z321 79)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5110,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2204,(R Z5989 u94 94),Z2204,Z2204⟩,⟨(R u53 Z2821 53),Z6977,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4129 u91 91),Z7728,(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5282,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2346,(R Z6253 u94 94),Z2346,Z2346⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7128 u74 74) u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z926,(R Z4356 u91 91),Z926,Z926⟩,⟨(R u68 Z1853 68),(R Z5502 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2502 u80 80),Z6502,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3247,Z7261,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3574,(R Z7480 u80 80),(R u4 Z158 4)⟩,⟨Z1146,Z4662,Z1146,Z1146⟩,⟨(R Z2054 u39 39),Z5811,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u53 Z2722 53),(R Z6787 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3797,Z7641,(R u68 Z367 68)⟩,⟨Z1344,Z5165,Z1344,Z1344⟩,⟨Z2235,Z6058,Z2235,Z2235⟩,⟨(R Z2883 u64 64),Z7023,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4172,(R Z7759 u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z5302,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6314 u80 80),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u121 Z3036 121),(R Z7159 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z978 4),Z4402,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5555,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2582 u58 58),(R Z6549 u94 94),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3319,(R (R Z7306 u64 64) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R Z7414 u80 80),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),Z4496,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z5580,Z1959,Z1959⟩,⟨Z2649,Z6630,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z186 1),Z3641,Z7520,(R u1 Z186 1)⟩,⟨Z1182,Z4719,Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z5840,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2749 117),(R (R Z6891 u74 74) u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3859,Z7678,(R Z515 u15 15)⟩,⟨Z1447,(R Z5208 u91 91),Z1447,Z1447⟩,⟨(R u106 Z2270 106),(R Z6138 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2908,(R (R Z7073 u74 74) u80 80),Z2908,Z2908⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4228,Z7806,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1761,(R Z5449 u91 91),Z1761,Z1761⟩,⟨(R u103 Z2444 103),Z6394,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3097,(R Z7205 u94 94),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3443,(R Z7442 u80 80),(R u65 Z34 65)⟩,⟨Z1087,Z4604,Z1087,Z1087⟩,⟨(R u103 Z2005 103),Z5689,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2679,(R Z6688 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z264,Z3725,Z7557,Z264⟩,⟨Z1218,(R Z5094 u91 91),Z1218,Z1218⟩,⟨(R u106 Z2183 106),Z5867,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 Z2782 117),(R Z6942 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,Z7706,(R u4 Z564 4)⟩,⟨(R u26 Z1505 26),Z5231,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨(R u121 Z2935 121),(R Z7098 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u26 Z879 26),(R Z4334 u91 91),(R Z7839 u64 64),(R u26 Z879 26)⟩,⟨(R u4 Z1822 4),(R Z5487 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2477 u64 64),(R Z6453 u94 94),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3211,Z7245,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3534,(R Z7461 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,Z4638,Z1125,Z1125⟩,⟨(R u103 Z2026 103),Z5793,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2705,(R Z6740 u74 74),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z335 4),Z3775,(R Z7592 u94 94),(R u4 Z335 4)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5129,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2213,Z6010,Z2213,Z2213⟩,⟨(R u117 Z2836 117),(R Z6991 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4142,(R Z7736 u94 94),(R u78 Z633 78)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5287,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u62 Z2351 62),Z6270,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u57 Z3001 57),(R (R Z7134 u74 74) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z941,Z4374,Z941,Z941⟩,⟨(R u68 Z1860 68),Z5523,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2506 u80 80),Z6518,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3261,Z7275,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3583,(R Z7484 u80 80),(R u68 Z162 68)⟩,⟨Z1153,Z4674,Z1153,Z1153⟩,⟨(R u103 Z2058 103),Z5818,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2728 53),Z6800,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3805,(R Z7647 u94 94),(R Z384 u80 80)⟩,⟨Z1352,Z5171,Z1352,Z1352⟩,⟨Z2239,Z6078,Z2239,Z2239⟩,⟨Z2892,Z7032,Z2892,Z2892⟩⟩,⟨⟨(R u79 Z744 79),Z4186,(R (R Z7765 u64 64) u94 94),(R u79 Z744 79)⟩,⟨(R u65 Z1692 65),Z5307,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2407,(R Z6326 u80 80),Z2407,Z2407⟩,⟨Z3072,(R Z7164 u74 74),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z986 4),Z4407,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1925,Z5560,Z1925,Z1925⟩,⟨Z2601,(R Z6561 u94 94),Z2601,Z2601⟩,⟨Z3339,(R Z7333 u94 94),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R (R Z7422 u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z4502,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,Z5672,Z1965,Z1965⟩,⟨Z2662,Z6646,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z208 65),Z3647,(R Z7527 u94 94),(R u65 Z208 65)⟩,⟨Z1189,(R Z5058 u91 91),Z1189,Z1189⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5846,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2753,(R Z6899 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z526 79),Z3866,(R Z7684 u64 64),(R u79 Z526 79)⟩,⟨(R Z1469 u61 61),(R Z5215 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2274,(R Z6154 u74 74),Z2274,Z2274⟩,⟨(R u57 Z2920 57),(R (R Z7078 u74 74) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z811,Z4238,(R Z7816 u64 64),Z811⟩,⟨Z1789,(R Z5473 u91 91),Z1789,Z1789⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨Z3101,(R Z7217 u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3472,(R (R Z7448 u80 80) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z4610,Z1098,Z1098⟩,⟨(R u103 Z2010 103),Z5694,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2684,(R Z6705 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z277,Z3732,(R Z7566 u64 64),Z277⟩,⟨(R u96 Z1223 96),(R Z5098 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5958 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u117 Z2789 117),Z6954,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3907,Z7719,(R u68 Z592 68)⟩,⟨Z1553,Z5250,Z1553,Z1553⟩,⟨(R Z2318 u61 61),Z6222,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z2939 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z903,(R Z4342 u91 91),Z7844,Z903⟩,⟨(R u4 Z1831 4),(R Z5491 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2485,Z6474,Z2485,Z2485⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7250 u94 94),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3545,(R Z7472 u80 80),(R u4 Z146 4)⟩,⟨Z1129,Z4648,Z1129,Z1129⟩,⟨Z2030,Z5799,Z2030,Z2030⟩,⟨Z2710,(R Z6749 u80 80),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z345 4),Z3783,Z7603,(R u4 Z345 4)⟩,⟨(R u26 Z1299 26),Z5134,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2221,(R Z6026 u64 64),Z2221,Z2221⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6998 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u79 Z639 79),Z4156,(R (R Z7747 u64 64) u94 94),(R u79 Z639 79)⟩,⟨(R u96 Z1637 96),Z5292,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2376,Z6286,Z2376,Z2376⟩,⟨(R u57 Z3011 57),(R Z7141 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z964 u91 91),Z4390,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,Z5527,Z1871,Z1871⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6534 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u96 Z3299 96),(R Z7282 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3591,Z7492,(R u68 Z166 68)⟩,⟨Z1160,Z4682,Z1160,Z1160⟩,⟨(R u103 Z2062 103),Z5823,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6825,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),Z3826,(R (R Z7651 u64 64) u94 94),(R u1 Z396 1)⟩,⟨Z1364,Z5175,Z1364,Z1364⟩,⟨Z2247,Z6094,Z2247,Z2247⟩,⟨Z2896,(R (R Z7038 u74 74) u80 80),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z748 79),Z4197,Z7782,(R u79 Z748 79)⟩,⟨Z1712,(R Z5422 u91 91),Z1712,Z1712⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z6346 u64 64) u80 80),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3084,(R Z7178 u94 94),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z999 68),Z4419,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1933,Z5565,Z1933,Z1933⟩,⟨Z2608,(R (R Z6568 u64 64) u94 94),Z2608,Z2608⟩,⟨Z3353,(R (R Z7361 u64 64) u94 94),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z7402 u80 80),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z4486,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1946,Z5571,Z1946,Z1946⟩,⟨Z2623,Z6594,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z171 68),Z3606,Z7508,(R u68 Z171 68)⟩,⟨Z1172,Z4698,Z1172,Z1172⟩,⟨Z2070,Z5829,Z2070,Z2070⟩,⟨(R u117 Z2741 117),(R (R Z6847 u64 64) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,Z7667,(R u65 Z428 65)⟩,⟨(R u26 Z1398 26),Z5182,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2263 u42 42),(R Z6114 u74 74),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2901,(R Z7048 u74 74),Z2901,Z2901⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4217,Z7788,(R (R u79 Z753 79) u80 80)⟩,⟨(R u106 Z1743 106),(R Z5427 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u103 Z2435 103),(R Z6361 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3090,(R Z7196 u80 80),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R Z7431 u80 80),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),Z4590,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,Z5679,Z1971,Z1971⟩,⟨Z2668,Z6666,Z2668,Z2668⟩⟩,⟨⟨Z228,Z3690,(R Z7538 u64 64),Z228⟩,⟨(R Z1208 u32 32),Z5067,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),Z5854,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6910,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,(R Z7692 u94 94),(R u4 Z551 4)⟩,⟨Z1485,(R Z5221 u91 91),Z1485,Z1485⟩,⟨(R u106 Z2280 106),Z6170,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2928 57),(R Z7086 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4250,(R Z7832 u64 64),(R u65 Z845 65)⟩,⟨Z1799,(R Z5478 u91 91),Z1799,Z1799⟩,⟨Z2461,Z6426,Z2461,Z2461⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R Z7454 u80 80),Z88⟩,⟨Z1108,Z4624,Z1108,Z1108⟩,⟨(R u103 Z2016 103),Z5701,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2694,Z6725,Z2694,Z2694⟩⟩,⟨⟨Z310,Z3741,Z7576,Z310⟩,⟨Z1235,Z5107,Z1235,Z1235⟩,⟨Z2194,Z5978,Z2194,Z2194⟩,⟨(R u53 Z2810 53),(R Z6970 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3954,Z7724,(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5278,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨(R u121 Z2944 121),(R Z7125 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z916 u90 90),(R Z4352 u91 91),(R Z7851 u64 64),(R Z916 u90 90)⟩,⟨(R u4 Z1838 4),(R Z5498 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2494,(R Z6492 u64 64),Z2494,Z2494⟩,⟨Z3244,(R Z7255 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3566,(R Z7477 u80 80),(R u4 Z155 4)⟩,⟨Z1137,Z4656,Z1137,Z1137⟩,⟨(R Z2051 u39 39),Z5807,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2717,(R Z6778 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z353 4),Z3792,(R Z7626 u64 64),(R u4 Z353 4)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5159,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2228,Z6046,Z2228,Z2228⟩,⟨Z2878,Z7018,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),Z4167,(R Z7755 u94 94),(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5298,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u106 Z2385 106),(R Z6306 u80 80),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u121 Z3026 121),(R Z7149 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z970,Z4398,Z970,Z970⟩,⟨(R u117 Z1907 117),Z5552,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2560,(R Z6545 u94 94),Z2560,Z2560⟩,⟨(R u96 Z3310 96),Z7290,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3380,(R Z7407 u80 80),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),Z4491,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1951,Z5576,Z1951,Z1951⟩,⟨Z2646,Z6622,Z2646,Z2646⟩⟩,⟨⟨Z175,Z3632,Z7513,Z175⟩,⟨Z1179,Z4710,Z1179,Z1179⟩,⟨Z2082,Z5836,Z2082,Z2082⟩,⟨(R u117 Z2745 117),(R Z6873 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3841,Z7675,(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1438 96),Z5187,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2267,(R (R Z6129 u74 74) u94 94),Z2267,Z2267⟩,⟨Z2905,(R (R Z7068 u74 74) u80 80),Z2905,Z2905⟩⟩,⟨⟨(R u79 Z757 79),Z4222,(R Z7795 u64 64),(R u79 Z757 79)⟩,⟨Z1750,(R Z5446 u91 91),Z1750,Z1750⟩,⟨(R u103 Z2441 103),Z6374,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3094,(R Z7200 u80 80),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R Z7439 u80 80),(R u65 Z31 65)⟩,⟨Z1076,Z4598,Z1076,Z1076⟩,⟨Z1975,Z5684,Z1975,Z1975⟩,⟨Z2675,Z6678,Z2675,Z2675⟩⟩,⟨⟨(R Z254 u14 14),Z3716,Z7553,(R Z254 u14 14)⟩,⟨Z1215,(R Z5088 u91 91),Z1215,Z1215⟩,⟨(R u106 Z2173 106),Z5861,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6934 u80 80),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,(R (R Z7696 u64 64) u94 94),(R u4 Z560 4)⟩,⟨(R Z1497 u94 94),Z5228,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2285,(R Z6193 u94 94),Z2285,Z2285⟩,⟨(R u121 Z2932 121),(R Z7092 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z859,(R Z4316 u91 91),(R Z7836 u64 64),Z859⟩,⟨(R u103 Z1808 103),(R Z5483 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2469,(R Z6446 u64 64),Z2469,Z2469⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z7238 u94 94),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3505,(R Z7458 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1121,Z4632,Z1121,Z1121⟩,⟨(R u103 Z2022 103),Z5789,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2701,(R Z6734 u74 74),Z2701,Z2701⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3759,Z7586,(R u103 (R u79 Z322 79) 103)⟩,⟨(R u57 Z1248 57),Z5111,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5990 u94 94),Z2207,Z2207⟩,⟨(R u117 Z2833 117),Z6978,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4130 u91 91),(R Z7729 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1583 96),Z5284,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2347,(R Z6254 u94 94),Z2347,Z2347⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7131 u74 74) u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z935,(R Z4358 u91 91),Z935,Z935⟩,⟨(R u68 Z1854 68),(R Z5503 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2503 u80 80),Z6506,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3258,Z7262,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3575,(R Z7481 u80 80),(R u68 Z159 68)⟩,⟨Z1148,Z4664,Z1148,Z1148⟩,⟨(R Z2055 u39 39),Z5813,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2724 53),(R Z6791 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3799,(R Z7642 u64 64),(R u68 Z372 68)⟩,⟨Z1346,Z5166,Z1346,Z1346⟩,⟨Z2236,(R Z6061 u94 94),Z2236,Z2236⟩,⟨(R Z2885 u64 64),(R Z7026 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u80 80) u94 94),Z4174,(R Z7760 u94 94),(R (R (R u78 (R Z704 u74 74) 78) u80 80) u94 94)⟩,⟨Z1659,Z5303,Z1659,Z1659⟩,⟨Z2401,(R Z6316 u80 80),Z2401,Z2401⟩,⟨(R u121 Z3037 121),(R Z7160 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z980 4),Z4403,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z5556,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2585 u58 58),(R Z6550 u94 94),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3323,Z7317,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,(R Z7417 u80 80),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),Z4498,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z5581,Z1961,Z1961⟩,⟨Z2659,Z6634,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z202 65),Z3642,(R Z7521 u64 64),(R u65 Z202 65)⟩,⟨Z1183,Z4720,Z1183,Z1183⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5842,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2750 117),(R Z6893 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z517,Z3860,Z7679,Z517⟩,⟨Z1450,(R Z5210 u91 91),Z1450,Z1450⟩,⟨(R u106 Z2271 106),(R Z6142 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2909,(R (R Z7074 u74 74) u80 80),Z2909,Z2909⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4230,(R Z7807 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1765,(R Z5450 u91 91),Z1765,Z1765⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6398 u64 64),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3098,Z7209,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z35,Z3469,(R (R Z7443 u64 64) u80 80),Z35⟩,⟨Z1088,Z4606,Z1088,Z1088⟩,⟨(R u103 Z2007 103),Z5690,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2680,Z6694,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z268 78),Z3726,Z7561,(R u78 Z268 78)⟩,⟨(R u96 Z1219 96),(R Z5095 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5870,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u117 Z2783 117),(R (R Z6945 u64 64) u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,Z7709,(R u4 Z566 4)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z5232,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨Z2299,Z6210,Z2299,Z2299⟩,⟨(R u121 Z2936 121),(R Z7101 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u26 Z882 26),(R Z4336 u91 91),(R Z7841 u64 64),(R u26 Z882 26)⟩,⟨(R u4 Z1825 4),(R Z5488 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2478 u64 64),(R Z6454 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3231,(R Z7247 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3539,(R Z7462 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u94 94),Z4640,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2027 103),Z5795,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2706,(R Z6742 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z339 4),Z3776,(R (R Z7596 u64 64) u94 94),(R u4 Z339 4)⟩,⟨(R u26 Z1290 26),Z5130,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2215,Z6014,Z2215,Z2215⟩,⟨(R u117 Z2843 117),(R Z6992 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4143,(R Z7737 u94 94),(R u78 Z635 78)⟩,⟨(R u79 Z1593 79),Z5288,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u62 Z2356 62),Z6274,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u57 Z3002 57),(R (R Z7135 u74 74) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z944,Z4376,Z944,Z944⟩,⟨(R u68 Z1862 68),Z5524,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3263,(R Z7277 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3585,(R (R Z7485 u64 64) u80 80),(R u68 Z163 68)⟩,⟨Z1155,Z4676,Z1155,Z1155⟩,⟨(R u103 Z2059 103),Z5819,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2729 53),Z6803,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z387,Z3806,(R Z7648 u94 94),Z387⟩,⟨Z1353,Z5172,Z1353,Z1353⟩,⟨Z2240,Z6082,Z2240,Z2240⟩,⟨Z2893,(R Z7033 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z745 79),Z4188,(R (R Z7767 u64 64) u94 94),(R u79 Z745 79)⟩,⟨(R u65 Z1698 65),Z5309,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,(R Z6330 u80 80),Z2413,Z2413⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7166 u64 64) u74 74),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z987 4),Z4408,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1928,Z5561,Z1928,Z1928⟩,⟨Z2602,(R Z6562 u94 94),Z2602,Z2602⟩,⟨Z3341,(R Z7342 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R (R Z7424 u80 80) u94 94),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),Z4504,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z5673,Z1966,Z1966⟩,⟨Z2663,(R Z6650 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z212 65),Z3649,(R Z7528 u94 94),(R u65 Z212 65)⟩,⟨Z1192,Z5059,Z1192,Z1192⟩,⟨(R u121 Z2121 121),Z5847,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2754 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3868,(R Z7686 u64 64),(R u79 Z532 79)⟩,⟨(R Z1471 u61 61),(R Z5216 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2275,(R Z6158 u74 74),Z2275,Z2275⟩,⟨(R u57 Z2921 57),(R (R Z7079 u74 74) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4239,(R Z7817 u64 64),(R u1 Z814 1)⟩,⟨(R Z1790 u39 39),(R Z5474 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2455,(R Z6409 u94 94),Z2455,Z2455⟩,⟨Z3102,Z7220,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3473,(R (R Z7449 u80 80) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,Z4612,Z1100,Z1100⟩,⟨(R u103 Z2011 103),Z5695,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2690,(R Z6706 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z281,Z3733,Z7567,Z281⟩,⟨Z1224,(R Z5099 u91 91),Z1224,Z1224⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5962,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R Z2805 u126 126),Z6956,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z3915 u91 91),Z7720,(R (R Z595 u74 74) u80 80)⟩,⟨Z1564,Z5251,Z1564,Z1564⟩,⟨(R Z2319 u61 61),Z6224,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z2940 121),(R (R Z7118 u74 74) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4343 u91 91),(R Z7845 u64 64),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),(R Z5493 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2486,Z6478,Z2486,Z2486⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7251 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3546,(R (R Z7473 u64 64) u80 80),(R u4 Z147 4)⟩,⟨Z1130,Z4649,Z1130,Z1130⟩,⟨Z2042,Z5801,Z2042,Z2042⟩,⟨Z2713,(R Z6754 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z346 4),Z3784,(R Z7604 u64 64),(R u4 Z346 4)⟩,⟨(R u26 Z1300 26),Z5135,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2222,(R Z6028 u64 64),Z2222,Z2222⟩,⟨(R u117 Z2847 117),(R (R Z7000 u64 64) u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z640 79),Z4158,(R Z7749 u94 94),(R u79 Z640 79)⟩,⟨(R u96 Z1639 96),Z5293,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u78 Z2378 78),(R Z6290 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3012 57),(R Z7142 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z966,Z4392,Z966,Z966⟩,⟨(R u53 Z1879 53),Z5528,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6537 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u96 Z3300 96),Z7283,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3593,Z7497,(R u68 Z167 68)⟩,⟨Z1161,Z4690,Z1161,Z1161⟩,⟨(R u103 Z2064 103),Z5824,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2737 117),(R Z6828 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3827,Z7656,(R u1 Z398 1)⟩,⟨Z1365,Z5177,Z1365,Z1365⟩,⟨Z2248,(R Z6098 u64 64),Z2248,Z2248⟩,⟨Z2897,(R Z7042 u74 74),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z749 79),Z4198,Z7783,(R u79 Z749 79)⟩,⟨Z1724,(R Z5423 u91 91),Z1724,Z1724⟩,⟨(R u103 Z2429 103),(R (R Z6348 u64 64) u80 80),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3085,(R Z7187 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z1002 68),Z4420,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z5566,Z1935,Z1935⟩,⟨Z2609,Z6578,Z2609,Z2609⟩,⟨Z3355,(R Z7369 u64 64),Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36821 ok36821)
