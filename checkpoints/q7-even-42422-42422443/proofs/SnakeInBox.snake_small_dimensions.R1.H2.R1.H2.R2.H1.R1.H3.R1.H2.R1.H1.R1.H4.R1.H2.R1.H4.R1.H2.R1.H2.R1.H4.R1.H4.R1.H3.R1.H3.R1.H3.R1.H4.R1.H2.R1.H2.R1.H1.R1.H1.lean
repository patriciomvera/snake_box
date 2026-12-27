import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s29330 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3391835) (lf 7969930289725995352120) (lf 155659)) (node (lf 999886538786652302) (lf 1135043453861691420) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15638012101) (lf 124804099719182) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 8191327224318187470862) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 1134993976576671774) (lf 10403029131) (lf 10403029131)) (node (lf 3959791659) (lf 9297996777246626889772) (lf 3959791659) (lf 3959791659)) (node (lf 1513262256791027728) (lf 16844832816) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 679987) (lf 8117504222524730900500) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1135007169977434117) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 1117004865827602484) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 7305604284502109274124) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 6936714446720102334490) (lf 2056315) (lf 2056315))) (node (node (lf 981871590588432522) (lf 95661001654300) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 33538661785629) (lf 9150548943038434689100) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 8117540246923703418892) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260709) (lf 8191291205416773091360) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3424615) (lf 999907975236206654) (lf 1597579)) (node (lf 12013887651) (lf 819741997224329246) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688581) (lf 828744801452490774) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016073) (lf 7674539170375017906196) (lf 16712016073) (lf 16712016073))) (node (node (lf 112711552868493) (lf 981879285827190828) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 9150611975841031946284) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 1022435876628267088) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 6125039690877872898070) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546408279781031942) (lf 1035930177937129530) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 837769592691966006) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495359512) (lf 8117288045344570212364) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054572732) (lf 7305757414586021543962) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51129505521685) (lf 119852807651356) (lf 51129505521685) (lf 51129505521685)) (node (lf 12617973920) (lf 1144034166481567830) (lf 12617973920) (lf 12617973920)) (node (lf 6510338141) (lf 6936651389728249266190) (lf 6510338141) (lf 6510338141)) (node (lf 3260721) (lf 846766894060372004) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3252619) (lf 8191345279398627213400) (lf 581639)) (node (lf 88858040197222780681601030) (lf 1144026466141962270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 1022408385615937568) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 8560009907512451268628) (lf 2056395) (lf 2056395))) (node (node (lf 10671480971) (lf 1035923580867362862) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 14832672917) (lf 6124985642184786214924) (lf 14832672917) (lf 14832672917)) (node (lf 8121147447) (lf 8560036930209727168534) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 139652607565914) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 9298185933928534933558) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825607806998102042) (lf 828739301008605196) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 8117540254620284813338) (lf 3293449) (lf 3293449))) (node (node (lf 52229017165851) (lf 918836583665713180) (lf 52229017165851) (lf 52229017165851)) (node (lf 15369543875) (lf 1117018059967332448) (lf 15369543875) (lf 15369543875)) (node (lf 6510288929) (lf 8191048001141289992206) (lf 6510288929) (lf 6510288929)) (node (lf 3359035) (lf 828753595062485030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 8925904924) (lf 1187973) (lf 1187973)) (node (lf 7046766631) (lf 9150368781461153497132) (lf 7046766631) (lf 7046766631)) (node (lf 14027415695) (lf 1022435873675477028) (lf 14027415695) (lf 14027415695)) (node (lf 15906676941) (lf 6936804515414115024916) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 9060483124) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227842846736) (lf 1144039661355434030) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 47834326425623) (lf 675616913140924428) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121032761) (lf 8117540252421261557782) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 139654889267324) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 981886979791339578) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555816989) (lf 7674692288364302270476) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162391) (lf 7674692299359418548256) (lf 3162391) (lf 3162391))) (node (node (lf 52231030431759) (lf 1135024762163740700) (lf 52231030431759) (lf 52231030431759)) (node (lf 1646665) (lf 1130485979237498892) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 846754799298150414) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457357) (lf 103358254252080) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 8191345261806441168952) (lf 548883)) (node (lf 53328528793629) (lf 8412490003615593103390) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663051) (lf 1022401787740766228) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 6789077440436839301140) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476787339) (lf 139648581034014) (lf 11476787339) (lf 11476787339)) (node (lf 12550774955) (lf 9150503889449974857772) (lf 12550774955) (lf 12550774955)) (node (lf 1712329) (lf 1130524465097834552) (lf 1712329) (lf 1712329)) (node (lf 2007267) (lf 8191345242015231868948) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465171) (lf 139650191646774) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 1117012562409111604) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 8191048000041778364428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 828746997589999642) (lf 2072827) (lf 2072827))) (node (node (lf 18143888236565) (lf 963865983540641820) (lf 18143888236565) (lf 18143888236565)) (node (lf 11658617006051033448476) (lf 9150566957436944203852) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 140202699612375) (lf 5534689832924518449166) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260711) (lf 8191345248612301635616) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 990910671452045374) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 7527091324072197799966) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 137998776123414) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 8559982885914686996500) (lf 893003) (lf 893003))) (node (node (lf 918828891447050372) (lf 1116987274648551468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90673421238057828838834188) (lf 1144052855360946220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352197) (lf 6051171644292049518604) (lf 14564352197) (lf 14564352197)) (node (lf 8389566565) (lf 7305631311597431685142) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171532435) (lf 139650460082234) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 7896125297933001785398) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 6789140486433576091660) (lf 16711885015) (lf 16711885015)) (node (lf 17114808542) (lf 8191201130125690634266) (lf 17114808542) (lf 17114808542))) (node (node (lf 33537050976269) (lf 138546787024924) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 1144039664039788630) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7969669057857863204878) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 972867685371592740) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 1144031963700183070) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510062301325) (lf 137999447212064) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 139649654046727) (lf 1187857) (lf 1187857)) (node (lf 61027123601455) (lf 918829987938271278) (lf 61027123601455) (lf 61027123601455)) (node (lf 1098999269854691476) (lf 666609714825691148) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114800375) (lf 7305739397988488773654) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 1035953267681312868) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 1144050657008746550) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 936825693676109836) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260685) (lf 738678303980027936) (lf 3260685) (lf 3260685))) (node (node (lf 34636831121423) (lf 1116994970222805020) (lf 34636831121423) (lf 34636831121423)) (node (lf 1630279) (lf 1135043453861691488) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 720654009865863182) (lf 827491) (lf 827491)) (node (lf 3506491) (lf 882796790993633318) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 112155286536197) (lf 1253521) (lf 1253521)) (node (lf 3825606697) (lf 94564442865708) (lf 3825606697) (lf 3825606697)) (node (lf 13624729743) (lf 137999849750566) (lf 13624729743) (lf 13624729743)) (node (lf 15906480301) (lf 7674692292762348781588) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 126452763508788) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1144052855495163950) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 7231799293808627335180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 720660605996105754) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 32437539397643) (lf 1035914782559158300) (lf 32437539397643) (lf 32437539397643)) (node (lf 1126003273486450858) (lf 1035930175722487866) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057741) (lf 882782497342472204) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293463) (lf 882793492458749984) (lf 3293463) (lf 3293463))) (node (node (lf 88521357615247) (lf 1117012562409111580) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028807) (lf 1022405085738827788) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229124) (lf 828740400922951694) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211601) (lf 114354578505776) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 990895278289043516) (lf 1335429)) (node (lf 88521290481808) (lf 6715398556030482104350) (lf 88521290481808) (lf 88521290481808)) (node (lf 14698520779) (lf 1022438071625023508) (lf 14698520779) (lf 14698520779)) (node (lf 15638257865) (lf 8191029990041315360788) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 94567060111404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 9150548925446248644652) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 1022435875286089788) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 6789095455934860443670) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931263069331460) (lf 963872583899070522) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638441930775) (lf 17046437940) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 720652909414711308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 990876586591256602) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 1035923578652311580) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198956) (lf 1135019264605683788) (lf 138551150198956) (lf 138551150198956)) (node (lf 140202699612319) (lf 6936642382528994508814) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506477) (lf 8560036937906308562980) (lf 3506477) (lf 3506477)))) (node (node (node (lf 565253) (lf 3539307) (lf 1044956066809086014) (lf 565253)) (node (lf 125905692598437) (lf 1144014371513876510) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344237589254090412032012) (lf 1130491477735243802) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 614443) (lf 6789122476433113088020) (lf 614443) (lf 614443))) (node (node (lf 9961376916589078724614) (lf 139649520558124) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915460059277) (lf 7896026214343152943150) (lf 103915460059277) (lf 103915460059277)) (node (lf 14161584277) (lf 639588117061419020) (lf 14161584277) (lf 14161584277)) (node (lf 16712114405) (lf 8191075027137100775446) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 1135019265344110668) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 9150548930943806783542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018962432152) (lf 7969732107153134878732) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227907) (lf 972862187813453850) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 963870381587218460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 1117012562409160794) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 6125012664882062114830) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473719) (lf 8117504231320823922724) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 6715398561535624495238) (lf 1116979577060327454) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886822541) (lf 1130524463487221792) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 8117315071340380995604) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 102258474123269) (lf 3288473613) (lf 3288473613)) (node (lf 11745444006) (lf 1144031964773924910) (lf 11745444006) (lf 11745444006)) (node (lf 1761367) (lf 7969660049559096819724) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 846759197478977558) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 139653278638180) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 8486421110491804434490) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 6936804511016068513804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 8117315077937450762272) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870935) (lf 981896874993221660) (lf 34636696870935) (lf 34636696870935)) (node (lf 13490512067) (lf 1144050660095754340) (lf 13490512067) (lf 13490512067)) (node (lf 1859779) (lf 8191075022739054264334) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 999890383050096678) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 136348502523932) (lf 1646745) (lf 1646745)) (node (lf 12416524455) (lf 6863008545114027376684) (lf 12416524455) (lf 12416524455)) (node (lf 114362766901390) (lf 1130506871703568422) (lf 114362766901390) (lf 114362766901390)) (node (lf 1933544) (lf 882786895388983316) (lf 1933544) (lf 1933544))) (node (node (lf 5570224147) (lf 138546787024901) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 1135007169977434164) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 8117243009348296425484) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641107641) (lf 7305631313796454940698) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102815008776339) (lf 783720896249823260) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126002723126591642) (lf 1144039662160740410) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 999876089398935564) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 990879885126254624) (lf 3473693) (lf 3473693))) (node (node (lf 122606352326799) (lf 126450683084828) (lf 122606352326799) (lf 122606352326799)) (node (lf 5973352521) (lf 1022438071088152588) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 8191201123528620867598) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 127550328651824) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 8191327249606954909756) (lf 1335431)) (node (lf 11476967587) (lf 8043564129339985739806) (lf 11476967587) (lf 11476967587)) (node (lf 1663115) (lf 1130491477466808342) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 6789095454835348815892) (lf 15638241481) (lf 15638241481))) (node (node (lf 80999653353768227677749252) (lf 837764097751072812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1026915279752134700) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 138003205521470) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 7969687076654419230742) (lf 2056371) (lf 2056371))) (node (node (lf 84022336846697872777953286) (lf 102263641866298) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 139653412601908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 7231844329804901122060) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664395965) (lf 8117396139432208695322) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237069837) (lf 100059182432284) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638307647519) (lf 9298276018015710412876) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114587295) (lf 5682272792713718054926) (lf 17114587295) (lf 17114587295)) (node (lf 3522863) (lf 936838887815643172) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1613957) (lf 3391859) (lf 8191345269503022563398) (lf 1613957)) (node (lf 1026915284114751620) (lf 9297996769550045495326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 1022438072027676698) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941707) (lf 7674566191972782178324) (lf 1941707) (lf 1941707))) (node (node (lf 96217938927759) (lf 837765197262700590) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674276) (lf 7896044228741662457902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449541) (lf 5534689831825006821388) (lf 16443449541) (lf 16443449541)) (node (lf 2007269) (lf 8117306065240637866006) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 139652339114070) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 1026920777310273590) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961290) (lf 747674508118507532) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 8117450182627737239578) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 1035927976698888220) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 1144040763819868250) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332555735073) (lf 693632412101591054) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211577) (lf 972868784883105830) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 8486322024707295297670) (lf 9150620975343705309214) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 1022420480512458788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2072813) (lf 936830091722620948) (lf 2072813) (lf 2072813))) (node (node (lf 5436219409) (lf 112159246352436) (lf 5436219409) (lf 5436219409)) (node (lf 96218677297294) (lf 1116988373153349678) (lf 96218677297294) (lf 96218677297294)) (node (lf 65427317923927) (lf 5682272791614206427148) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577781943) (lf 972859988790198294) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 139653412872294) (lf 12416458905) (lf 12416458905)) (node (lf 34638576115739) (lf 963872581281824826) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 7969822179145682452492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 828750296527601696) (lf 3195157) (lf 3195157))) (node (node (lf 52231030431771) (lf 139651667558428) (lf 52231030431771) (lf 52231030431771)) (node (lf 15503777987) (lf 1144052860461219960) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 6936723447322287325198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 936849882931986480) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 17046757404) (lf 1006739467) (lf 1006739467)) (node (lf 15637881001) (lf 9297978762848117375020) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1130522264866586662) (lf 1712209) (lf 1712209)) (node (lf 15839592656) (lf 999880487445446676) (lf 15839592656) (lf 15839592656))) (node (node (lf 14161191059) (lf 17046757428) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 1116994970222805044) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 693631311650439180) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521802424) (lf 8191075029336124031002) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073901723) (lf 94564442800156) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 1144050657277182010) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944780) (lf 8117459182130410602508) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490079) (lf 8117450185926272122912) (lf 3490079) (lf 3490079))) (node (node (lf 720663361889681550) (lf 139653278367772) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14027399367) (lf 1130491476929937422) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 972855590743687182) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227993) (lf 1044936275599540280) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286731) (lf 3440987) (lf 8117504242315940200504) (lf 286731)) (node (lf 1318945) (lf 139654620708892) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 137998239252494) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 8191345238716696985614) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 139648580173829) (lf 11476770955) (lf 11476770955)) (node (lf 3959808043) (lf 1144016571476688940) (lf 3959808043) (lf 3959808043)) (node (lf 12396644407632368042000) (lf 124809065988144) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 111830139851395718072385586) (lf 8117540251321749930004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1135007170716205110) (lf 14161240211) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 139651667558452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068439) (lf 7674539165976971395084) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024123) (lf 738675005445144602) (lf 1024123) (lf 1024123))) (node (node (lf 981886983952621714) (lf 819750793317302300) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810925) (lf 9298122895628379537484) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 8191327223218675843084) (lf 52232909938719) (lf 52232909938719)) (node (lf 3309861) (lf 8117540257918819696672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3457383) (lf 972891874627551294) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1116979577059967006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1022418280549646358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016041) (lf 7969687075554907602964) (lf 16712016041) (lf 16712016041))) (node (node (lf 774698310208405636) (lf 94567060471852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90671650296583557193433100) (lf 1144039661221216300) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698569923) (lf 5460875833932270125068) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 720658406972850198) (lf 8389599349) (lf 8389599349))) (node (node (lf 100615985504407) (lf 1116994971229945914) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 8412553067204515938358) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 8191075021639542636556) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139548160517701820) (lf 7674692296060883664922) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477261) (lf 6442876956) (lf 33537319477261) (lf 33537319477261)) (node (lf 1540256) (lf 1117010363385905238) (lf 1540256) (lf 1540256)) (node (lf 53332690051105) (lf 675618013592076302) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 7674692301558441803812) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171591) (lf 3408249) (lf 8560289168072744091736) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 8043744273325080887326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 124805307564064) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 6125057704176870785044) (lf 2056363) (lf 2056363))) (node (node (lf 11745222795) (lf 1135002772669693998) (lf 11745222795) (lf 11745222795)) (node (lf 34637904994343) (lf 1144016571610906670) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443482261) (lf 666609713886167052) (lf 16443482261) (lf 16443482261)) (node (lf 7986798679) (lf 82467533226006) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 17046741088) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 1144039661892304950) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610379350227) (lf 846753699786522636) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 8191327230915257237530) (lf 3178765) (lf 3178765))) (node (node (lf 18144022421519) (lf 963872580610506780) (lf 18144022421519) (lf 18144022421519)) (node (lf 125907840344261) (lf 139653278367840) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510223393) (lf 6125039686479826386958) (lf 6510223393) (lf 6510223393)) (node (lf 3391803) (lf 7231952430489609371686) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 9060122652) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 1144009974406823980) (lf 3288670245) (lf 3288670245)) (node (lf 14966988999) (lf 1130524463755657252) (lf 14966988999) (lf 14966988999)) (node (lf 15906676909) (lf 828743699457835028) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 125351036878853) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227708629008) (lf 1144040760867078190) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 52232641372183) (lf 6789077436038792790028) (lf 52232641372183) (lf 52232641372183)) (node (lf 8120901689) (lf 8191345243114743496726) (lf 8120901689) (lf 8120901689))) (node (node (lf 32437673631771) (lf 783713199668314140) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124557991190806554) (lf 8486484160886587736122) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 7969840193544191967244) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211543) (lf 7969840204539308245024) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798358) (lf 139652338728988) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4899528773) (lf 1022401787203895308) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 78069486714894) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490125) (lf 936852081955274800) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 8560280143281303289912) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 9150359766565317345310) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6107537483) (lf 1022405086275698708) (lf 6107537483) (lf 6107537483)) (node (lf 136904835916005) (lf 6936651393026784149524) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 783720902222528556) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 1144026467081486380) (lf 11611234443) (lf 11611234443)) (node (lf 1712273) (lf 1044959920468590648) (lf 1712273) (lf 1712273)) (node (lf 2007251) (lf 5903651740395191353366) (lf 2007251) (lf 2007251))) (node (node (lf 29139004497941) (lf 918836583665713157) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 139652607197236) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8559982881516640485388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 846761396367917082) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236557) (lf 981880382318559260) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 9298140910026889052236) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099679) (lf 5682263785514463297550) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375405) (lf 6789149506826970382372) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3359083) (lf 999917870841004094) (lf 106501)) (node (lf 88253503491431971867082756) (lf 8043600158137004769310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140365) (lf 1130524462816133142) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 6051252713483388846100) (lf 892971) (lf 892971))) (node (node (lf 918828891648401540) (lf 1135001672419213317) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238059478307602444) (lf 95663954493486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564352149) (lf 6124958620587021942796) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 7674566193072293806102) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145171) (lf 981896874993221637) (lf 118209782145171) (lf 118209782145171)) (node (lf 828762948696850582) (lf 9298077847537477845046) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14564384921) (lf 6936714439023520940044) (lf 14564384921) (lf 14564384921)) (node (lf 140204511772894) (lf 882790193923866650) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 51129237020685) (lf 17046077468) (lf 51129237020685) (lf 51129237020685)) (node (lf 4765294659) (lf 9298276023513268551766) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 8117243010447808053262) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 990882084149510180) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598023) (lf 3187075) (lf 598023) (lf 598023)) (node (lf 100617059360931) (lf 981871586628550686) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306155323533) (lf 1022431475360464928) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 8117306064141126238228) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 139649654775854) (lf 1140973581) (lf 1140973581)) (node (lf 34637770711055) (lf 9150503890549486485550) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098997070428668052) (lf 7231790286609372577804) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130791) (lf 7969822184643240591382) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 1135032458745249797) (lf 10268893333) (lf 10268893333)) (node (lf 16711622839) (lf 1144052856032034870) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 972854491231944716) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 8191093047033168429088) (lf 3293453) (lf 3293453))) (node (node (lf 52229017165839) (lf 1135009369000722460) (lf 52229017165839) (lf 52229017165839)) (node (lf 12027664485213765386246) (lf 139654620708960) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843875) (lf 7674566188674247294990) (lf 843875) (lf 843875)) (node (lf 3522875) (lf 891803990382592038) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 119852807454725) (lf 1384593) (lf 1384593)) (node (lf 7046832169) (lf 1116987273641361452) (lf 7046832169) (lf 7046832169)) (node (lf 14966939791) (lf 1022418281623388198) (lf 14966939791) (lf 14966939791)) (node (lf 7449927727) (lf 7969840197942238478356) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 126452897726516) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 100062001020980) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 7305586270103599759372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775325369) (lf 6789122479731647971354) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 1116979577059786780) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 1116994970223116346) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555702301) (lf 936825693676224524) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326231) (lf 891800691847708704) (lf 3326231) (lf 3326231))) (node (node (lf 122606352326811) (lf 1135026961187029020) (lf 122606352326811) (lf 122606352326811)) (node (lf 5436416069) (lf 1130491476795719692) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229092) (lf 8117396132835138928654) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 118753161887792) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 999902477678002236) (lf 1597573)) (node (lf 1335331) (lf 6862972508620426952734) (lf 1335331) (lf 1335331)) (node (lf 13758980235) (lf 1130524462681915412) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 5903651739295679725588) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 819749699241558060) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 1144031964639707180) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 1130524465366270012) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 6936669408524805292054) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 981886979388424197) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 1117018059967332404) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 6789122472035066576908) (lf 1777753) (lf 1777753)) (node (lf 8389566557) (lf 999883785980215322) (lf 8389566557) (lf 8389566557))) (node (node (lf 33537051025429) (lf 1116988373152940060) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148527) (lf 139651667722316) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587351) (lf 666610814337318926) (lf 17114587351) (lf 17114587351)) (node (lf 3522861) (lf 828752495148138532) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3285391) (lf 1044957166320730174) (lf 1155205)) (node (lf 774711505958748292) (lf 837756398552432670) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100344827939109294114947084) (lf 1130506870898262042) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133264657432618) (lf 6936696429023057936404) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961448974183116652550) (lf 95666437521454) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 819750796135940142) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832836805) (lf 7969633027961332547596) (lf 14832836805) (lf 14832836805)) (node (lf 2040053) (lf 8560009908611962896406) (lf 2040053) (lf 2040053))) (node (node (lf 7896026202252887867526) (lf 139651668025420) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986675685179542) (lf 8412697182392592056374) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 8191093036038052151308) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 990876586591371290) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280076) (lf 981884780365135900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161600707) (lf 1135026961187078234) (lf 14161600707) (lf 14161600707)) (node (lf 6510321753) (lf 693632411162066958) (lf 6510321753) (lf 6510321753)) (node (lf 3506487) (lf 8117540260117842952228) (lf 3506487) (lf 3506487)))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 8486285992611741450374) (lf 139648580714526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960629901) (lf 1130525562998865952) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 828743699055116308) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957261) (lf 102263507337268) (lf 5435957261) (lf 5435957261)) (node (lf 96218677297294) (lf 981880382721572910) (lf 96218677297294) (lf 96218677297294)) (node (lf 52232775721043) (lf 8117234002149041668108) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783959) (lf 8117414151631694954518) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 139653278654564) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628641944) (lf 9150503897146556252218) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9224371956933029675162) (lf 828739301411323916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 87965091364896) (lf 3260687) (lf 3260687))) (node (node (lf 52228882915351) (lf 112156629106716) (lf 52228882915351) (lf 52228882915351)) (node (lf 15503794375) (lf 1144052859119042660) (lf 15503794375) (lf 15503794375)) (node (lf 1859747) (lf 6936714440123032567822) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 1044926379994890278) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646761) (lf 138547525812252) (lf 1646761) (lf 1646761)) (node (lf 15637749927) (lf 819749696624312364) (lf 15637749927) (lf 15637749927)) (node (lf 122059750981774) (lf 124805710331942) (lf 122059750981774) (lf 122059750981774)) (node (lf 15839592656) (lf 936830091722735636) (lf 15839592656) (lf 15839592656))) (node (node (lf 10134659219) (lf 138547525812276) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 139650190983220) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 8191029985643268849676) (lf 135804653084887) (lf 135804653084887)) (node (lf 136904835801273) (lf 7674566195271317061658) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194820755) (lf 94561490010140) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548349) (lf 9150620990736868098106) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1044912086343729164) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 999887084515213344) (lf 3490077) (lf 3490077))) (node (node (lf 87421577519247) (lf 136347495694364) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047094345) (lf 1130524462145044492) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 882783596854099982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 972878680487870520) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 8191345264005464424508) (lf 1597575)) (node (lf 12013838499) (lf 783713203023888414) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 1022407285433204758) (lf 14698504387) (lf 14698504387)) (node (lf 15638241449) (lf 6936669407425293664276) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000833945388945089052676) (lf 918828891043889196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350181) (lf 1116987273641721900) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728659) (lf 138003473989694) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 8117261029244364079126) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1026922976333217797) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 1135043453861691444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900407449987498056) (lf 7305631306099873546252) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104127525053) (lf 8191183115727181119514) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569883) (lf 102258474123292) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685090977) (lf 1144050658485141580) (lf 12685090977) (lf 12685090977)) (node (lf 1144036915530088606) (lf 5903633721598635327502) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178801) (lf 990882084149395492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 122887) (lf 3424627) (lf 8117540284307098763344) (lf 122887)) (node (lf 1026915284316102788) (lf 1144016570537164830) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912724082829) (lf 1130524463084568602) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 7969714097152671875092) (lf 1941675) (lf 1941675))) (node (node (lf 10671497359) (lf 95666572099630) (lf 10671497359) (lf 10671497359)) (node (lf 1062944631225090188) (lf 8043618181331607306286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564237461) (lf 5682263784414951669772) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 8191093041535610290198) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 139652339130454) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 1116992771199860790) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 7969741114352389636108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 8117459189826991996954) (lf 3178761) (lf 3178761))) (node (node (lf 18144022454295) (lf 1116992771199516700) (lf 18144022454295) (lf 18144022454295)) (node (lf 55530505183301) (lf 9298276025712291807322) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321697) (lf 7674539167076483022862) (lf 6510321697) (lf 6510321697)) (node (lf 3227961) (lf 990883183661023270) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 1384489) (lf 1144050655398133790) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 124805576114212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941709) (lf 972858889278455828) (lf 1941709) (lf 1941709))) (node (node (lf 9731956877) (lf 117656804573236) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1135002771931267118) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 5903633720499123699724) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 990874387568115734) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942553) (lf 139654620815480) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 8486466146488078221370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 8117396131735627300876) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 8117396142730743578656) (lf 3227925) (lf 3227925))) (node (node (lf 34636696838159) (lf 117654187327516) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023044291) (lf 124805576613924) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 7305658328797149446158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 990893079265738800) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1812045835) (lf 819742002660163614) (lf 1812045835) (lf 1812045835)) (node (lf 1044936279962468516) (lf 1144014372453400620) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750395977) (lf 1044959919260631078) (lf 53331750395977) (lf 53331750395977)) (node (lf 958547) (lf 1044916484390240276) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 837769595309211702) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 1135009369000722484) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 6789095450437302304780) (lf 135804250415255) (lf 135804250415255)) (node (lf 9187586568371679461560) (lf 8560009910810986151962) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120409073868947) (lf 1116987273641295900) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064438813) (lf 1144052856300470330) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 8191246158425383026700) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 8117459193125526880288) (lf 3277089) (lf 3277089))) (node (node (lf 999887088878043286) (lf 1117019159478976540) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14564270279) (lf 1022408384407977998) (lf 14564270279) (lf 14564270279)) (node (lf 1108013067185963206) (lf 990869989521604622) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3277145) (lf 7969885253729721565240) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548875) (lf 3473755) (lf 8117540271112959230008) (lf 548875)) (node (lf 18144022470681) (lf 139654889177116) (lf 18144022470681) (lf 18144022470681)) (node (lf 15638077641) (lf 1130522263255973902) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 5903633724897170210836) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624254603) (lf 139648581017630) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 7896125292435443646508) (lf 11745468587) (lf 11745468587)) (node (lf 1712333) (lf 1022420481854636088) (lf 1712333) (lf 1712333)) (node (lf 2023669) (lf 8191327227616722354196) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 139650191630390) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 1117010363385823284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 7969687071156861091852) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007707) (lf 747682203760377882) (lf 1007707) (lf 1007707))) (node (node (lf 981886983952621706) (lf 837765192095219740) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570810909) (lf 1144031966787190860) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913153249393756520478) (lf 8560262104693537964044) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3211559) (lf 8191327234213792120864) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3506535) (lf 990906273405468734) (lf 1597587)) (node (lf 1351717) (lf 139648580354078) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 1022420479572934678) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150634525732254580904) (lf 8117261028144852451348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918813498284261508) (lf 1026915279751708677) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421238059478307651620) (lf 1144040760732860460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 5534662810227242549260) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 6936696430122569564182) (lf 8121131109) (lf 8121131109))) (node (node (lf 118208171548823) (lf 1135009369739460666) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 8486340043499488362550) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987383320) (lf 8560009903114404757516) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140204511772894) (lf 7969840201240773361690) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 51129505521677) (lf 125351036878876) (lf 51129505521677) (lf 51129505521677)) (node (lf 1507488) (lf 139652338810966) (lf 1507488) (lf 1507488)) (node (lf 53332690018385) (lf 7305586271203111387150) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 8117414159328276348964) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 963857188119035934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 1130506871300915232) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 738671705970737172) (lf 1663147) (lf 1663147))) (node (node (lf 11745353871) (lf 139649654046725) (lf 11745353871) (lf 11745353871)) (node (lf 26941189316623) (lf 7896125293534955274286) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854691524) (lf 6789068428839538032652) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798647) (lf 990874387568001046) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 17046437895) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 9298194941127789690934) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350219) (lf 76969975087116) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 8191345245313766752282) (lf 3195149) (lf 3195149))) (node (node (lf 34636831121431) (lf 981886979388424220) (lf 34636831121431) (lf 34636831121431)) (node (lf 15369609413) (lf 1117019159478976608) (lf 15369609413) (lf 15369609413)) (node (lf 106389051217826615441096736) (lf 720654008926339086) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440955) (lf 8117396146029278461990) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 102258473926661) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 837764092583641132) (lf 3825541157) (lf 3825541157)) (node (lf 14027382927) (lf 1044959919126413348) (lf 14027382927) (lf 14027382927)) (node (lf 16980484301) (lf 8117396136133673811988) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027071633) (lf 125353251864628) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 9298276001523035996206) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 6936651388628737638412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643491687329514818043960) (lf 6051252716781923729434) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 50029859676187) (lf 819741997224149020) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399648923) (lf 9150566947541339553850) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 8117414146134136815628) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227927) (lf 8117414157129253093408) (lf 3227927) (lf 3227927))) (node (node (lf 86441664369572064459407374) (lf 119853210615836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5436416071) (lf 1130488178260787212) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 990869989521489934) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539277) (lf 990895278289027120) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560289150480558047288) (lf 1138821)) (node (lf 10805829785) (lf 1144008873955655710) (lf 10805829785) (lf 10805829785)) (node (lf 1679563) (lf 1022408384810631188) (lf 1679563) (lf 1679563)) (node (lf 128108608659625) (lf 675621312126959636) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476885643) (lf 94561490010117) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 963864884700430380) (lf 11745452195) (lf 11745452195)) (node (lf 14027432137) (lf 124807186726972) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 6125012669280108625942) (lf 2007219) (lf 2007219))) (node (node (lf 10182728842672787832836) (lf 918836587625283642) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772796951) (lf 136347495694388) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 6051252709085342334988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 84666556481562) (lf 2056411) (lf 2056411))) (node (node (lf 33537319477275) (lf 95663954444316) (lf 33537319477275) (lf 33537319477275)) (node (lf 16980091067) (lf 1144034165810479180) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 5903624714399380570126) (lf 17114587355) (lf 17114587355)) (node (lf 3440941) (lf 6936723459416915230756) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3457387) (lf 1044953867785797694) (lf 172037)) (node (lf 88255274378863047984037892) (lf 9150404802561591132190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458639373) (lf 1044959918186889238) (lf 51132458639373) (lf 51132458639373)) (node (lf 811083) (lf 6125039689778361270292) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 1135001673158066220) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 139649654095918) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832787653) (lf 6789041407241773760524) (lf 14832787653) (lf 14832787653)) (node (lf 7852564533) (lf 7969714098252183502870) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782210711) (lf 1026932871938015237) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107986675685277862) (lf 1144026467752575030) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711885001) (lf 738667308863750156) (lf 16711885001) (lf 16711885001)) (node (lf 8389599329) (lf 891797393312825370) (lf 8389599329) (lf 8389599329))) (node (node (lf 51131384569877) (lf 837769590141796380) (lf 51131384569877) (lf 51131384569877)) (node (lf 5570601027) (lf 1144050659156230230) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 8191029986742780477454) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 999889283538468900) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598021) (lf 3219847) (lf 598021) (lf 598021)) (node (lf 127005875298467) (lf 9150566932148176764958) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306960629957) (lf 1022435873407041568) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693645) (lf 6789149498030877360148) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 100064484048948) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 1144026467215704110) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269451923604) (lf 7305577262904345001996) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130775) (lf 8117396137233185439766) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 1135032459349426276) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297257) (lf 7896125300132025040954) (lf 136901614297257) (lf 136901614297257)) (node (lf 122610245066907) (lf 990868890009862156) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 747685502295261216) (lf 3162383) (lf 3162383))) (node (node (lf 52231030448159) (lf 139650459451420) (lf 52231030448159) (lf 52231030448159)) (node (lf 12027736542807803314182) (lf 139654889177184) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876195) (lf 7969714093854136991758) (lf 1876195) (lf 1876195)) (node (lf 3309885) (lf 972868784883220518) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646737) (lf 9060483100) (lf 1646737) (lf 1646737)) (node (lf 7046897705) (lf 1135001672419278892) (lf 7046897705) (lf 7046897705)) (node (lf 14966907023) (lf 1130504672680280102) (lf 14966907023) (lf 14966907023)) (node (lf 15906709713) (lf 8117414150532183326740) (lf 15906709713) (lf 15906709713))) (node (node (lf 1812111379) (lf 136348368306228) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1026920777309929524) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 7674521151578461880332) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 6936696432321592819738) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 32437673615371) (lf 1134993975837704220) (lf 32437673615371) (lf 32437673615371)) (node (lf 1126003273486385306) (lf 1135009369001033786) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725987057693) (lf 972854491232059404) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375389) (lf 936836688792502304) (lf 3375389) (lf 3375389))) (node (node (lf 88521357582479) (lf 139652607197212) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973286981) (lf 972854491970469900) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 8191183109130111352846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260753) (lf 120952453578800) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1044938474622795836) (lf 1138823)) (node (lf 2617548835) (lf 7527055295275178770462) (lf 2617548835) (lf 2617548835)) (node (lf 1663171) (lf 1044959918052671508) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 6125012668180596998164) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217707533) (lf 837764092583575557) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550758539) (lf 8412697176895033917484) (lf 12550758539) (lf 12550758539)) (node (lf 1761491) (lf 1130525564877914172) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 693636810148102166) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 981886982408585274) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1135032458745249844) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 6936696424625011425292) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566525) (lf 6936804518712649908250) (lf 8389566525) (lf 8389566525))) (node (node (lf 51129237069845) (lf 1135002771930857500) (lf 51129237069845) (lf 51129237069845)) (node (lf 34638576148511) (lf 1144039663368699980) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967038111) (lf 8117234003248553295886) (lf 14967038111) (lf 14967038111)) (node (lf 3440943) (lf 846766893926055972) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1220741) (lf 3482023) (lf 8117459212916736180292) (lf 1220741)) (node (lf 8412490009117514285188) (lf 8486340030305348829214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939107644646129676) (lf 137999044558874) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941731) (lf 720657308400746516) (lf 1941731) (lf 1941731))) (node (node (lf 9961448981879765196806) (lf 819750798618968110) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304812884133) (lf 9150404811357684154414) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482329) (lf 8117206980551277395980) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 6125057705276382412822) (lf 16980549861) (lf 16980549861))) (node (node (lf 7896026205551489900678) (lf 139651668041804) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107986125593821334) (lf 9150566945342316298294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52233044189211) (lf 6789149493632830849036) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 999883785980330010) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663780156267462668) (lf 100062001020956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 139652607246426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555800609) (lf 6789095451536813932558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522871) (lf 828753594659766310) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8486322021408760414342) (lf 9150611968144450551838) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898132676) (lf 1022408385884373028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 846758097833033748) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 102263641554996) (lf 3288604689) (lf 3288604689)) (node (lf 11745443982) (lf 1144034163797213230) (lf 11745443982) (lf 11745443982)) (node (lf 48934106587159) (lf 8191020978444014092300) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783927) (lf 8191201127926667378710) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393365) (lf 1135033558995271782) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 9298077849736501100602) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 7305739392490930634764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 936836688792387616) (lf 3293455) (lf 3293455))) (node (node (lf 34636696870927) (lf 1117004865827602460) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023060679) (lf 1144050660229972070) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 738668408375377934) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 846777889042399280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7379454317793767374980) (lf 17046741020) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 8412535047308448284716) (lf 12416524453) (lf 12416524453)) (node (lf 122059750949006) (lf 137999849865254) (lf 122059750949006) (lf 122059750949006)) (node (lf 1933520) (lf 972858889278570516) (lf 1933520) (lf 1933520))) (node (node (lf 10403094675) (lf 17046077445) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 102261024309300) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 5903651734897633214476) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521933528) (lf 7969714100451206758426) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 102815008776331) (lf 819749693805658140) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504365) (lf 9298194943326812946490) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766861) (lf 7969876222341210996748) (lf 139103053766861) (lf 139103053766861)) (node (lf 3522845) (lf 1044923081460006944) (lf 3522845) (lf 3522845))) (node (node (lf 122606218076311) (lf 138546787385372) (lf 122606218076311) (lf 122606218076311)) (node (lf 7047159881) (lf 1130485979371716622) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 891790796243058702) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539287) (lf 990893079265787960) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3539301) (lf 990899676335603774) (lf 1204363)) (node (lf 11476983971) (lf 9150368773764572102686) (lf 11476983971) (lf 11476983971)) (node (lf 14698504331) (lf 1022408384944848918) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 693635710636474388) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 963864887317676076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1135001672419639340) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 138003608223806) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 8191048005539336503318) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 1026922978548154426) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 139654620708916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 7674566187574735667212) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548161054703836) (lf 846761396502233114) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888187405) (lf 112155286732828) (lf 18143888187405) (lf 18143888187405)) (node (lf 12617973920) (lf 1144052857508429900) (lf 12617973920) (lf 12617973920)) (node (lf 53332690051161) (lf 6124994650483552600078) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211569) (lf 999889283538354212) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3473779) (lf 8191327260602071187536) (lf 188423)) (node (lf 1368103) (lf 918821191845249054) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1130525562596212762) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859787) (lf 8117288049742616723476) (lf 1859787) (lf 1859787))) (node (node (lf 11745239183) (lf 1026916379263352837) (lf 11745239183) (lf 11745239183)) (node (lf 1062952877763674252) (lf 837765194645454894) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449493) (lf 5903624713299868942348) (lf 16443449493) (lf 16443449493)) (node (lf 8121147495) (lf 747680005676646422) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 1026940568519524357) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 139650191327286) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 8117315066942334484492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 8117504225823265783834) (lf 3227913) (lf 3227913))) (node (node (lf 18144022454287) (lf 1135007169977434140) (lf 18144022454287) (lf 18144022454287)) (node (lf 11953832472922519257092) (lf 1144050659424665690) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510288977) (lf 7969687072256372719630) (lf 6510288977) (lf 6510288977)) (node (lf 3277113) (lf 999890383049981990) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3383707) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 1144052854421422110) (lf 3288670247) (lf 3288670247)) (node (lf 14027415751) (lf 137999715647524) (lf 14027415751) (lf 14027415751)) (node (lf 1941677) (lf 990873288056373268) (lf 1941677) (lf 1941677))) (node (node (lf 10805715087) (lf 119852807651333) (lf 10805715087) (lf 10805715087)) (node (lf 1369121227842879528) (lf 139649654456366) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 48934106488855) (lf 6051207673089068548108) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 999881586957074454) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 139654620831864) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 9150548933142830039098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 8191183108030599725068) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277077) (lf 8191183119025716002848) (lf 3277077) (lf 3277077))) (node (node (lf 52228882882575) (lf 1035945568885194780) (lf 52228882882575) (lf 52228882882575)) (node (lf 15503909063) (lf 1022398488668962828) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076771388835266596) (lf 8117315068041846112270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375437) (lf 999900278654697520) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1812062219) (lf 837756401169678366) (lf 1812062219) (lf 1812062219)) (node (lf 1400875) (lf 837764095133827116) (lf 1400875) (lf 1400875)) (node (lf 12396644407632368042000) (lf 124806918242352) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958515) (lf 8117459186528457113620) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 139650459451444) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 6936669403027247153164) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531562716496056) (lf 6125057707475405668378) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120409073868939) (lf 1135001672419213340) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 963882476886474828) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 7969930265536739541004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7969930276531855818784) (lf 3195173) (lf 3195173))) (node (node (lf 999887088878043278) (lf 1135033558256893980) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15638012103) (lf 1130494775464869902) (lf 15638012103) (lf 15638012103)) (node (lf 1108013067185963174) (lf 999877188910563342) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342681) (lf 8117459206319666413624) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286739) (lf 3490139) (lf 8191327247407931654200) (lf 286739)) (node (lf 18144022470673) (lf 6420241643651337650206) (lf 18144022470673) (lf 18144022470673)) (node (lf 15638143177) (lf 1130525561790906382) (lf 15638143177) (lf 15638143177)) (node (lf 13282196222757367775272) (lf 6124994653782087483412) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10403045515) (lf 139648580173831) (lf 10403045515) (lf 10403045515)) (node (lf 11611234467) (lf 8412634126500250615852) (lf 11611234467) (lf 11611234467)) (node (lf 14027432081) (lf 124806918291512) (lf 14027432081) (lf 14027432081)) (node (lf 2056437) (lf 8560262109091584475156) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 139650190983175) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 139652338729012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 8117261023746805940236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 747682204699901978) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 918829986595848220) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570745373) (lf 981896875395989580) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070935) (lf 8191345237617185357836) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 8560262115688654241824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3539303) (lf 999913472794427454) (lf 1597603)) (node (lf 55528894275619) (lf 6863008537417445982238) (lf 55528894275619) (lf 55528894275619)) (node (lf 51132727140421) (lf 124804636590102) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 8191048004439824875540) (lf 893027) (lf 893027))) (node (node (lf 7527046280383705464964) (lf 1035922481355735084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 1144050656337657900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832836819) (lf 5903597691702104670220) (lf 14832836819) (lf 14832836819)) (node (lf 8121131061) (lf 720658407912374294) (lf 8121131061) (lf 8121131061))) (node (node (lf 118209782161559) (lf 139650460065850) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 1144016572147777590) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 6125057699778824273932) (lf 14564384969) (lf 14564384969)) (node (lf 17114808566) (lf 8117414153830718210074) (lf 17114808566) (lf 17114808566))) (node (node (lf 51131384602653) (lf 136347495333916) (lf 51131384602653) (lf 51131384602653)) (node (lf 12617973920) (lf 9150611998930776129622) (lf 12617973920) (lf 12617973920)) (node (lf 6510338137) (lf 7674521152677973508110) (lf 6510338137) (lf 6510338137)) (node (lf 3424565) (lf 8191201135623248773156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 9150548917749667250206) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306960662733) (lf 124805307678752) (lf 130306960662733) (lf 130306960662733)) (node (lf 1126029664382959786) (lf 6936714443421567451156) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 6420178585566483398790) (lf 139649654759470) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 8043699246124900122670) (lf 34637904994319) (lf 34637904994319)) (node (lf 990910679371776148) (lf 6936642381429482881036) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986667575) (lf 828744798969462806) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 17046757472) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 1144040761403949110) (lf 12416639145) (lf 12416639145)) (node (lf 122610379350171) (lf 891789696731316236) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 6125057710773940551712) (lf 3244301) (lf 3244301))) (node (node (lf 52229017165847) (lf 102261024309276) (lf 52229017165847) (lf 52229017165847)) (node (lf 8412634141899923931268) (lf 139653412601952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 6936696425724523053070) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 8560118003799113007142) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 102263641554972) (lf 1646725) (lf 1646725)) (node (lf 7046766629) (lf 918828887084269612) (lf 7046766629) (lf 7046766629)) (node (lf 14966988943) (lf 124805710217254) (lf 14966988943) (lf 14966988943)) (node (lf 16980484269) (lf 846758097967349780) (lf 16980484269) (lf 16980484269))) (node (node (lf 936836693155233932) (lf 125353386082356) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3691421747) (lf 1144050656471875630) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 675616914080448524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 6125039693076896153626) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437539397651) (lf 86867861291036) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399583387) (lf 1144034164602519610) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 8191201122429109239820) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277079) (lf 8191201133424225517600) (lf 3277079) (lf 3277079))) (node (node (lf 88521357615255) (lf 1035947767908483100) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286983) (lf 720652912837263372) (lf 5973286983) (lf 5973286983)) (node (lf 130307497435301) (lf 999877188910448654) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 999902477677985840) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 882808885621538876) (lf 1204357)) (node (lf 10805829777) (lf 783713200071098398) (lf 10805829777) (lf 10805829777)) (node (lf 13758980291) (lf 124804502372372) (lf 13758980291) (lf 13758980291)) (node (lf 16712016103) (lf 8117243013746342936596) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624369291) (lf 94566925893676) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 8412679162496524402732) (lf 12550791339) (lf 12550791339)) (node (lf 14027432081) (lf 1022431477239513148) (lf 14027432081) (lf 14027432081)) (node (lf 2056439) (lf 693636809208578070) (lf 2056439) (lf 2056439))) (node (node (lf 10182836929063844724740) (lf 963872580610506757) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 138546787385396) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 6125039685380314759180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 972862187813339162) (lf 2056379) (lf 2056379))) (node (node (lf 51129505521691) (lf 1026916379263352860) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980091053) (lf 1117004865827766348) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 6124985643284297842702) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 747687702258040868) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3506539) (lf 999920069864292414) (lf 303109)) (node (lf 88255274414891845003001860) (lf 9297978755151535980574) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947140) (lf 1022405086678351898) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 720657307461222420) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 139649520541740) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 6863008546213539004462) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832787605) (lf 6936615359831718608908) (lf 14832787605) (lf 14832787605)) (node (lf 16980582645) (lf 8117288050842128351254) (lf 16980582645) (lf 16980582645))) (node (node (lf 6715326495144419672198) (lf 1135019264605519877) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986675685277846) (lf 8412679167994082541622) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711884953) (lf 7674584201973245181964) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 936833390257618970) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569869) (lf 918834384642424860) (lf 51131384569869) (lf 51131384569869)) (node (lf 13356277955) (lf 1144052858179518550) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 5903651735997144842254) (lf 6510338081) (lf 6510338081)) (node (lf 3424567) (lf 7969930278730879074340) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 127005875364007) (lf 1144034162723471390) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 1022438072430329888) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 747678906165018644) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 100064618266676) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 963865984212058158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269854576788) (lf 7674512144379207122956) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712130743) (lf 8191183113528157863958) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393367) (lf 1135032459483644004) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 918836585008037946) (lf 16711622825) (lf 16711622825)) (node (lf 122610245001371) (lf 999876089398820876) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 747685503234785312) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 963882476215304220) (lf 17044242358287) (lf 17044242358287)) (node (lf 12027736550504451858438) (lf 1144040764490956900) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892579) (lf 8117288046444081840142) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 990883183661137958) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 125351036682245) (lf 1384601) (lf 1384601)) (node (lf 11342766245) (lf 139649519878188) (lf 11342766245) (lf 11342766245)) (node (lf 122059750981830) (lf 1022420480646676518) (lf 122059750981830) (lf 122059750981830)) (node (lf 15839592656) (lf 8191201126827155750932) (lf 15839592656) (lf 15839592656))) (node (node (lf 1812127763) (lf 136348502523956) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1116992771199516724) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 7969669056758351577100) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 720660606935629850) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738740763) (lf 139648580173852) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 139650459762746) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718491165) (lf 990868890009976844) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440925) (lf 972865486348337184) (lf 3440925) (lf 3440925))) (node (node (lf 122606352326807) (lf 125351037239324) (lf 122606352326807) (lf 122606352326807)) (node (lf 7047028805) (lf 990868890479984652) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 846754799432466446) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 122052099424304) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 7969930291925018607676) (lf 1204359)) (node (lf 11208532131) (lf 7895990176750040891422) (lf 11208532131) (lf 11208532131)) (node (lf 1794251) (lf 1130488178931875862) (lf 1794251) (lf 1794251)) (node (lf 16712016101) (lf 693635709696950292) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 837764097616855084) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1144034163662995500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794259) (lf 124809065988158) (lf 1794259) (lf 1794259)) (node (lf 2056403) (lf 7674539171474529533974) (lf 2056403) (lf 2056403))) (node (node (lf 47832447049751) (lf 102261024309253) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 139653278367796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 720652910354235404) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852565098911132447113276) (lf 828746997992718362) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537051025421) (lf 139649654046748) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576082975) (lf 1144040762880344140) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699579551) (lf 8191020979543525720078) (lf 140202699579551) (lf 140202699579551)) (node (lf 3457327) (lf 90164114620452) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3359091) (lf 8117540278809540624454) (lf 1351813)) (node (lf 1026913085091496068) (lf 9150422816960100646942) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114897932) (lf 972862188551864346) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056429) (lf 7305631310497920057364) (lf 2056429) (lf 2056429))) (node (node (lf 87420906365067) (lf 819750798753185838) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884109) (lf 1144014372587618350) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832836757) (lf 8190993956846249820172) (lf 14832836757) (lf 14832836757)) (node (lf 2072821) (lf 738672806421889046) (lf 2072821) (lf 2072821))) (node (node (lf 7896026205551422750854) (lf 1135024762902249558) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 1144034164334084150) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 6936723446222775697420) (lf 51133398278171) (lf 51133398278171)) (node (lf 3547567) (lf 1044919782925123610) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736230924) (lf 1026920777309929500) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1144039664308224090) (lf 1613893) (lf 1613893)) (node (lf 6510321745) (lf 6936669404126758780942) (lf 6510321745) (lf 6510321745)) (node (lf 3178809) (lf 846767993437683750) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447494) (lf 1144039660281692190) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707800064226900869260) (lf 1022418281489170468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 81368021598228) (lf 1941733) (lf 1941733))) (node (node (lf 5436088337) (lf 112155286732805) (lf 5436088337) (lf 5436088337)) (node (lf 11745411214) (lf 1026916379263762478) (lf 11745411214) (lf 11745411214)) (node (lf 52232775721031) (lf 8559955859918876213260) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 936831191234363414) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 139653412855910) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 1144026468021010490) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 7674674273965792755724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 990879885126139936) (lf 3178773) (lf 3178773))) (node (node (lf 52228882915343) (lf 1135019264605519900) (lf 52228882915343) (lf 52228882915343)) (node (lf 14430036163) (lf 1144052859253260390) (lf 14430036163) (lf 14430036163)) (node (lf 57731139018789) (lf 8191093037137563779086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 101159230963760) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 17045880839) (lf 1138699) (lf 1138699)) (node (lf 15637749925) (lf 9150404810258172526636) (lf 15637749925) (lf 15637749925)) (node (lf 122059348295822) (lf 1022435873809694758) (lf 122059348295822) (lf 122059348295822)) (node (lf 1900752) (lf 990873288056487956) (lf 1900752) (lf 1900752))) (node (node (lf 12013707411) (lf 17046741044) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 1026922976333217844) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415303) (lf 6125012663782550487052) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933496) (lf 8117288053041151606810) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407194820747) (lf 837764092583575580) (lf 120407194820747) (lf 120407194820747)) (node (lf 33539064504349) (lf 1144040761672384570) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353229) (lf 7969885229540465754124) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 7674728328156437577760) (lf 3408159) (lf 3408159))) (node (node (lf 122606218076303) (lf 17046437916) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490512069) (lf 1130488178395004942) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 936826793187852302) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 999900278654746680) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335435) (lf 3408231) (lf 990900775847247934) (lf 1335435)) (node (lf 12013854883) (lf 1144009973467299870) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 7305604288900155785236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017453136398098436) (lf 981879282806915077) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350157) (lf 139649520238636) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134467) (lf 127558583386174) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 6051252714582900473878) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 1026922978682372154) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 139654889177140) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498008) (lf 7969714092754625363980) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1139548161054703804) (lf 7231970438291049119770) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537319477269) (lf 117653515960348) (lf 33537319477269) (lf 33537319477269)) (node (lf 1540280) (lf 9150566962934502342742) (lf 1540280) (lf 1540280)) (node (lf 53332690051153) (lf 675618012652552206) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244337) (lf 8117396144929766834212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3506547) (lf 8191345275000580702288) (lf 319495)) (node (lf 56628540203047) (lf 9150503881753393463326) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 1022407286104293408) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 8191075026037589147668) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 1026916381612605486) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 9150422825756193669166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482309) (lf 6051198665889813790732) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 8117315072439892623382) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 139652607549530) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119913) (lf 9150611981338590085174) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584816600607743361050) (lf 8191102043237306908684) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 8191291202118238208026) (lf 3260681) (lf 3260681))) (node (node (lf 34636831121435) (lf 139650190983196) (lf 34636831121435) (lf 34636831121435)) (node (lf 13758931139) (lf 1144052858447954010) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 8117261024846317568014) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309881) (lf 1044926379994775590) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 94560953008133) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 783720899605282860) (lf 3825541159) (lf 3825541159)) (node (lf 14966989003) (lf 1022431475628900388) (lf 14966989003) (lf 14966989003)) (node (lf 16980484325) (lf 999880487445331988) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 119855827861556) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 9150611976940543574062) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641470487) (lf 6124994649384040972300) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121032793) (lf 8117459187627968741398) (lf 8121032793) (lf 8121032793))) (node (node (lf 7969822190145161576596) (lf 139654889250940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 1144031965579231290) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 846753699920838668) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293461) (lf 846764695037116448) (lf 3293461) (lf 3293461))) (node (node (lf 52231030431767) (lf 1117010363385823260) (lf 52231030431767) (lf 52231030431767)) (node (lf 8486466154191170060422) (lf 675616916563476492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132933) (lf 8191102044336818536462) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440973) (lf 1044936275599491120) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9597722763) (lf 963857190736281630) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 8412553061706957799468) (lf 3154485291) (lf 3154485291)) (node (lf 1513254010118275088) (lf 15234220080) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 811091) (lf 7969930269934786052116) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1035927978913873974) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 963882476215304244) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 693631312589963276) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121530463204868280) (lf 6789140494130157486106) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 837756402512576650) (lf 139649519812636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860061) (lf 8486466156383682871372) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034719) (lf 8117504218126684389388) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227941) (lf 8117504229121800667168) (lf 3227941) (lf 3227941))) (node (node (lf 999887088878010510) (lf 139653412601884) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027399365) (lf 124804099604494) (lf 14027399365) (lf 14027399365)) (node (lf 1108012517094375590) (lf 8191291195521168441358) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359067) (lf 8191246182614638837816) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p29330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c34386f902b60e9a4a9c68f0d0e254c37c852f12a64434602c6750d0e1a3c37b86210c463014634c0e507493016385912092a7443433882790c42183c379835118d20d2c33a870b0c86254c89080df17860b542e0825715c2301464c82cb18f131a61a886710c4209e4886870b0c861c3c1cd834b189219d45b891211686037c1c982d515c12ff65fe8c69058e31d28a4cc8118ea0b146015145a0be1eb239fc52500aa1cfc3fd513da27a1cf23fcc7f9227b21043f5513580860b623bfc8410efd44864a8895300e9443630b8670a1d3037c03a41858a52142a0c1c185003a060a868c28106fa0d7a867c335065a03ec0a781309637098c11544cf882e4342263c4c70d16133a589c70d082e1cac3498550960b44dc2ab8647094a128c145828700512bbe17a82f3081d1c9e385872694d71c14175816f20ce14ec3e5c7cb0fa22022511c70b0da21c9a477c6c722691fc638690ce86db0db48a24729a2421c9a1b6c36d16190dc642387f086db0db458487050e522be458e86490c7618dc2af865b0cae2c04589872708161aa434a86d306d22c141b9913b21961c5a1b6c72915f22c74886863b0c6e23bc47685890b222c14511836d1636196c32e8b0114d61c9c89e86950daa0dc4577910f0a8e05f408b89a70152025c678436d8e522be4886863b0c6e0e341b6854721d1411624b9044a11b1c1c0b5856521191ca639491458cb22c6a898c7d10f951ca639491308f631ec4411c83510451ca6383837d0e52217442786490cb6195c5808b130d521c5c89ec5691619435631990d50f8d1ca61be87c10e522c2489e8b1ca27f0e441d1513d850245145118591227e44f45775145850218dc8a291478e0e0bac1ca835a8e531f04140837d0e0e18dc3948a2302de415458e914595de1b5439347298c6e2c742cc8728a2870f742fd5141a0fe213a89fc7070c7218dc82a81610ab21a4c395513d8c6e411a89dc4930afa14e289cc70702de15fc29e51378c7a1a6c2ab5135822e0c72899c18f03423872870c70f21c144c632e8a6aa25f1214238512d880201d2873c411092e15c42ab50518e1e41341b7905105e60bd4873512b8e7e0152826c70f0c8a0a4c14a904c8f7721043dd47bf901a1efa894c49309cd449e2fc8624a24b196c33a47398e721e2a891c65b0cdd448634a8368905b20b431950e98e1e1c8c390863b21d1447e32e911d882e191a209c70f0d3e0bcc17a84130ab1214638785530d3e0dc2399c73310a1446e1768798a2330a3c3235117818a11ca88ac68d0d3e13223ffc85d0ffd444e0368071042144461ee9048a21b1c3c886480f822e3b7239ac735101d443e07d8136a21b1ca458e510b8d6e1322884c6590e3d441e38782ed06d1441638782ed06d5440e24c849b005144063878370a1ff045c1cc823f1d7943f63878728a1f71c3c0bc90dc8a1f1b6c09683348a13143c3498508a1f3106420a80288beb172c2fa50f78b9e0f7436b85fea1eb1b4c39250f384e609bc2f550db8cb2436a878c5cf0ba6094a415c739105618ca877c7e310221e42876c6090ce143ae387836ca1d31a341b448078e6a201a400c8531001439e20e8412a1cb023c0bd8413883600a2207c413081e00a2871c025030143861768370a1bf17442e98028a1bb12742c585588fc320d43f050db8e1e1adc1c6871ea1b3031486bc28f05a920862e6866321611e6636d812d065d1cde39b87988f2b1e544238820a1ab20d441650d385060bac1b150d1893a1542867c6b70ae61c72866c53908661ffc42e87dca1971ffc864c85d109d1e5e41a8796a18f0d0c02a87bd0e7f20cc39f50c5806e09bc10b8236a18703e407b86a0a18304bc36d8130a17f00d41788112a0931b6482450bd8b7a120285dc03502aa01d285cc5f907fa428a85bc217046942d60238285050e094a859cf6b07d23dd2858c70f0512191a857c26104ce3d1a851c047214542b6023827100e942ae1348340a15303d40aa8112a14f1044323477d8efa0b6a852c06d00d60164851c255004e0f7a850c04907fa01d284fc5cf0e161b44350509d81ea044a84dc0a3014a19a415c40a38066028a3bec79d109a1df284ac0472129425e1379096a1330e6c7f05097808e085c12a509584aa004403a47d590961f52849c70b0f871b2439341e586c607943e188530eed4246381908f0a7a0d743ff867d0e72213c38b508f8e061f043e487390e6a213c403853b0a7a19ec3148716a0e31c1c205816b20e21ce43e087ff211b0d84340853ea0e31db43ee90710365422e384865f0d6a1c7a844c34f06a201d2843c83b108e1f12842c17920e5420e3c687df20ba18c421a50798ae641e2840c17302ee00a283fc85d0f81091e1778347048e0cb283ec24905ad41ee106812303fd41e62c790778e1a125c2a85075825a0802825d04b0ab141ce387828907160db282ec65520b941662e486ad0c9e4162838c5c3086541be38486670d6e0e3c38f506d8b9a17a2835c76510821d42834c6db0d41419e0b78362a0cb1c3424e8587082e1542831c70d093a161c20b8558a0c317341e285eca0bf214c3e1505d812e0aa282dc2e906b5416611485dca0af1c2c394505585d60d82829c2ed05e60952828c5570d3e0dba827c097036541362ab904b8946129401450498b9e093c2ff50478daa1caa822c5730aa1) (ReplayFast.packedGroup 6 0xa27b0d0171ec216f47b150178b86170480b516f850a037c07182d3212e0aea8b6c043008e0b4a89ec5cf049e44f28b5c6b122d3185c37a51678c9e08a4152516585da143a8b1c705177d450e36685cf0c1e450a8b0c5d30c7e08dc15d48ff8d6623fa8afc6cd0a161a2c37c515d8d9a1acc8adc5290df12476010841912391bfe24a84ca8dfb1bf434286fea2b335bc73b819d1ee1454e0c4819d1a0d45460a8814f0df1453e35984ad0d4142d62068472a0a71acc24b86a09ebb3d740d081a519a93d76744819d1b0d0d363678623069a1bda7a5cf4b1c7e0bfc7ae4fc380ba006411b4f8d9a2e38d40d58f709e8f011402383349dfb36bc65381911b19349e6e08d97032232da63ac015002e0602447c4850ce91f0e24586748f831884244866e8a6f019c032805700c2018c63a87c30ce2183c693888f061a1f0c8498c75007217a477e8f4712a2018403280630ce2183c033909500ae349c300909305a209f432289270d5217243298703120a23dc4ab82e70d8a08a42ed914f102e217442387c1106e215482a86830e2e058429b84910ab6155c49f4f4780ce019402b806100c61f0c338860f1a4e31b47a34efd8f86424c63688ae9a4f0a3c168909520a61b3c1a590e1065e0e94469c1e70421225e2e5866b0d8a225a3e1c30d0f8623dc18687c3007217a44a88c75061a349c44788d30f86015c00880651f1a0c2c12888c71dfa455411480371f1e08fc4ab4f8d861a31d4693888f11a60a6418687c3120a3d1e1a58e4387220e7a469c7c31c86231c69388d31dfb0e4c4934e438f86231c3e18d270066015c009803700ca019c7218efd072e241445788850d9e0d2c15d88bf221a191485a8333025a07bc0f6891c9dfb1f0c4934e438f86234e6938e42912f08fc2f9488f806600dc1b982bf111e234c1c188969d6b050c86347398e721f02721c0390bd22544338910d0c023f0c4ab4d2780ae0194008915104a2455401b803322a600e42f487c3120a349c457838311ed349e02b8065002209444578035006600dc46388f712a2255c114823f1f1e3e347218d270732221443a8191033a3bf47a381e707363ad41888f8aa2af3e3c1628dd4a2ab173c89e515385120aea8a8c6cf05da305c129860f0d661c028a7c5c91026176c8a6c6010ce145263d4878f906a1e3a82dc191185d3ba67748e2f03223442773c28320b538b67738d0f032238b289ec60f0d9617f2886c60f0ce1405635986f6a01f40542eb900e9ce300d401980391ad339c47b4819d1ad143568648d1503223bb2864c189033a33f27e1c64b0b921aac38180330072249c7e188c705060ba41ad84090f822174409884f0bb21c5c2ad842108b624ca843c4ed0d413f0e49388c705060ba41ad866b21a9326617b86a098f31c1c141839306b531d6849895e98e30c1440cc819106a1ea2636c033006e31a614282ba8f1b205c423878c98bb1e5c3e34c59a10e1a0a60cc22918b1305e1a5832c917f0d2c1d24725806e00e47c58fc70bae3f0a2cbc5970e491c061a586cf0ded17a62e686b10c2e17a2186c30d006600dc33888bf0c8619d415d84850e1624cc380895e97fb14a428347018c9a00d401c86010e161a5c34384cd0ab622bc35485c90e161c0447b838304521c5c5fa85da8ef720d440c420b8902082c3f688330ef51cf6420873d00a92fe6240913d00a92fd640b884710a924860a78074861b0c3433a48ff8a5e1be2479c8f3180e2fdc28081bb17e923ce0e181bd182e140461e48e798a630c45fc8501039e3062460c7f70ec3212c3b0483990a620e4341430d917e23cc338860f11ce1a3c343830d0df2122c62e834b008e190c02182d30e1e2ff449088c111fe0e4c8a44bfd808e190c02182d30e16232c02380430e162ff411f890898bb1a3c34390890df11d664268758983f1a0c38b90c9106d2c562b18b9295ef29bc1bc8a8294ff0fb4292430d89160c3249dc7a3101a1d52186c6f30c1e188c30086a90b921c2c38086990d1e190c294852f00ea0114021804714fe0b4c19888cb1212256433586c5047e17cc6368c1f103e0c3442988390d06124c49d4a7f8e1a1c2c4a049a581d6046a47ec2ff14dd23ce338862311ce19d447988fc92a70544097494f8f761e7a48ec3df08ed23f634786870df223f4634807502b60e92479c67511ce23cc1a588fd0c86247416a80df21112476385870f123a2dec1c98ae8923b1c2c5a548fd8e162582479c6710de619d43078623117e1754473864306a20d2c479891d211242b4021895512060b4c47e88c2923b19d432180e301ca037c15d90c519020b4464c8c751892300c2e082c515b523ce2ea823b229622b448e88f28f5f211c3d7494d8d5a20ee423883b0d051e9642987a48e9b212c3a6494990461f1a48fc39316951d164268744923b08a462e488f86fa0de444748fd847e31d245fd10d11ce22fc311867091cf1a3c34386210cde100c37a48bf962a31e44a986430e1e19d4338860f0de6253445f88e701c60af447e8a7f15ed23f61bc89a491cf239c844891d06f22392473c91f06f2239a45fc6430696253c84a8c71229a010c4a488fd05a608fc45f514d8d2e1a1c84490bb0072132a4a7c0e5074525364a6894f2297122c03a4c0581ca01d258acc791809269658a837f134931e64a98c7894ff0e0c53f4c7986a2)) (q (ReplayFast.packedGroup 6 0x4402918c36b0d2a1c9a917c7490eb948b61479100a457102c21a52298ffe1db2913c0fb026148961738318a4470bb43505221844a0edc2f6521f8cce48761c7871ea4371b5c1ee85faa43308a435685daa42f0de441e52038d9e480a90ac38b2379484e35b871ea39f0e348e691cf0e3d484636a8726a41f0d2c35786f8a41b0bbc129520b86964572904c2850c8d481e0b78360a40b08a418252038d660d2c37c520186ca1a828ffc40b227147f687c8646a3f70dfc0b591d6a3f31b5c35051f78c5a14e28f5c6ab0ca647aa8fac601112d46663559198a3e7194486551f1829604ba8f7c6d70bf947b6362823f112e1ec63d88316a3d70e0c38b51e98b961b1441d44e78d82045c249851709ce454a8f3c29521d5139e8c284e6a28f0a041be9146a3cb06ec0df8ed88e831d04427473d8e7a1d42477c2eb11dd478e1d784caa3c31a0c27351df822e44a28eec6450579476e08b86c722514766175835ca3af423c1ae51d582a204d28e9c27104ad4746035806f0421473e31d8728a39b1a1439351cb8d720fdc1e351c98992131c35c83c6a38f1254264503989ba40e24a7c3bf09890b8e4a782e2a38b058c1ae42b5856a191a8e1c14d025d47061748360a37f0a041af51bd85120da28ddc28106c146e61498295220546de04180a2a36b056403a51b38aca14f28d1c6cb234546c642c91af8ee606ca8d6c3dd08dd46ae82286390fe146a6368872a8fd71f443f551a7803e0bda8d2c55d02ca413a8d1c60b0bf54686403853a8d071fcc341519f84e609428cec21f04a1466e07d90c0a3330e1438b51978cbe1ad438e43c38cc20f0c836519586e61c5a8c9c8070d05464604380c6a31f1acc29686f8a31b03ec8c5c14f025d462629486f4a30f0b5416b828d04a946161b88802a30718a438b518182aa044a8bfc28f06d145f6865853ca2f70ba41ae5179a186044a8b9c0550f460b82806c6e30dbe4032821d043200d432e8658716a2c3125c2b883c509891d863b08730a2a715742058830a27715c483b504f8412413a869c6610d720f1483650d18cca15d438e50cf8da61c9a390c6b70e41410e3709042a19b19942bb871ca193124c2b1840b0a7142f613490c6a1371abc37b508d81f604ba838c0550f460b8a833c49d0aa141563258716a0a71b24395504b875e0f7a773c56520e1305e0209172960b1c345824b1b8e0a43320f2c70703c9022e021808a923b17348b048f3802a2472473c8f311cd29ae205908c934b0e54535485d9e8e433a429c70d20952136019909a8e531c2c394484b87e242f2423c70720cd21163869052908306848a9483f833e432241ec7071dcd20de01e89a48b2f1c2c2cb42bf8cba0afa41ac2ed182d20ce38390d090631c1489d482d805e2c6a40ac39321a50d7e383835e8bb317242ec422d805e08b2117c02f045d08ae017822a877b00c41de409d8056027204cc02b0131026e015809a813f00ac04f411d807a047208dc03d0235048601e8120823f00f408f4119807a0462087c02d021d02be01d80ae816700ec05940b1807602c205ac03b0169090e01f8242848b00fc1224241807e0902088c02d02210436016810c90231c1c82a43cd80820f321e5c04107950f3e02083ce8be7172c2f947ed90a620523a0c85d0e811e2641987888f0320cc3c0474990661d223d0c8330f411d4e41987528fb320cc3f647d790661f62005c84100151e1e42087868ecb21043b2475b90821d6a3e8c8410fad1ed63e887b48f571f443d547938fa21e4a3bac7d10ee91fce40887f28fc720443f1477990221de23b9c8110ee520a641a882c902f211c42247a7908e1e9a3fec847102d1f3e3e787fc8fb71f3c3ed480d901a20a23e6c80d0f991e8e40687a28f0720343c147d3909a1f4a397c84b0e5d1a0e41f8682905f20f43414741906e1a0a319c8310c651cee417863280ab1d0402a47318e760152005c73100150d6e383835a86c71c1c1b1435d8e0e0d721b0c70706c11c5e38187168a7b1c1429e45418e0a150229cc7050a7114ee382853a8a7f1c1429f45db8b92176a2eec5c90bb945de32e87c292a701144a950b5890a42d2447c65b111d0c36384830c899f1c342675175850a0b52884c70922112c4e2c68b12a1eb1c2c87a50c1808a4302879c5cd21e5443e022910ea1bb1c3486e50b784de42da854c035215142e613990b8a13b00d484e4251808e0942129c04704a50956023825484b3011c12c43df80920f7a395c70b0e55411e385904684af011c12b4235806e08d22aac70d0aa9154e38685528ab31c342ac45518e1a15422abc70d0aad411638690448e431c2439040a9806602a2052c0330149088e2e98222876b17441da4113806a044a2ffc5cf0bfd04c60228130826701140994137808a04da09ac0450269031e02180c6814f00cc05340ab806602aa097c045025d17ae2e685ea8bfb173c2fe45fb8b9e17ea119c037046508ee01b823a846f00dc11b4239806e08e21e3c039078d0da6387836886d71c3c1b5436f8e1e0dba2f6c5cd0bd91c8e38487228e3f1c2438f471d8e121c728b1c70322c5439e38690e69f8700dc7e145e98cae17a2636c65d18d944de3869136a1e3011c878472f8e5e002a8b9c0d907ca2fe27e9c3111fa5022e06380890116191a8b8c5470305405e66d8e0503223a2a7b1c49f0942) (ReplayFast.packedGroup 6 0xd403b8f6f096242847b583e309763da204fc09300ee3dbc083809f1f1a04242598f6882130f8c1f58f6b1eda042493c4111a4be4282084c585048a027c04981071f1a04447a78215053a013c026804b00a601e4162874f105a08b408483b90776002c3a3809c822301dc7b784b107c2011c1398075002639c41f183eb24c23dac7b68f730bf20f7c26884f908ca3a9c9328dc8813f09142c2829d09621464088809f1ed60f8c7b4912d008a010c7538dc901d601e4282411180a2013c00180070959027e2c282450962012414e8519225a3da41f08075001e004c03b8f6f00a2013c029809f0eba0434088800101d603b417f80991d4e3bbc7ac874709f21bcc1a9877f02620f7c191822d03e617bc7a783bb0c0b49bc6e4409f809e014c3a48781013e0eec116451980a2014c13982791e9e3d6410a82ff022249c411542458b0a0a7404980771ede0144027805307c23dd485983ef1ed20ebc25d84b31c6a3e3412287470132027c0008003083e04341e3875d0baa1e041164245812601dc7b783ef1ed212cc25d8f8d1c6a00e4258805100a60f843ad8787021a04440748001000e03ac17f85191d4e3d6430284f9215a04cc7a7830b0489161614e85851eea42cc1f983ef1eda3da406f8dc900f20ebc1f085190baa121c1e3474f809e014c3be45858b0a3da41f5848b1ed9161614e8585000201e46e480df1eda183604980771ede014402784bb096638d47c68f71021a10ac3ae8749013d1616035829d012601dc7b784b100a2013c6238c49097612a425984b90a0a38d47c680eb01323a9c3a3875b02220bfc7ac86f306a60c9e19383210d410ca619486a08a33024c03b8f6f009e014c25d84b30a0a3e340038099045a1e0c3a54505812601dc7b78051009e12ec2598e351f1a12b604c922f021901de028804f00a60f841fa83f107ce0fb47ba8f6d1ed63da41d780771d4e12b406f80e31b92345c7a980790a0a0f1c2ea85e508c63d247b9829d09b6077405887510eca1dfc08d8007045914161f88f6d090e12b227fc6a102023bba256c0771d4e0fb47b483e71ed601241f88f6d07ea3dd428984b107c244b4139827704f23d3c7a48f591ea6085418984ad083e111468b829d24f2013c02982c500f22b3c12044ad84e63d3c75382791eb20c4c7a983af078e1834231846520963dcc6e481ff05ae12540ee82c50a161b6c508407787ce3dac1f88f6d24f20fb47b483f11eda13fc7b88443095a01dc03c925b1a2d12b6282875107da3da41f38f6b07e23db427f8f71097e12b42318f730962013c6238c49016202cc0dc81d71dde03ec860812f0d420ca47a782c51ea514161fa8f7507da3da41f38f6b075e0f841f88f6d09fe3dc422183c70bca3d242ea8039009212c4029875b0efe14142fc860d1e9e01d410a80e3045a345c14e8f528a0b13fc7b883ed1ed20f841f38f6b075e0fc47b68443098238d41fa8f75078e177c25f84ad007201240288c471892412c22e85050c8e1a8407e82210052020c0468d171dde03b40c8810c89ff0f9c7b5804907da3da41f88f6d07ea3dd4258804f08ca372427f841f088a121c68b912d00f209cc13b8f4f1e923d4c162829d24ce1d3c04e44ff87e23db41f38f6b07da3da41f0851908ca3724825850509fe134422e83af08c63dcc2ce855b007201241fa8f750a26013c6238c49078e1ae42ef84c90d42191c0798221005201dc0468eef0a6a075c2c280b10ea6202a937c04f00a60b1403c8243159f02743c2c7450f0914661f38f6b07ea3dd41f88f6d07da3da42318f730b3a01242588519148b497c896451987e23db41f38f6b08ca37241ee83f51eea17e47a783ed1ed20ebc1f084871ea60b5c1e382c50c162b3c28c8ad8896312c40a783a489630f849348f6f07da3da41f38f6b075e0fc47b683f51eea12c493b84431ee23a9c231846507ba3dcc6e481ff0b3a077426d8a44845f0bfc11744b1a4d23dbc1f88f6d090a49a47b783f11eda0f9c7b583ed1ed20f842328dc908c63dcc82584d109620ebc034805b00de0f1c35c83a5029e42ec7538e3524ca1322258d2691ede0fb47b483e71ed60ebc1fa8f7507c212c493b8495209512c69348f6f07da3da425892691ede0fb47b483f11eda110c9378ea707ce3dac71a80eb24d649e62328dc8a4df1a4c34f92691ede0fb47b483e71ed60ebc1f88f6d07ea3dd402783e1029e052c27f80ff209617e4232832d1b9204dc0dc926f24ef18241e352759f1a1114939c081014908be0288053045e0444938c7830ebd49be20f84450886345c7c680790162026c3a7c7450e9d49b63318647055e17aa935ce3500a2013c20f84451a2e3e3403c810d245e026a934c15d0749499e03c80b2a4cb014402781dd106e1d9c3a980b100ee01e468b80a50892113c7b683eb1ed1498e37983a4a4c30f8c7b583eb08c63db292fc27907494976041925b81c6029292cc4170b1e15624e9c5630ace274a896c0392259495e24e850a89cb1afc28b857d09c9495603e80b0a4a700b4018802f1c9149467b1850aa49f1a54926c69f0a15412e1fb904aa4971c3c1769068a493025c0db5247851e4382922c0e10155490e0a68134a48309342ff47638eb21d8a91fc087030148f606d80aaa477073c6e452398f4e0c1a91bc2ff1a25099e133912aa46b0a3c39392338d2a))) (q (q (ReplayFast.packedGroup 6 0x196c24780e108b149b606e9190a4d701140218200a4cb05e4209817924c24402209c69f082549863228293052a214a92fc4930a81496e08b8ee2a45f188433b5223a11201d431186fca41f18e433a51f3882215428cec2750475113e265844f0991452e367832ea19343242b191f2a2771aec39346798c2e195c33c5095a12a265a859c6af221142564c691cf132a424c3968992a0ef053409850618d3e150c2a6904d22013f0e08b8eb09ed7053c09a44138ab210742094f69893a141a738c6cf12e12b3e86191808e4715dc3914a458c1e1c0251ec6b3219925c6387922290ff1ae4830484382f249623cec25306591d0e3a185da8e8b034416d80990e8a1e72416c6cf241d202e13b823a8f0b1a4c24c86f50f0710041e3477f8c161bea3bec77d13261a9c4c0477da126265a3afc28106b51d6e14089708eaf0f142f4474f8db21a823a4c21704a11d1e24a85308e871fb4421472f8cc2115422d906d01c6187c30e80748ddb05e48734615882e41da306c897047e181641387b50639179e30a919d0bfd1616311853700e9146607282108a0b1bb437386a0896312c4087422b85fe08aa27fc0ff01fa1a82267c07f01b6028c05280c7042b103410a44b981d6043a220c4530882191a258c7bf0ebd12b60a7827106460d4a22ec66d0c8d0426200865b02110fce32b86248773015416fc7a305bd0cce03785308657129c350424580d214c2003c119000e0902117c411227508b634286930991085633492088223056c29840b38db2093c2fe409d8876112c323409b84ca00bc01e813d225501de19986950655012e29886b30d961a8200dcf5300ee3dbc0598f6b07c63da425980b31ed60f947b6804b1a2e0f8c7b4844501c6026c6238c490036117c33686470106029c15883a280373dc400d80b31ed60f947b6804b1a2e0f8c7b4844501c6026c03b8f6f09620f8425d8e35013a0f1c2ea85e51e920444116912d04e609e47a78f59042a08ba116cf73008a010c75381ff1b92138c0ee887e822338d47b89275032a3bba04ec0b31ed60f8c7b483e51eda012c68b844501c60084052401b81663dac1f28f6d0096345c1f18f6901c6026c258801b008a291200dcf7301663dac1f28f6d0096345c1f18f69088a038c04d803300ee3dbc25883e1097612a471a85110db61b5c2d0801b078e186c03a90950086044200dc0b31ed60f947b6804b1a2e0f8c7b4844501c6026c258801b00420ec489680a7013a09dc14c85191e9104467a78ea71ee6372416b81ff058a077450d41098bbe0f1a059c0771ede012c68b809b09620f8405984f124c614c2059c0771ede02cc7b683eb1ed212cc7b884bb1c6a012c68b809b006612c41f08f730b3e0e9413c86f3214214c406d84f9099e37240ff8ea70212077452590b50aca28f2059c04b1a2e026c258803301c6044204ec0e3188e312492e80a50156191c04082b71dde064c7af409b87c2311c6248f7521660fcc1f78f6d1ed2038c22283af078e1ae422e926d0155013e0ee8ea6809702740258f49006e12c41f0809b0046005c074804f04ee01d40598dc901be3db41f58f690bca183414c82348167005c1f08037096209dc03a80e9004a024c03b8f6f015a039c0598f6b07c63da425985e524d60f1a059c49b1c6a024c03b8f6f09620f846238c49016613dc0848f8d032212d427f410182021a82059c277004600941ef85310c1608da027c09b01d200740118025013a38d40258f49012601dc7b78051009e0f846238c491eea42cc1f983ef1eda3da42598f8d021a1d5c3a684651b9201e49358505078e0a6414f846308ba179c7af80b301623dcc32382c103ae0a5c1b38eee813702740258f49012601dc7b7809b1eea42cc1f983ef1eda3da42598f8d045a09bc93c8f4f1eea0fbc7b490b3013a38d42588051009e01e408482c5209617f405986d90ea204cc3ad8ea7048703ac086422da1663dd41f78f69075e0fcc7b68049006e12c41f08c47189201d424383c70bce1174323821900520a2c119410980ee3dbc02884d109e213e47b98ea701d6077404fc10d0ec620da04dc04b1e9200dc03b8f6f09620f8413b809b0dda1ae425c84b50c4a3da47b88fc3047608dc86285ef07d610b403a829904263d3c7b680df0c09026e0258f4904ee01dc7b784b107c2311c624809b1ed60f8c7b484a90bca027c37386250dae14c204dc04b1e9209dc01b80771ede12c41f090a101361b9c2fb86250cae1f0a04dc04b1e9209dc03b8f6f188e312404d8f690952179404fc6a1043608da04dc04b1e9209dc25880372142012404e8e35188e31241f58f6d01be372404d82370466178414c809f03523d7c15691fc813f01e403b8f6f0962014402780990e8e1d0c3ad874d021a03ac75384f9026206e4058409b80f202740258f49012601dc7b7804f00a60f846238c49004e084c10b821b1e9e1a8416284a709da3dc47c683df085a17bc04d8785048502760258f49006e01dc7b784b107c212ec7b483ef07c60fac7ba8f6b1eda09dc024914a809b178c11b404b80ee3dbc027829d013e38d42568f6907c60fac7b58f6d009612dc7b8842d013a01e493c404b895a3da4122829d0b0a027c71a810904e63d3c10a80530e8e1d0c3bf822d077212c4026804b02264274074872f00f63bba256c09f1c6a01dc25d8f6e8213) (ReplayFast.packedGroup 6 0xa9a9c2ce571e1a06446a253839cda35940ce8f64a70306a40d58f64a6ff373c75781dd1f114df67028e3f03ba36327adc72b0d261562228ce5d1e2206446a6443f887e1144323451b8b961b1411f851a9e333c647ad818b1ab54dee205853ea6f34b3405251598c161b2c2fe50e38042438a7c6d1591f1a06840d28cc8a6ef399478c81911ab50f6e02483db00514dd61388252a00f038c9904ffb849e0b42765d0071d96138c7fd535b808a010c0ff485190a219142aa526185e64d6c88050f3a1e6094a209d261082644029b9c5ed21f608ca251c2ed248e12740be84a310ba092c0144a6b881618cc4149131100a29aa9b8c08101514dbe0a78130a6db03cc09851d985d605bc2498c5923b14dae32e86710572180411285daa6d3180433b45db8c961aa42ed53678946106c2a853658cba0a2415c52a5850619ac38392a4a6c719342e4822904fe0e04415878b20b91ec611f87b126c3180c44b535f850a4d7632e8646a163197420b90b0a6b7007c0118180a2fb102c2b1917ca6b3025c1c08d2aa6af1e4c42d535585d20ddc8e2475f85d20dd43af51fb8d5a1f1c3e2877b0f4e176c3708304a3970cdc1cf45858c421612397c6b10e5d012e2e7804a8f0b12548e544a989521e122f3c6950bcd413e2b5904e9637102c58d506b839e41aa3a7d0f10e9d1836362860ca087159c8fd44e78afe139a806d00d2085247631a891c980b0114602444b8892112a155c13f05554c9e20d9326a51f1974947422b84ca08aa4e9c55f13a54d4e1c583a29097036442545978da2165a27dc15109f54c4613b9310809b09dc02652db82b64b6a986c27926194b2e20092caa61709cc98552bb882e4aea626c6351899490636c9240a4cf032c93351618d72458241bc13b106d4d463698596906b1b3c41a48158e0e2052950c0cd05c24a843cd4985a12a2612961c07f25851d2613787488e471994391430d8c6e0c3285bc037216d1ca6144838b0e514d3e14282d0a69b1f2c1b0451f8db217fa27dc4fb0265146e41c87ad062d014628d80510a3d4d2e07180aaa69301cc0388251004604ca2f5c6b10bd54d1e33993458c7211ca9a1c65d0ce54d06071844924e54cfe047808d0c8d4b7e07192dea67b103432d8646a39708b426484c72396143299dc853267305ec0144c05829a30128a2c2eb063a45141ad4741a3320b9c3a053378d161a4c37c533584ea0e6c15f506ba59203bc835424580da091298fc6cf263d112e386844b010244dc96653338c1e1bf2998c2ed24294cbe1be89c6a65b437c35983af0d420bcc014532b85da4c7a994c2ed22fd4c9e0108025094605fc2ab532586ee0d72991c0e126430204051531f86960cba833c58b20cd090e09d8242a63b44ac3fd8522a637195c2f541018206040243fc66110fd1d763ae810ea633027405243ab87560f8c1de50c387f601d2378c6eb0de2430a98bc0dd25ad4c560f78210a55b038c956531385fe0d12988c5e5046d41ae8358118a61f056c95f474f8046094412982f10e9d4c360ae86f306a54c2e2fc8254a6130eac1e5530787fa0f7a982c6b9046d49fe119927f046d4c0e07080a4a603038405152ff85aa4bf63228476a5f7039433a52f9a422288c86082d0a5ef09e403a52f5892e155a979c11925e30d0c977c7bf0ed14bb631c8476a5d7079c91352e980f2032c05852e78c2e4b9632b8670a5c713fc09852e180fe036c05252df888a029296ec4970aa52226444888500e94b6e2018530a5b3020442652d7801e005c03a52d584360bda006c00d002a01d2962c1f525890ec61d883c6a5a7044c35990c2a5a31b3436583dea59f09e431252cd8106021432352c589ea4b12965c5e5078d49e61379278a593073c92a410d805a0432963c65d0ce94b160a89226a587036c05152c1892a144295fc03301c201d295ec4610c8d4aee2c7855088d311a432342ab89ba046a151c2a30c560aaa2f1c5e321894ae627e80ff0261254e07d8952a56f125429486b309954ad68c9853e907f20fc65d818d198d4876333868924394ace04390dea56304ec0758118821b44ac3ae810ca55f036c03f80c6a55b112405252ab80d249ca954c01500b20292953c76702354a9641487c706c106c60d892a38ee61f22460c11b1182147294fc14b253d4a863a680aea53f03cc089529d803a029294dc0d520e1312e2038624817702ec239486390c6312a94cc361252f18c429f52958b9a174c13b8236a52705ac650c57d092614ea626c06100d6038c48e4c4b989616f4626480d901a0152431c5c10b863282430c86110c601d2948c3ff078d4a3e13c8670985f1a4434e832e982b319460a82ff19152fc66178c4f17e206740c58c111fce30e2617cc2f17d2063c0d08be31fce2f72617c1a5033206ac6178fe718154a2e0ae928b00e94a3686282d0a51709d415d528982ee05cc86f52878086012423b528584ea08da2ebc6ad0bae0c12941c80922620d72893c3fd224d4a0631d82d4a4ff198c836527d82a213e4099512784e6449a93dc41708e54306138825486534304194812ea4f3085c11950cd8d6e43327dbc2cb1f6d139624984e4a4ef0bb436c832ea4eb0bcc1498368a4e3054c089519f8bfe467c2fd50fb8bda09dc8364f01825e43ec0994e479e0234ac0c88e469fcf055c84e4fa79ace3e9c14e8fe6a4df)) (q (ReplayFast.packedGroup 6 0x1034a3546bd8d7a1b045a2549d82de481c340c6810a751506249816f0a81526e0b18360a9270aa406882a48417051c06b820aa91f0f5c2375241872e0d7a8f0d43b07ba46b4920812b21f1403e312867696ef403c7d04b758fc21dc23c0c7810f792dce38382eb022e1b1c8f041e5822e07925b4c3d9233d2d8e20b855896b74d3c32e82490ce219d4202862496a3196c88c480d8d661be2303c80d0c0d2c961fd83de89cf2da42738b74946b021c0bf44e789ce50f45b144c5876e1312273cb7721262dcca478b51219e2da4a498a3516b6139c9088b24a91f2da48668b7596ea1cb4a478b76a5ef101497b54998aca5252a4bc41728c9525632a80971635524ea008b76a92311e433a5079882e41e2a47d09316e5048e0918349065d45a635c86cd0a5245a2a46c28d2239522e04682d48f0f056c03a83fb080611d20c2c49503091d9600f8023030d001e3b28787000d522603c80ae8a931a840808549030d521e09a812f0d9a13faa42c6590d5e1c72a41c1532139520617a9100a107025c32a9082a8ff00740348112a3271c148a98493232551f61c08c7095df196c916869d15de4462a0dd1eb070608a4a0d8854a8f703646a654798f8e1f243f088070ee651c62b5816b081651c429e85ad036548ae2b2922aa8ef0edc08384cca80f0a14a0382d289ab13543725475881620a29f3c64f27cd44663879118a70306749c052618526498288ec70d2239429e38690a6a3f31c348fc53cb8cb64f2a9dec63f27794e962c793a4a433193c90c421b84364a12a39d0a100ea010c23a47418d561d02996c049265951c6205855d086531c63279219045231c28efd1df20ad51be1bb837b14dd3d767ae8f891c7e06ac691431785d60c5c63c546d872a287a8efc7270ce219d43688467280916462c890568eb70a0c3ad4665872a51b22bac4110cca15d48ef546d8726287a317c803101220ec898862f06c151ae242846ea843194ca10546986ea2aa2a33c65f278d4a8e0b191c52546413aa32c0c508ed518e3009438a38b0bac1ca91c4a6c30e4c5564795847e1e549b054619ede070c6fc545f8e6e0b3a1b1c39506c531e61758c78a8bb0a0c1ad543b8dae50eaa2dc28704a151661d783c6a8af125c92c48c1827e230218ec03f007a0c72a2ac19f1c1d4c960b59324a8a71a94175833d04521d7c1ba941b0f894886910905ca4131c249045451a18a43b484b544f84f219daa24c65d28920afaa26c6b72211512e14282b8a8930ae492e92c6a88f03148ba54459e621b8c78b5443a58e0e42a20c60913e150fe0b5937b8aca4deaa1ec6590fe14e560b5939485bb097416e543b87ba1442a1cc6590ce150de1aa8390a86b50bc1d35433850a0b4aa18c6390ce146be8d787c8a85f01ac034835287ab1b5c1ea8506a85b184436b83d50bf550ae36b850aa44b0cf49125429812e19543e387e10f1e417411286750bda11e41db8436a84f105c2a8540f8506507a8fcc5cf23f14e5e83f883c949705ac52551dfa81e1c721b1c2eb0e0a05bc9c7939706c546168c291de9eb7163420b8f5aa84b03f409b54238cba19c2a0fd41f06b550861be9147283f450438b541d850e4c42a0dc7a706090f6e1ed85fea83307dc91f541787ae0ed2a0ac2f502f60daaa09c15904215046022804303f148e691c8854a3f312748fc540f8d161542a06c6030c9e4fe218bc23f0f8a1ebc18b540b804605faa04c06b0172461a8fbc855109e20ec3ff91f6a24712148915407a5c20aea40ac8151292225aa02c2d704e6461a876c65721d94a5e84b82d086c74a5c1b15129822e160c0b29129230a14ea3cac795059d500e139825698b318c43168c59108d50062cc9056a71f0e54175816f271d4e7e35a85ed273e4dca9ffc6d90bf54c0e0409302a7fb0ba418453fb866e0e929fcc2292432206640c8308a7ef1274925533fa67e05fa9f9c64f27e54fd606291170c8a0b529f9c2e906ea1d7c9f8c22923f54fbe83f8812a7db197415d53eb8d3e4e8420d8558a7d3197415e53e78c0648629f2c28306c14f8e1428ffaa54b172c95253e18db61274096858b0a154e8617793a0a6d70a149b553dfa69619d29b6c6590e391fd63da87f48297052c9b653dd87ba1b5c8cf53db9ea63b0c0e18de2a7b3031416b53d7847e17d29ddc48527764e1a9eac68b0a214f4e2c6872aa7a31a2438f50f58b1243d29e7c3670c8d4e1e32d8485270d4f366fd8edb03863dc29e5c485081a115a3b0c76102354f260d48cf4a413199c90e9208a78f00e401b85eca78b15ec29c53c381ba022a9e0c21705754efe0c48f0e8f571eac42d53bd8d220bb487081751e8e05c486f53bba58611c29dccfdb053a3e7a9dbcd65053a3e921fac3f526394ed60b7816313d94ece0c88d20a7631b2c2fd53af839e380a9d6c047009217fa3c4c6450575090612087890ecd4eae2058432a753085c12953a7836a0c243d3876ea723172c9c8529d80d24a7264cc025004e32629d2c417222d4e8e05c80e6a7430bc4014539fa4f20bbc287539d8c620d7a9cdc081030d4a663ff907f25314e663ff853ea72f1f149cac53f0c5a20ea9c9c16b149d4e46361883a8be70b343ca85f2a71f1c1c4018809107644c43178362a71b00dc01982bea717058c0b789eaa7130084012817ea70f103422c50a78cb6429a153c0970caa) (ReplayFast.packedGroup 6 0x313655688cb0452488c6268a62a99f09e4a6754cba9962dec1c389cca9970df41bd8a04985f5284a658c2ea99f4824a554c2f8d12528431a86910d3a30bc33a94cf241245441d2832d01ca4d8c87854cfa9421a4434e8273065953363c982a8a7df48649f7875e9817302c604c19d03163022a4ac5cd0b9e525455154cb84f218d41a592090ce94f8e57b93e3163d2bde57b838306fa2bf2246c06d091a0292a64cb15179952e663688aea95b4864570505b84e6094a605d05b1815303e62d8c8705fe303aa55c6350ce952964ab860312b5528e30094a18c6a19c260cc383183152565538603154951963619192a80f15745df5363a6c608429e8c63527a14f8e5e9822915512c569f1855f16294f8e5da856917194eae5e3855f177113162ad84c4860b0ba41bc8304a1e309cc878539d8afa2eda9b1c63f185e07b416a52b381f64aca91cc3dd0a3d43a62e690e8a217442c4ad5209880a46528b2d1650b86170481d51659f0616f47bf511b963a2c5c3018b18925318ec33841238db604b48b282ed1e8e446c13885971252048c9de90e90b2a125428585112186449c107867720d207fa8f9c40b26c5461614a817521c143a624a86b9249541a620190e88b2f43642cb49298696446a2cbc01122ca446c13882530b2e24a4834910b92be1cb44a15069a2360d2c008916504e2094c2cb895a9253446c8b2827121e2245248cc875070e257a48ac4950d6e492a488c4952215243691c871690cf4e8483440578c42188c03a40198032015c49443db893a47ca02bc05b00be414c29886d3092a482200cc057122a144c48c8019124a44bc486840b0abe15ec023872d124624a429491550b32484448884e710fa23ec41886c32309015e2c689288033196435b871d278a11e42ad912f121a19649ce857b008e005c00a80570032017402f85730d6e245443394390e3e4eac48884f30a520f6c31253ab892652549d553c58cb219d2897c04900861034897539da73a17a42599196a7570e3c44c539d80b6017c298859312514dae36893aca22f0fec201846e96b7445c5ad9464a483183c9d85209808a012428842ef8db60bbc35051f18b4a3db28e6c0a50156197496651c18b2a07ea079c0f323e1430e02490c2a37f2ef42bf8a5aa35f0dec04b91af2365079617581e4a37715fc84751b386f646fa89dd39d21212f2e20591b28c0b18142fa42cd8cd60b325e4c653070e1c5a477c39511dd2ec6a1783a4971f06746af4b6b837a37f2419cd6d0b4e35c221dc8331792196421d87f117612d6e1fc83de906710ec5d888330b222f2a59dc4970ab12c3617486ab283d2b660629280953719c433a84050c4a4b3c139907d00ee27ce0f683a4906710ec5d8870d10662a6c5c78b3b13e62b6432e867527c645d45ad846114a317349af49f3a9422dac52889f302c60dfc21b913110b652e458689f297831a443934b8f94a227cca508b6b06fe2e3c8e2483394a22f04a508b6b13e6058c4198b8fa262216c4478b8f161b52cc58650438b1a415a5e2c11722892f06a508b6b29462f2a18bc6c5062d10ee21d8bca81831064060847697470ddc0b591c0887710ec54d90431792473490f443ba37652845b58281161a0ba41ba920908762e8c3e29207280229425d1d4a116d61c1c8678ba3092644ec41d443ba0862f2421d88070b92172c33f8bc1178a465c8d4855b278946ee21d880729422dac33d924123762e3a920d043219a2f22821cbcb29422dac9088b3b05d649044f990430af6415a920d4a51795482620594b8a37750fc4f9443785064902218c4370c5210c28cac5cf0b9a189262ec6510ac64eaa412c8570bb71dec90c443b8f922164a508b6b280e2ec421d8bc10bb62f2458682e906f21aac412862b295920963e494a116d631741b045e386fa194c14087c910b2159c0b587170cfa0d822edd4a116d6422c5868373071e0ba44f98a9b02d646ea21dc8251036465431c86450cea19c421d8bc929562a6c1c7921f0572178c23082d2887720948ca86390ce2180433a8645280e2ec442c881b0c961aa42ed822524122a6c9b582bb06e610ec4e98716a413501c5d8885929422dac1be920929714656a038bb110b2206ca508b6b111e2e3c8ca8a9b29562f241be9208a95750e430094aaa413193435485630e2d46564478b8f0c9a501c5d8882510b2206c9048bc926d61aa42b19194a80f501c54d87c9161a52845b5828105d20dd41b081611eb62f2aa55d2191619501e412865d050a508c9638405223a223c2e785cd0c4a09dc1399406904b20943e494a116d62b64a648b3b072652ac54d865d179619c4300889714462f12a64d2111795531e24b8b6298bb05ac4f942cd872631e411f8c5d05995296a5094a516d5531613c8352a98709dc11a54c185e60a4c88054bf9aa6062c7ac54bd8d1a44228d8d1b123d552ee14e8eb6a96f223c2bc54b18452316aa50cb0d17965284a5b8bc9219e2e8c36382e70d561c0ca588a9b13e6415c2bd858d1762159c24991f723d552b6a568716a973223c5c754b7a39e2f2aa5ac3c126e552ce2b78651233152c63948bcaa95f020401454ad8ace27caa55c75f161952a61c78720a94f08940838308a94b415ca51859914a1528e1ca94a1a4222ceaa4fc1fb010e07fa8a0d14106c151ae2d690229b9b37340ed8eac968b)))) (q (q (q (ReplayFast.packedGroup 6 0xe941018add0ada1c5c3a0885710b21dec3b985d9036606dc1d6816702d20bfc0058c6b18fa1e7c16e4c1596e20e4c5704bfba88e19924a9cc2f060e2fec4848863182a2bf2332c909060e30bc4a98c190cca0e541cc8c271585199661783071212306464689530c7e28ec168866498331734183890912a630644318c2f1836289451d866517f630b46328a0c985b30bc183890912a6306c51d866517f618fc31a8c2c98370c1c4848953185e18fc31a839507322b0c5fd8c1b185b0aec8ba912325c1306e617830712a624241cc839515862fec57e85cd1832218c6328a8298332dc41ca8a5692a7242418388630c7e1a742e685d306d20e2c11c8c67073230644a98b17182b528c60a4c198ba6173411c8909060e218c6178601184e29ac5e7cc871559254e4a983071212319c1cc863f0d3a44041b4838b0b9a173c5e78311183223dc47c8aad223630b495982d498332424183831112a6319c1cc863f0d3a44042e985cd06d20e2c11c8c2f067a256c4ae8ae7154e08a460d80f32566316a5e7c5d30b9a08e443185cf18ae322c88d82292929254e183890910c630bc348868912a60c4418a8c1918d5254e183890918ce0e644318c2f0d221a244a98aad184e1bda4a9c3071212319c1cc85d30b9a1a7431f8369071608e48808863185e2f3c5358c87184e1a4434486fb12a630b25e7c8630d221a245e74c678ba6173434e83070c7e0da41c58239220224244318c2f0d221a245128a57141a08a462b8a6b06220cf43008c1b14b6254c37d4bfb8c7e173c94b49f398ce2424183886307260e641638a3b13e62fea60ccc8d0ded1c7e18389090e3e31cc1c9921d10c630bc2e685cf0ba608e460c825917fe321c62b830f18a930566458c1506224a7c6164c278c7e309a38fc6890c6a0e3438f4c73a43a24241838863185e17342e98b71150608e457e8c658452528c5354c47950617345b888630ba608e46238afc97b7322c1878c7a94d7315c632830f191a3152484c8630c6a0e94535867510c61a4434486f902b61bdc61789051212039402b4a6b985e306455b8863073e18d43388675241209dc6178b490b9e2d1c33583730b9a2d0c2e38635167a1cb45a5921d071a31cc86687f114f626fc5938bdb165a2cdc327827f14d53066617863f0c6a0b446468670860f30bc2e683071686218c348868918321bdc3008c97213648741c68a7b15e64fbc593509b860e306461786910d12218c37b89090c6a23fc3e18584992f1a4434488630dee1be461789090c6a1c7c1d3815b0c6a19d40728584983330bc2e68307168618fc31a8689192e1c7c5a586710cea482413b82b914f630645794c97985e0c1c64b8b4898e730bc2e68c731685325e64b8b4b193f1cb459e4c97985e17341838b43243a0e3453d8af327e62c9a639d21d14f608a45794c3f987e011c31f9135187f1a7461f4c5b90c630bc31f85cf05a6425c64694a318290c1e1838c2f2946316a637d3b5272625ba62dc63f18e5303e0b7857f0abe475a183c30715ba0c1c6378c5b155a0b9c4cb838b1586303c57485cd15c2192c35483730d3615b438b884f20fe4d54992835d143e2b540b0925899230a04a0f4c5b99220c1c2e68aad190e316a648c5cd0ba608e2647c0572941321e570822914c5303e4318c87060e303c5568863185e1a4431f8c8f184e426a647cc2f0c7e17342e7911b18e7327c613cc8d05a1303e2e9921d0b9a08e44318c2f181e4a7c613831318e65284646c5cf0ba6320e139825498df3234183869d27a231bc8bf8c7f98ee2c7c57e837f135531de63b838506ee2dea63bca0506f22732637cae9155a0e144cb4af795ee2deca348b1e988f08a462b4bcf8c021bda183c3070582311c11f8bce988f173c2e98c2f18dd0c1e18385cf0ba630bc160825918be31ca5e7c5cf0b9a2f3c34e85d3242a2c64552823929610c1ea5182eb0b9e174c61782c104b20c1c63b837328ba1f1c4118897188e2f5c63f8c72988f48746234c7f8b9e17345e788630d221a2437c828305d618f434d86a90c96507c2ad8c7f0aa244dc9628c270626321a63fc5cf275531de431839e988f17342e78c7f179d0c1e431839f0b9e30bc63b82c1188e173411f8bcf29460bac1b9945d0f8e1f14898877b0f4e216c1838c7f954a4fbc58c430786e6173c2e68bcf0d4a1a6c344921d17ae2c643258717067a0c1c2ec855b28ed31de2e785d3185e0b04637c25918e531861c98c5f89ce08fc5614c4da99625fa623cbd5169208fc573486390c65282621c5cf0ba64302620c4dd263930fe600922c92b324244ac823f119530060b8817521bd2ffe9b08afc90c7218c2e78c2f0ba609e412a863f05a1218ea6786f30b9e30bc2e9827904aa18d43448351252a317c4318405188230fc5ff8c9718fe17041628c4718c2300261fc5cd15c2231c4658c4d00ea039461f4bff86a21bcc31a868905960b0c6218bff18c30e6c07280430e3e1612620c5cd0b9e533c94a86f3185e174c13c82550c7e1a7431a8689188231541cd871f06d20ae49f18c6e98bf30bc34e85cd0b9e2f1c5e18add167a2c4411f8c7318aa0e4c1148b6f242a2a7a621cc430b82320a620cc770b823102431d4cf252a1bcc31f869d0b9a18d4344886307361c7c1b482b9191e4f8c62f85bd18c1323e64885bd191d30fe63085c1187d) (ReplayFast.packedGroup 6 0x4c463827f128600cc01b809707024d64154838d0f161e442f889270ffe1dcc3f19471127d20ae13f822907024172414ce571a8a06747a94811871e4e32404c30105fe3542319c2ff1aa510962a5818688471abc90f4421870619442e48229084a416421091eb10ae1e3c21188288843108421694cd0c6510961c18651102620743fe882b0f262154154842523d5108e21182a88e8f04b403b45d7851e3fea2cbd1eb17ea4162272c6cb0c1e1bd2195c60f287102ce2eb9058806b0f74312401398e6004c35b832a802731cc00980b31266442c03180350072019c2bb84c70e8e1332059cc732972004c4ad806300ca02cc4af84e5120a23dc1a9833d15351396639891912a2204449f80b312be250c2ae840b297231b4009895b00c600cc03280670b2e200c40483712262245424a89390a62145c27283c9209221d431294a5012e361248ac7090016018c01a803900ce132c29889150db621d449386a128de0a040b582e506c1165e032806300c2019c2cb8c730a7a05849238c27124d02ce6398811127e158c47b8c730026256c48c89510d4a52e48f588570ef6486430094a501662414173833d2835246601b80390d7217b632b85ec902331cc2f8832b8656257a2f8c497006a00e435b8c66865731cc4a180130e5a256a009cc73006a004c01c92b70d6617c41958497099a156c2b9857112be21d44998651297217a404b891912a21aa438b8857109e1f8483f8417274a163ca2b847916b605840bc8433227a249c318881112090cae639893f007200d495b8939128625c44999153100e2164402877b100615744a688f70d9e124c38286b3001652e42f4913d23d625444ab895f0d5a48649c887090cb21804172871d06561bd24b8c03900664f2a4a6cc73127e24144a6893318e600dc43f89510b9200e401a92b712721b1c4a184930e0a28f44af855f0c9621d43a088f6929b31cc49f8039006a4adc49c894322a6201c42c8803120a1b1c249870510ea23dc17394b312be30744a888858b9225322f8c00f00c600e401a92b7026231cc44289390d66002c008801300ca019c4b8868f0d2a1a4c96886cb0d9e132c282895704aa241408b8943110a018c0308875042208247598ea10be23aa2341c4930d06476a4b8c039006a4adc63989710b36250c442806300c221d41088209187125c66398943001e018c01c8035256e04c444289390d66002c0308033006e125c26688750422082461c8547202e045c482834b12e223dc49381631dd6384c17f8ee498f70a7c7ce4c3998e600e401a92b7127222144a18581001e018c0988037187224141a58f4b11ed31ce8498c6b8e4e318603180350072019c3428c6098cf15cc2664c659c76347c0c88ef498c31a4c36985310995317e89c86312939316e328917c98af075c0e78eb098ab37440e98d9a988f1a7c2664c438d0a1a4c2664c3f9dde48ec7534c398b023f0a617d2830a7530b671e93b31ded309e0b58874984b331c719818b1c35306e3298c90953700cc01b8c1d12a221d411480971a51165e60c80751836165c54d4c23a50219d254dc0c5002615ec9ec824f07be4bfa2cbcc1b018a306403a857b001a4b5c83a859720ca4f840629111006a00dc01c92b7096a4a042f68a9a8b2f165c0c34c1b8af6411c4448c1b183201d401a80390af6411c20b8943208a160449c92b72215306e2bd9047111215ec8238c1900ea306c2bf8942983b1ad4a334c1b8af6411c49f42d38c8a0b4a60cc04700860b5a60ac3f728b130460b882f5245930368ba825097f712ac25e86a085e30bc40824bdb82a60842120c24102312f3e1f4912a972303b40864b8b8dc610ea571c74d24cd29ae13c912c93e730e40c48c108a3b137428e49d38d5a4fe24e8c3f108fa1fe428e48c181de23024acc2792175254e2de843a9213097414f82c50e89232603c92a0918b0df438b4863829a4baa113c04501f6089a38fc1eb0d130394332c15b042118d607082108ba303bc08d45c7858e4a821d6c9d3075a15842b28b90875b274c4fa855d13ad0e76224934a860f27ac2b489d085bb15ac2b68b8a85b3037410842278ba6174401994ae836f119428341698d221c9c00541678c6a059c878867082cf059c31a86710cea09cc90441678d2218fc34e86350d12059c37b8675191a0cbc16a83a522a2037c9b141678696310a005c5cf0ba630bc3328167036e002c0b48255191a019461f8952801706dc0b3800b0cca242418388630c7e1a7411e8315061e0b646238c2303e644020dbc6650e3e002c1aa8863060e242457b81670c7e0b540db839d190a07b41888c24836f002c38f943682d3059c6178c27294631ea0b3c5d30b9a002c11c8909060e30bc2e7825902d231540b383550726321c5ff41698ba61734005823912120c1c431830f18ae2f3c2e78c2f12b2199448483070c7e1a74630823f2202255c60041678b9e174c61782590b9a002c11c866512120c1c431863f0d3a31ac62a8311183a01140b39101253e300460682ff11ed059e5ff8c1504522a0a005c909060e218c617869d0b9e174c90a8bfb04b2002c5618c5f18d60c444f98c1c80170c1c34e921512122fec5ff85cd182a30bc43183932946173c2e9825917b64a5453582270e3e2ba41bc864b15c61b1446488c50e0e1ab414c863f0b8e18d415d8093132e)) (q (ReplayFast.packedGroup 6 0x83c10680748eaf108c5498281147a1fc45c28ba5174219ee32a809702d651e41b045dd8e0a51d2181ce3b076906d61818373005e00b433d838b036a23c445587570f22240417392e71296177435688188f231c3c0188169005e00b41a586cf05da20d493c832f253e392c8a78e488eaf193c32a894b0eae24ba0dacbf5036a194c97388a4836b4b9c015802f005a229443788e323d61aac42b885510b21e3c3d3877305520c240da827f05ca058491688bc8cf7223c33d476d8d561db233dc3030cf60e4432e87a925ce1e423d4c02b00621ea440d87e3292210c23c8c86f0f22246a3d4d0a10c9a177447847919296238c35594b30f561db233dc92f11ae242c355876d0f521dec97390a112590c0e211838d147a5214357870906e600c40b4802b005e00b438d85730cf6244c485886511a2225448b840b210619543d3922b0fba1ffc418890f0d9a12548ae86a1066e0b94181467b805600c401687910cf6237446b888d02d619540da8b7524551e46015802f006221ac434885f0816195414082a921de10d233dc2e9005600bc016867b21ca227a33dc02b005e00c4016867b0ede420c0da816b125519ee14082e9005600bc018802d0ffa1e9c82c83090cf624ac49e905d0f221f8c88184308a7318a429c510388f2185c33750a1805e00c432590a0a1f31b2437c50f1810205fa5fac64b17ea325a872c16b0cf64e9a86fc92722b9430e1a5839e8edb00bc016837927f9177601780310d5a177233dc67d0cf600ac016816b036a4a643b650ad861245241544bf597ea00bc01890a18d521772647c1d1027a0c4408c92ef21552ece1d682dd1765003e0078c8ea0d3003c8344c01801e300202bc00f00ad426e00790c290cf003c4334413801e104a844c00f23c12bbe0078aee8f0f003c3c35081801e51ca83ac00f23f941860079264a0ab003c9d05051801e4202826c00f27d5412600793bc8947003c2514c05801e3012822c00f26753fee007932c9fa7003c9444fc3801e4a2a7e0c00f20c13e0600791b88e5f003c3974f79801e49427b1c00f1ec52476007891c9e9b003c8264b05801e2c12760c00f20a13ace00790f89d53003c872440f801e103a71dc00f2205379600790de90a7003c4294ddd801e42b26c2c00f214100a6007802880eb003c03a4d2f8e1e1c340c14d298d2a1be2654c29f053632a267cc29f053634ba64bc6a920a9324612b91d304e61bf208cc13d023132361c291b083cb0e540f2420b87e2082a3cac66b0f291f5e0ad87d680c30ba40304b0d86f22c32645c6ab283530e6356947c93a71b1c61c49498c9e274a046c08d12910c16355830491a7053446948c58ca6231216ec56105b9174e0a6931485df174c1774c878b06476a18bc393062d0f8e1f1930885231064148453787f614da642c58f292d127e24f941698fb032ca44495b892a256a639c1e924d931c61c5936498db1c1c8ec4c6b8cbe4e7a3a0c7030e81319e90891de98c31a9ca064c39892644a2613c70523ed307620693ba8f631b143d84bfd86f64a8a5ddc6ad18e112a634584a8800b077409d80eb09c600149534b99870e0e0c4d54b9186fe471221bc163086d2d6e24a852911d12a6e31c8470948b07240ed8eaa92e31a14345850c92bf34847bf84291ef1256e02480450a521b3428649578c760b424a8c1c9038a36b24a6c5b11f01252600782932671250e2358646927f13d48ea450381ba4c52193c14f25720c9c09781350a0613fa49cc3e507e235da287c00f2742143a499c6130ce1249e00790889243003c97b47d7a22614c2033c06714022eec2b28b9880cf019c2b7856313d100163a987d7016200141e547318056032c3984919a5be4ab426349158102151c0c04905892a1b345fe48f7801e1a4c37a933704f246d2476c077241a0cba474c6b30991239612f8313023f0d0c977811e919b0b1c1628fce918f37946ee82c31bf522d645a8bcd0ad6281245ac5690ade27da1f7c6cd0d664622152c37505020ba411486ad0c9e215c42a884f0ef61e3c3d3907f20b20a94a4982a9060a0c241b083ef04d206440a18b908beb13842fa45f185ce0cf42f848b3804200940c343bd87da0ef2133c02f04cd046e09f811a85230a440618090915f0a3c16846678cce0afc15e8219046d175632b86170bd514fe0078045124114de27c927d004a0f7a210c3112561019e4ea85671711019644b894918f1018e6e282cb1e9901863558379281d00e619e80339bd20b147e040138392076c7514011892614fa007c03300c6018401c806500ce003c48a85e90a6e196c32e8011061648442ea895f115e4484499870304fe108433586b3148a255a008c915006614dc32e865b007217a4007801300c60184008806500ce09448aa9093118e257c4579121126624644ab4725a6ae41722eac013118e484445a400f80ca018c47b9211124e0d4c47688cd0026004412888b3001e241451190cf11d204cc11f85d511ca195c9e345d580ca019c2ea86030c4a3b047e98724924f424c47b49198e0609fc3358420922b31ac019910a920b1a1439388f690eb21d42de85c11c7121d673f85c31c7520460ce818919f11e2e1748036859b0a0c16645f18d5a4812019c5f1212600ca2f8c03318c21c9c01940378d7e464a019c8f7102222bc866893310ea30744a882290c9e) (ReplayFast.packedGroup 6 0x25964b28397072a260a4b2c963072625925a3c15901ca2482551c4950a4e132a550c04320d12a6610c823291830fc44604a958c8211c2547c08729152a3607d936e950f06f462b4a759f563fd417f8e7694e306241b04a4b9c3a3bbc0ce8cfe947b3dc473b81891e651e363c68a829467087c12a4a09872626fa4adc6c9119e1caa4a5ca73022e2a32216cf77085a34724a4cef90b863cfa49ec5ab0b5e3bca497cc6f147524b617482eb15e51eae14187aa8fe32a5c2be8a928ae715cc3f8863925e924ae011811292374cdc265475785d21d5a48bcd7d0b86347a489cf2b1e5e10a467f490f87262cb2485c191031638d20afc20d02bd14961f88524919f424c2cd41018202233a480c8f912ce292c51948f991f2271c0b28b6091f3058c0b789e491e31abc5298ba50b062ed22f2c5e5101523ae66a8d5d05fe34ca471c8e31b0e33540ca8d0891c7238c7a281ab1c4d238e0c881991d11238614087aa8f071e0c0b48c9891bf15ac0b18209235d2376022804700ed08861108297003a0bda46dc04704e601d20d8c20902c606c4a4d48d982021a84467d1a7030d228e30083ee8ebf33e43af48a18352068c71f489d83d20e8a434d2b7182a2412150cb11161615f4583429b9f4e21a414d82a11a9d21a663d8d329003200468b8f5f035238d2400c801033e21a2416cd671cde06747b344238846294a0c2c6cd03091d7e7d1829d1ac11d0e6548dd3053a32ba211c42316791abe35785810afe2e82357ca4f0afa2922211c39516dd0cc65b78b3d07262b72195cb27036f0e4c1cb8a30816749e41684019884642cc1b981b700321d0c51e83310656424c35780b315151abe8498b028657006444e875f066220b485983730d5e424c19586f90d9a0a045798b1113562c1c17587ab287a2c2a195c75f0cb20cac45188cf114219c2467c8e10f25228e4758792914342cc1a88337212622743af8331105a00641b9832b15e623e44d58bfd062e015c5129409155922763af8659084622443c984230ebe0cc435786f90d9229ba3afc42306561d0c2e48331105a006417486ad21660dcc0db80b3287a227432c86af0f261bf437c915d0c021b2435d875e8f271f043c9489d9146229c450889312b61b148c9889c8f271f0c493475fa1660dcc0db80190e860cc405986ad05d217242118a970f26464c54940b385d24fbc3af86010f8e1f1437e877b0f4e0cdc059489b82a207e2198c65906620d2c430d30d0ce10cc632c83310ce118ce3198d2c866319643e093c509162364373801910c20b94175852f00ae01140238331119d21863008623113614bc311801921660dcc211805710c222444708281287a457446f87ab11b523663008743003206dc21193ef0a5e015c84988b0913728f43a18019036e108c46c93ef1136237246cca3d11b22376297807491af235c2e085c32045235e7b785bd1ed923467e685c11e9d22f600692d7030d22ae0a181491d09225674e81c31b811d0e9738743212627e23a1d0930846166400c81b7287a22543a187c90ee6201c3e387e121660dcca428bc3115615dc5ca48ab812e1954a384895a1262eda00cd43921660e3400c9093112a229659382e715f922563118659112a20b23abc2e714e1006600c9093105a42cc1c6832b09ce0dcc211888f287a1d5a00cd0b3071a00642978057113f19643e147578b962c9c5418afd16de2d9c5ab86c50ead06de32c86af036e20b4380834d112b101c1a58675117e0394602815b00ee011c02b41b78cb206dc44a86708f1b29ec1c98a62836f4334a1e909321660e341b98659065606dc5ab8b6f09ce2bf45938b670b961b1417386710eaf180430b8b7117761ab419b919322ba2d7a0dbd0cd287a424c19581b7176a2e344f68941166e2ff41c98a4f15aa50e4310881d28121fba0dbc281219a424c859838d06e61964195878d165a2cf457989bf168e102c32a82e902d61eac9528757156e125436683ef0a5219d4a028467036d1e3633883930502424c3008617113e2ffc4cb8acd15c208a490c878d20b9227e1ca82eb212619d4a02846508ce24140628a4912de294c3d58a40912b4334a1e86210c2e424c859838d0656108c2cc85c911622a7c5528a8b14de2a0c53d8a9705d21ab41ca86c50726464c5068a6315264574a048926911b22fc40ec20d041e015a2ccc599154520065c78e668fdf249c1d24599a19e2a3c82b85990b1a2a522ccca99242229d482b90931542145c2cc8a09190e1fbc4009153111e2a1a3c9d0db08462dbc54f828105d20dd4327822924322524409881d20fe1e4c1b082a9032227da43ac381150521be17a817106d521ae33593d690d338d40d18cc890cb094413882730ded217e54d867490371cb45cd48198afa43223f1c72d1759198e294843a8bd70a14a2d451d84ea0afa157c0e3055e120e9669318848300ac068912a815f04fc1f3851c800f036424140038cc617aa000c25d000e1d44057800100060902305c6cb0c161ac437b474382d646ca20cc26f2751093638486590c8d02ee24580ba82571adc26540898db24eb491c83dd2436093409586971ec610648d6847701121172095d21b247209cc12683dd0db24eb48448507287604ac0a88eb320d211da352c6a50e861b92218c0970fc21e3c91084308f57454c0b5934c8f5333449a588748f23))) (q (q (ReplayFast.packedGroup 6 0x3d5e46d82d09277033405a893b05b53bce38792009c0b336c0d58e049d3f1c3c1b28c010d41329e65381ab1b19399666d829d1d3d37ae68b829d1e91116e334878908b500167668deb1cca402c7fe800520113ba6188830f1d7d00161f480049cbb0b1469c4cbb9976028a71ec6990d3a055a380c07711b61c0271dc59b082e4bd23f8c7f1153d38be02480291c760ebc2664b8795ce2de41c98b4892bf38bc5c3442d97524e745e1442792be109c2164e338342062461d4d879b0e38cc0c781a51a1138ce77c81991a4536964fb876313c506b671981ad1b4a38f40c68e249b4b39740cd8e12835b38cc0d6819f1b4938ce7748e331cba39b2774c1ad1eca06247934d879b0e3d140c58f889c7338e40c681a7187538e6649818f18652e1e66681a51cf921065c388411c7233d40d58e129c7306640ca8cbc9027204c88d8e3890273d5c0ce81a11afd08c61c894c11025000e11880029d6b00b475a4d959b2a32d40c88dbe99fb065467e484d803e08744264eaba0e646dc8754e219c423aac0e081c71d35388677b8eaf03a63e2268cc0df232123ce59d8578814f48f447980a69a072db41bb8b0e97d32fa40c58189198910ae2158e211a063bca215c42b1a06062c667442ba1de38e2213c42b084e346217dc2fb1f29391660a83b108e1385e70b8f6c835b06b472e81951dd933e610e8250997719a415886469023204477442fb99f2394c17d8e44908321045c3818f034a32ea22cc66908b212cc22b4cfd835606b467e4fbb832206540c98d649b4f0a1c15d45eb8bd61d2415d434185fe0d02466c8cd1d2e36ec0ed8f2e919b3eec4668da69f7707540e78ed69f63342c8968f64860f0b741834e81a4d214c272cc0a5056e4b32616c6ab219130967d88e591d01182e3059096970f309461648cd83a237da463c8cd118e2e1c7f64f939d0235fc0c88f3c9d573d140dd8ee29cbb06840d3818f1c35392e75781db1b9d38a67b68eab03a23bca70bcd6b033a39ca688d36721c5000609e80009a17342c89e8d6503163c9a0d7c19b035e33d2685c18d034e44d25facd1117ea06940d08cc2981300f476f4be397c6342c7144811981220440c58cc29a1706746854d03831206746814de5a1ca36525facd4d033a3972207c40f17ea0c0a5d9d27510de392a1d6c29500510c1e1d6830713c92e1e1658fba8adf151c2bc42dd85ba2ecc2b78567170d1a6e34e869b1bc9214e14388529b4b064c77b4cf99f2a0c0417e8f9280030c4c0004cd7807a3692612c8411c4a062c6694c0b82ba0d4a41fc83f184a33e49e48e129813204470b4be999f6067470c433380e60cca5f1c1890316335a5eecc0b17d230245ee818917c544f60d2818f19f944d60d18d06a25b34840cb8ef6a25333c40ce8e0ea243268c4fa8379138d446e68e81ab1efd44467578f7103a23bda466c8cd118d442e16182c71b853d5e66781a51d0138be0ce81a11af134467ab8d111c5d440e31c91dc9df7442c77d9103197a06bc71e510ba216068c0cf81a719a5442e9c181a1034a331a881c1ad2702348277dcd15270238ca692ce411a4a064477d42b5855a0ad2877c1911a39055e0ab917888b319a422c50e5833a068465a4d11835634427eac21904713e567ca8fd505fe3952409c2f500511e2631c87888d5b1ab42ec939710254356797902703ae37da181c30300513f66982927e9f331f441f14e5985fe400a086c1430219376e72c8fd905fe3e62665c041007e00ec6ed4031805a00c40158cca819f033c86a4e8f838a070c6fb4da58082369212fc25f037e06ec761425f9e1a071474740d584b6095c12f40cf81aa033a86ac0cf01b2034468e4cbf805a00bc0158cbea167071473c4fc59c0a38d40ed8d8c99330c4418a8fc4950f32645434c478d1a311a6f2c1051bc942860e88eec9b3b00f46ce508983963662522cda7148a3b5a61fc475082a0f7a543cc3f150e36bc0ed8e8aa10706ec0e281c71e692b8e57187309b3b00fc01d8d9c9f4700f47d15069a46e34321b1c49306c53f7e7ef8f0d03b63a3a7efc1d5039e3b0a0fac1f50a193e8e01d8d9a9eab3a640e28f3099332a1c64c81c9038a366206bd46d156d033e7aa80cf01ae35227aacd1101a63d526e5cdcb148a3db27cdcfa31f363622636c6c718d93f1e20385309f7f0a742cc4da5807636921d9c3b309993ed60e581c31c213e9e0e18cf29f47070c0e48e0c979f01045e74cad819a03446564f9f81f604ca7cdc1c51b25363e16182c71b1d323e0778c8e906f4a0433847638afa27b2121c8370ec6090a7bbc3fb09f205442984f0986e60e7a75ec29b0f193a4631b86749d131c2c386859a84cb09947ed82631f3d099613282691f35097e12f8e8904d609747e34e8984be3ed41308fde84bf097c13682691f7d3a16132931283eb07d4283434182760c4421092ef0681392e8f38028907f30940d1883e9c931b5c2864dd385d20dd49fd8bba9a5b371c77681cf1d4933e60c981971979309686a8c2499333a5477781c31b712a1e54381d5037e07446cd4a87987e06f40dd8da280030b14000494998aa2a1c0dd81c11b5924f649e894898ab32645438c54993336bc74581dd1df1239609e88e498f7350472981911e11315e7488e090322338a2aec55d23fd2fd61df8028971f045c75e4b758e5a280a5b0c13303f1) (ReplayFast.packedGroup 6 0x7c41078fc102b6483c33b84710c4636128c7d18f11b6405293fd1b705a9488e3738676a0371c3431c841126f13f068d981109d633ac49118f729d1748ec77781df1d15242603c8908809b0864026410d84d203340864f818d6639c41768f559f024402048c29501213ab67e085569d2f00b40158cc69a5709d41194809998e20246954e299d2e38a26d3cda71bf63b6c0e78f329b4f369c6df81d11b553a667aa8ef51ede07447564da99d3236a476c81cf1bf136a60e881d51b5136b680d926d03a236b27dfcd830b5635f27d0ca51050a4a323a2c2690e892dde554872d154d186e5bb8fa11f7e357a30cc61b0c3201d274ccdbd1e62076c74c4ed78b823b5a80dc1d524d901f603e81d50b8d30fe61f901b268d19ce31c8672987f11cc9a3860f187d3ac69118eb0a4db37f479a81cf1db949a626383ff2391446e7a28ee303a2446a28ed2e70a39499e24292e52521499620088da9f1303440668cb086570e641954dcd9f1237325b5d265037e2daa932cf3503923702911d22321063a740e68e94a4a31bbc37486a0a477074c0ec8ea69daf169c77c4e979d2e06fc0dd8ed69d2f3cbc0e28e96a44706fc0dd8edca3cb06f40dd8da090a71c3420b885326b9046618881189eab47947aa4b0f9f6a365a54ecb0f153a488a7d3c28927d132de6918fa7196d48366fe8edd03863dca1d8c3b1241946d694f81faa243020448c501b87fa11d2725d01b1ece06946b34a9d961e0e141c38a6894fb48ec54e838706fe29f254eca9d06f62db2681d1b51c964f3257ad1211a0644841bf838515e948069008bcca47b34540cc8eeca47727d49978978a4731afc5d25237916a2e4a911c9a3070625e2587ca9d13ea0e0458752218d9e4caa90ed0a907410276071934b236e0272758cef903a23ac234cc68f0d320cba85dc489091642ea7cfc14f06963e7a8a4c4892291147632e82bf057a14741438236a41b305423b5205939626a41ba897c8897112c051516592ca26144df839912dd447e63b8afd06fe2c7a81fc49711d140a607192729edb1b3c47645b9849e01da2d1c5b90b4616c42da8f6ca04b356467783131a753e260e281c91b51035e06b8ac28b73168c81185b91edd3e0e1a4834700e929961c38a649eff0df41c1899a9efb009c94845a3a05240942df8f708b3b16742d1494d82f23b022ddc5bb22c916b64a6903e851b0a34853429785ae0a5a2d1c5a31efa16a42d6903a8b473e0c7c485a51efd16762ce85a2a07f48342d385af1f0540f614380289efb40fc2df90408aa738ec2a945bb8b6e16ec2d98f7c9f0b1214963494d8b4248122d1d03d129a3e122cfc70d223d16762ce85a30b3e3df281ec5b50b7240f230fc74d0c3d483682085c11f1148162d985bb1f0948065da856713ed47fe73c8ff705fe3eb28fecdd103b63ac28fbc5610ada2efa48fcae9123e2dea8f3cf351cf206446b851e18ce21f0c46d51dfa58602a49a5808508e52fce628818b17e544a62bc84b3279537968948eae9b0f475c25b8d869b9f37946e74e519a7a39440ce8f509cef39dc79981911add46be5b78b11167a2f1c8d68adc9eaf45447ab51258e5a46ba247c48f224915965c98565176947765c98097153d476e19e8c38a3af475c71f8d2303223be28ecd1d91cb93e46135826304ba3e4272ece5d05860b1c6554e5d9cba32c28eccd8f032236c68ec82c3058e36c28eccdb9058a3c1a6c7cd8f1c9e0b146c9490f959a243c5ab4bd595ce19ac5ea51d7a3ae389c0c58cd4a3af06740c48d0894cf0bfc14e8a66a0b3280c3968a04875b0414a6083ad2201403e8d9900e86134164a3b8308a38b3b8c9d78f449b4f07540ed8e9a85ef0bdc96a8da686071e2415d828b060546e6a0286709eaf0a147ab9422a2232dbc5888a9f167a514c5e150b3a16644428dad1b5038a070c6fd51b59db607246d550b3a16607140dd8f32a1673a6c0df8edaa06b0f941f590349c2342cc70851b3880e100c33b51b18c26486a8d7cb7b163e2ba45a58bd7235b0cf418b4fd38c7a3f4c86e51a78086012423a51899bd63d4a8bfc6f30ced45f61db85e8a2a302e48ba514f887219d28a4c48b00e944f61eb8b4480c3194403048c9858e232289ac8c71175306e60d941f0c961662896c01f2815176e42b82a50bb543961cb8a52a11306744754459881a1162826c397181d3fee9bf90e51dc6070c7014fdf83ae3722719cf2f1ad606447394d9f9fbe367a62ac41d209924b6759846e912b24b462a8895038e42225fbcc07187a072c5fb4c07837a07046034c499c66314c61881d918913a1682a832e9c7b06847cd4c5f950e119c23292c095b725245fd420b8b7e082a4a4c68d1c7924b60b08948914b050c7424731925a2292212c08f0849140e0a685028c3f00ec39844b9827612e224fc1530c6909362e7824c8007187c0014415882a127a56bc57f18bd2436355890c95571c3c7fd4a5f94be2b5c555859715b5446e76d8f3303a640ba6cfcde31b3e07446d94e339c6607040e68c349c6732740df8c3c9b8b304c7198c5080274f6c0098d9f038a3712877d4bb19cd43960e381cb1b55402e77981829ffb39c4a434cbba59a32ea604d42f26412b4e866838f01552b260208c08958f2b1c564856515a52b1e2b58561158d39f673e8f3b032235e27cac1f909ea07f27b2c68527a9)) (q (ReplayFast.packedGroup 6 0xe1438b8741109e18b49cc4003801e436c5e687ed153e477491b8b93174a003c00181b90dea2ed42bc8b1109260e1c32887030d5652cc864885710aa213c42c857b0fc21ffc3b98c5d24564dec8ef8479076e05845f78d651b02082c26c8427249220ec1cd810705f24dda3f6c00f0dcf1974144907307161b9c15e477f851e45b45774733a1520e92391c6ab18b5086e9988c71071648541d1839f0d2a0834947821b22d60d4a1b5c38d297a0daa37ac17928ad126624c894e8c9b0f1432646e7a6060e8a356cc830de9193635c93728c5f0bb48248f810d9e3d1a30fc17924d641822fdc64d0d59003e0078b6e8bb35244a4c42a58d6e4db2007c00f00060a9421d9239174a17ec9468bb50926176458845fba87a003a2fac2e90d4e16122ecc70706ee0ba43538585287e2e4c3918577071e2a7c14083610f8a1e9c4428bc3078a21fca5384c68b0b1c1c31743d9892650fa152c019001f2bd4007428d86961bf446e888c801f2dbc5e682a5001e129c146843b24720a94351800f167a0bac5d2870721da2f0c2e4864b07b22ed49008493183d0f661528947092e0f62007c00f17490a961528bcc89cb1b7c3708ff288ab07ac1d242a5851a10ec56e8ba50d4648e458882e908aa0a945c984c58b1e08ba152c2e905491156383928d176a48049f284930f8a1f2441d88070c5a0042152d4b3109e41fc9f2816128ad0a365e680030d6613949018947174a002c5888bc70d5611549738bc3054a325c91b9201092e0a3222acb3d0d8e1cc43838add06620a0c22a866b047e1f1c3e29145104617d49c844a7818a2b648dc44878c42116640e87ee88ab31e441e8aea887f1b64308934307f217ea146c57121ce0a344a79050854b215c3bd82a52432511c54f42a5928a18041529423153d003e4a3800f08a90f662e78ad9291a32142c783d9087d115606293f520fa41ec8a4400f8af6163ca23800e88831aa43f687330bb2131438b443fa0a22d8a1e9c3d327fd07de36586b10efd06d65f4882c813b02ac051809d088210fc32d808508a902864af8f7a801f028454f40038006003c010d1b31d01000e84989f700322f340058ba503ee187c2bd800f0006116454f8387036a1164447802088b307dc8398003179a002c5d281f70c3e15ec0078b6f06fe11640dac841097617a45e186a9036a2ed444790c9172506d629792f50dce06d222cc52f0b0902865e68bb52402124c05040038966000c9e58cd680072f340018a9f070e12cc253855b0d6614bc00581f70c3e003c04985e908b22dbc738888f258615e40548545003a3c040fc44599786325c42b878f153e194c14082a904522c42050cbb516de4a348d085e2800707dc839855b179a07dc30f80a1189e2dbc1bf852d0a5e2e944a3857b21ce4a345da84590926121c29d8075100e000c42c8c97178502865e6855b0a5a14bc5d281f70c3e15ec6278b6f06fe251c87380a1251a2ed403a8493000614ec5e1880710b2325a010d2c3269602ac05487c30cee00845928a9a9c631c3c0ab4cd78c3e313e2c785788b0b45dc32e8a4b0b0a508a592c60f164927ce4f98c4e83ef27dc00c861f19ae07dc0078e311c9614b489f90d7074a223c37990a9060e4dc433b8dcf17ea3e3424582c71176249a725c88f0add38c600792632845348e1b983a299af163c30f472f878a1cba571c6eb0749292e89792a88fe3392c25b87f09217292c4858d1703123322416ce311a26064477547f18fe220b2373c6e728612286a18892926b9219610f88648fe32284691819f19a91c0636590148c3f003c931800f0c3e05741a78701154219da380c1fd1f3e07fa30fc00f074910b66c7819d1cb9003e0ad800f25b63f1c33b434d845e49cc0528085167502c634f8f54801f003c10790932366251c493407b80762b8a007c15b00f6335c96d80e5001e0d340f4817925b6435c20186b3003203940ad839f0716401c84e848522524b9c1d884cd18861bdc8c780b0869b49ac02b80a7925248cc80a400f82b6335c07292db08061acc00788630e0207a400c807b20a606e41cf848520524b9c1d880a706620d342bc83071fea37ec76d8d6f205e3fb480e813d25d22e4c21682690776187a1a6c41708ee012402b94230721029e41b88db27b1003e66b92db061a100c359801900f6414c072815b24d601d402b800f069a24a437b90152862156436584850af20c1c9ae8671014e2b64198902f1ade36945c980970fe139866fe8ff71fde3b747e88001819a00026a8c2c705963ef266bc07b02b6083c33b8fc7080e188c840473d8d2a405237bc68b0d261bda30dc61b1fc11a4678e8e670322357a0dac70d25a501ee03d839e81ab354473081911e2901ee0f581f103de056c0dc928325b603942018019252e424c92e858f0d2201ec8c79015090a02c6183913500ad01ee23184030d661c0400c86950d961b9c24280d519ae0c1c49481b522020cc46b790311e663fb476d8dfb1fea407c06883e900f602c409e873c8d234a0c96d845f0d22405424292a910391a463478691013a4a66158935ca4bb4a0c96d845f24ba129c00c81eb24b244a292ec0e502b64ab4224925d002a02ac186800f26b94a5e07281f105ae236c41b528d976a05ac5b74e59a51a3964055528d88a632ea1d9cb2520960eca945d10107214a268ec9384a507) (ReplayFast.packedGroup 6 0x1d3c28741f58a52125436681f502ea2aaa372cd91031236da291c3f10a451ac660a8c468cf7125c26446619f6e3782317cf291cde06446b345dd898617722fac1911cd917b622184ca8bbb054c8bc458f9caa350c0c88f0a8a77054c96942a98452193c15444df8ada15ac59544c583223a0a21acafd16160cfc5814431874a0e7c106866084370a241c5935304364fa41cf820d23660d3c95f40bba80202ea153c3770a750916249857d184d02ee05d85f5048a0a9a1eccb0921b62c0457c833f86f60cfa153c00314de0a9c86d8afd28de0f64585833f219a2c0a19fc281012e19547734245817617d41538003048a0f6454990db219a19ea122c0bb0bea0a9c86680bb0bea0a9c00183d9086a0e0486d84c50d7e1a9c32c800b0e121fbc9ef86b10b1e14ec4a08b8d0caa1adc909936d09be0cfc19982450fda12cc21885ed20da4dcc54c86190eca250c44d443185020ba43538381176e08ec11490ad1a1a47ec538433f8d4e145c35f8431073607ac0f88d6d1ab234146a58cb3067e01f2218cbed070214ec5c6828105d21c1c3f7800b122e347c23c845f08c6191c6bb85dd08621f1c417836109c20624677929f0f5117765db8fd5045234c226fc00307b210d41c082a721b6131435f86a70a2e1fbc32c93df0d621adc9b6858f0a762e3414082e90e0e177419987ed096e12cc26f8d870eca08cc9b98d3304522eda26fc333070216bc2d58be7197a3474244853102a2057466d906909be08ec218882e8bbb360c7df85af0912347c10691e11ada352c9ec8d3b05862b522c7cb570bb22d9a29dc5610f5513165de85610f8110d61ec82a70006436c3728a97154e2a0c2b0853a87b341e4153c0030e4a0a9c164c7e3175d0a9e44784c500060a9c1ec872d08690a9e262800316ee0e0486c862f0af20c1c2c7872d173a2efc574809722a6195413f8d6f17de20143c785dd05920a9a2c7cbbd17b21d0440c8b9a898b163c30f839100061314a2b81610b1e221430f8b770702205c28b872d0fe22e742d785ab012e34546b092db1ac5205e1c08b7905021bea33dc381170a2d7c5d082e9050219ea3ffc37f14c91fc62c7841720324a1c4428333222e1e443f847c1977a2de43e08aa68fdf15ac2b08b8c8d631ac43d58a83012e2d5a3d5c4930f551fb696d93c48f570ba40b58ad8886b2e6c58e8bbd16f22a9c21a86e5a8de21d22ecc57d092617622fac0bb20de223ca2380030dce1c9437283d90e5a17d45d646e5911e1b9c00592c728461014300865d28ae167c13e81610006447c39286fb0dca1cb45d74725963e1cb458e46e582c21bec28b86a70e5a2dec17483610f8a205c39286bf0dc91c9619b833d16960e9410681e723c201da37dcb9b17b22de4a5982e9228117d65cd86fb16f114ee249857d02d61afc2fa853a8df70ba41bb8bbd0f562b9a1eccb7b17b20f645df46f59fba3e7417f8e5e8c5f4dc492287ec8a3b0e2c6389275046d11661c286f515f50e161c08377070a2a0221ac2e911c10a8628986fa8177116405d8019111e000c8fb82a1175e2c1c5d08a93170a20ec329840b012e215c3bd87e1086610d423c83b70bd220c45d442a18c3a000c8fb82a10c5e1c942be851d0fde47ac355884f21921ffc9498b568e4b2d9c5df8a97171a0a0441d887f0e490a8630e82a1163e2c2c5378b030caa025c8a990c9100a1aa43f0882d162d18be8fb862f15522efc5ce8655012e124c2be91531636201423c877b0fc248ac1db85e917a620c69b492188c5f47dc355883b10ae213c3c787ff1196124c2be851d219220c465086530c5a058417c862f1659232e54b8b8d10fe417413f90d915a921fe11282290baa2eda3f7cb7b15521f06174828102d60d843e58ca08d6321fc54b461d8fde2e641c28a6e8a3b2aa46168a8a81771164001858f0032187c57b80190b1e187c1c8858f082e515c05d8489222e49ec0f48f608177105c2c792870176249c1cf43c38d6218741e14459803229b40058003288e116432e888f28461f0c3e0830d0c46473428e8a9b2846188c005830d239a147432e857923ee17ac1d2881d0086231c465451d86a2147449388bd0736504256cc58519412a6e46e8791074918a65b38629166d11662c78417250e1974a1187c10b1e105c05d845894db0a24387800b071645dc99e865d26f23e9a4a7cad5177208fc59b4945815251fc055488d9e3222340d2818f19f522364468eea800b3f6c6568004911b06646894885a58642d48ef487f812e2e3241ec5cb0cd6177241dd1eb29662a2a416d17d24551fbe58f838115511fb605480ab258600748c2806916c11d0658e86ab17b11bd61bb837b14d9189e34984ca87b305ac5d78b9d163e1afc24983d918ee17d21e9c61107a5004617486a302d6159c1bf84930d7e17d4313918300211bb61c8865d050a4d3c8ba92e128a20aea330cf570721193649980748c5331e456a4627909e1ffc42a87030926159c9ca4003a802000a26cc4db09ae3b7a1c3c62b2195082e330864c8007000c4fb400f8d6634a48804003801e436c5e6820b153e194c001800f16221bb4900919910ae1dec387800b267a0a4c32d8b11153e448c30092190c9a2f0a17cc6c70e81082e588800f210a48048398ba5176a2f340b084930d561c0c9989215167a0b94363820b0c4e18a495a420b8d56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2721b5cb0b0a4e22f21adc59914de1d5c2468aa682cf1864933412b8a56142a08fc65d0cea17ac572934120520f6c3b240c18a52457a05fca9d16ee0e0439240b5885616f42e18c64813b02ec1d2820d041e027405a81f103da047c35b9439025602ec1d2809d20de02d4021820f041a02fc1b581f103da047c1cf90630cb21adc38e94390c3218042ad80ad25860dcc00c870904064d4430987470f3211e423280c127b21a6c95e827d02ce0cc45c3878d07c6096c4878bff012e102c19e894f1a69059e5f38167163a2de455393ef17a1059e398816704b61e543cd835b0f8e1dec411889715c24864556479b972e0cfc5dc425b965a2c9c19f8b3682cf16642468a6e823f196435b871d096e14242328674816b027415280bb074a02741cf820f041a1c6405a811f287204ae46d92651545047e0b3870924e217740118ad9287102d605d83a5013a0e7c05f820f20c612542ad906f248a0dcc1b58019041a080c9a884d10372184c16b8747023e1e6423c84050b2a49ac10086190f2204a494f83b104b604ac93e8477081202d4314cb870f1a0f8e4878655012e10cc3ef87dd0fca1ff483f87750c5206cc0b584e715fa4f9c5b840b5a70a47647c482e10f3e1e6c3e8874d016a37d41f18df28f334f1404e448d94f6298c552833d0f61047ea1c809c817f433404ec3a5041a02ec630839f013a07c40f6811f15f2223c970848d0722048ca6084a10d6248b405f85118d1a1a5434f8e2f0a211ac69ee8258891b2be432e907315d6123457287990d621a3487690f2891b19c464c8674823f02ec1d2820f013a010c64481ed073e0dcc6309063041a4d4426881b90c26223c16e92e1091a0e4449d81131822047a49dc07710fe39dc77488e19696327c5a4411fa98201dc083811301ee440449487410c32047c54f845b11c223967748b3c88b73eac7f6829d1add047e132807716ee1c94613845b11c23ba408f8ab51d8a0b0c75f448d80ee0e7c1b981b920e64d3c2469125235d123603b8b8708b73b6c7fa88e51f9d02761cf837318c202ec1d2820f20c608349a8893b008e059c6448af908b62bdc616809d0402197483982b3025a19d457d8ae5003e12343268b5e88b702ec1d2820d12762be463090630372116c16e85c695f30e7c0898bb301ee18ec32e928a88b724ec023839f18c202ec1d2820f041a196c57c90c508b60e4409194c10efe2b9222dc65b0576116c93289289767044c5d986710cea304464cc4050861171e2e3887e985b165405d409d872246dc387809c96bf2d7c8928725170e29d25d9c113004603dc3cc8ae59766094249dc39f18c202ec1d2820f20c64d440dc82d70c26165485a8c6324d6080416e8489191204b494f88c7180a096c5728e7708a2365403e893b159a025c6834ae586e6221483982b316be44945734adf8c7619d252fc2d7118e297c5bb8725185a2b942cb8ade991314a424386fc8c27184c8f74c858d9a14a499b850d0dfa012440e4c77a8920e145bb93b71fc931c613b86712846195c11c4c63a68a19d2630c0bb20c652da62ec72d17a6476c5a54c4f95ce30b63968ae8984f1cb45a58bd717a60b9c6304c1f9ada3fac14e8fa897df395c7eb82ff1f2d2fb65f682ff1baa3adc0008f8e97db38346c980011c9d2fa600c843b16220cf459e45eb8cba17aa5f3d11108752ede2d785a718c917ae57585eb176724cc12c4ba9a19a25125d0cba1032e06a470c4ba1998a064c67d4b998d66113a575c21d27811fbe2fc905a8acb2bac0d58d8f1ca513ce3f78564899b1254266415789e6055a5b0cd5f0356399a5afcb11066229d2592cc991dd23b32464c26911910d066098c891856326c1a08c629637226c8e341a1834a06846514b0b8a56057a216c42d1b852c261388c0c8907038c2414b01a53e061257dd1f72401171e73b84511b2a09a403e85c700f2341a57cc61921a52bde8ba927e93a310a44e84aef9c12393418a8e6295d739746a04ad98dae1b6c64146138dae50b49d686130f211f8e16187e29537098c134825d1f152a5e0a481431cd525060a1894095270554a624a838b2a2d1427c91c083f304b40fc4a818e1e4f3a538c19d1c1929b6163917294cb1b342c5849d0a164a7c81f4941827a382a08fc13d023d18f631e901a922f39ec0d58d728b9f173c71648e1a772356a250c4a105ea0412465d26b176643ac1eb92fc8d631e6434f86db025a1ac4288489b8d0a1a2c28545f59aca17d4793487fa6ee21fc0cc8195198921fe67d81ab1c3121d67f68dfb1fea3b6c0008fce823f0c4408f41af9f62342c0d7923c909b3bbc0ca8e3490770fc41f29036906313dc84341a79062069c0d08e0a90635154769402f805a00bc715482f825a07fa22cd35b025a1b6c22c482d83fe07f4094939a8fff113423447f98ff233440c58e228ff306740c48d048b9f173c660818b1c29173e0ce818919ed1166a4f85ce870b11641c287fe8ebf1d7c7f1479589ce2dc45bc87951585148e04085ce84c309841358fb888fb0fc423e87f90a450fd613583f48b9f1d947bc8129030d02262e78088903300f401d8da0902f3d7c78e81891ccd20167928d63032239aa01fc03f007637623f8c05d00b60d4a3f6c39104620eb23f1c2c71bb11f067918e69032235823d5c809053a391a3d4c21710991d0613b82328a1f) (ReplayFast.packedGroup 6 0x9c413c8123266a01cc1cd80bb185a0e149a89431224615e433890dd0cae255c44e83b10702186a091c09d01c200140ac8c2d0176048c0b8c12d0db60d1c24a92c12136142a091c005013a05641a980e1251e223c05540b7a19a1adc90f9244813b027415280b6813b027405d8005185a02dc0ae812307460e3438c8171068e20bc550812d293e07ec9ad8709092a46ac29388bd1166061c9d1850e82e302dc04e83a30e362184002412380320e8c1c792c307c620bc60440b7816e02ec294809c816f02ec9a88005016e04b494f84ad024605c40f98841102220fc2e7890b058607fc831845507221dfc2bc41718246001405d80b7095a4a7c9a8843105ae05c45fa8f8d08aa0b1c161842c82e302dc1d18123013a02ec09684ef025213ec02284b503fe3a7c1c84123813a001405d80b7025a50bc0948c2d069a048c0b88a8325c105c605b80bb02520014096942f185a0d340fe8123a7364d4c99040b78176001404e815d016e05c4091834707462a84a214171800a02740ae80bb26a205c40fc91b317e202dc616942f261a0d4c6ee8677286209d483380b902e642a444e8bf51f1a0e44111846508aa2d1416182dd1ca1088e4ab911883f302dc44792e082e302dc021809d000a02ec0b98087113a07e40b88123044e0e420b8c09d0176001425a852702ba30b4a1783531bba09d40ff83910e1e187c0b88c0106ca0d9c2bc82231062103a113c15d068e2a8496341ff800a02740ae930d06a609d405c41f98176027405b8173000a010c9a080db07ee001404e81f5a61a19da0b9cc2d03f5051e0b98141028e3a1a0b9cf87028a3902073c4650a1102e649493ec813b027405c81f3000a42a405d8c2d163630b405d809d017207cc284889b00860014854889d01ce1c3c30f8c0106ce0e342bc87ff0dfd039e05d8c2d013a02e40f9850901ce11949e240e7817630b404e80b9113a07cc284839108ca4b1a05cc005013a42a405d80b916b602e4002809d215202ec0fa8005074602ec6168173013a42a405c818502520d3c00c86cd03f20e4448e80e70af21c3424e884507de1acc95b87830bbe0bda073c005074602e40b980190722027405d8c2d215206140948425008a0d4433480e708864ada092ce79033a3dca073c45701ce29ac1f740b9817630b40fc8005013a42a49a88173017216b40ff8f8d095a0b5c56e83311222231c30f92008173001405d8c2d03f202dc092835304f20e8c05c86710cb219742bc861f072102e600280bb185a07e405b812506a609e433b84470ce102de61681fe813b05cc218804301764d446168005013a1b3458083510696475c5db8495030a0fbc95b8905121604a453580b701722aac198409d82e630b400280bb044e475c0af8bb7087607ec36f812d024a531404e4227985a46d20b9c22725c202ec20483d9044e01fc2048919044e4b8405d8409185a05cc00280bb025a0494a278352844f02ec2048c2d000a07e4113843126424dc41ec942e886330b40fe4227a6a610c405d8c2d044e29944164227886230b405d86cd03fa06140228129044e148c212870d25320e8a218c0bb185a10c40fcc12303f24f8422c443181760014616942f26a60d344164409985a001494f90a903f50fee866839087ef149c7c1438187020cc21f1d2c31f2907d60b881f5256d0f6624a8b9887032e1c396891e86d7422c333435b9cc6354c0c88f1684b71b6c74241e9892a0fe41ff85070d0a2a8a0bbc4951136478c2844173892a226c22741679a02387c0ce8ef082bf1fe4632411f84ae0964037892a813b2f8c6924005813a00140f383a4807339842d38ed91bf23fcc7e680011fd5002e024820f041a36143c883f90ced001600280bb07020e9410686b7041e02741cf838d03d2520c3849351092a50f40b3836b287209cc3a3803909ee002c46c4039800a06e405d9351070200641d2820f013a520c0f4906f073e0e34a1e90cd041a059c32c836b0d6e1c7425990fb0eca08e4a1c860104e61d1c16b811f278a11e4499855b06e6080c23b84090c520b5c00c835b00720f645f78bed00662b9a01cc2d70e62096c21a833d007230e4570403980722fba08fc66306624442002c15f000a0fec05d84ed00920e0404e83a5073e0fdc981811f0e1a187c0b981771fa60e4421892bb0cba13b427b84b50a920bdc03b82ef0fde228208fc09d074a0e040af8005017613dc276839f00920fec3c88c8507ee07a41018fe70a2605849a8857905ba047c1c8812321ae3a7c35c91b108aa0f8c54f91dd162232345e643e3a2c61c945bb83e3177a2e6c5e88bd523e50f8e39686bd07c5116e22d8a7516ee29a222acc4f15b9047e1d2839f190a0dcc024879103d208349a8865d071645d4499876523c231c43a38b5e800b02ec1c08f65013a057c7f3935103720e941cf91b3041a083c0f48c8525821b6c22a9303023e05e437390d70af20b7426683b7091a21d44638a5f189e239445d8619000912363a486b111b6009c98d83c6823f02ec96086db0dae0dcc0dc83910dda047c24691af0cc512368928b871cc2168443a85790a9611da22ac381074a02741fbc1e921690f8e3968bd316962f5c3278229067a180c352415f8702027405d83db02be0e9410781e902cf1424024889b092a132c1d783f7111e318c0b383b087b7520c1d2438188aa)) (q (ReplayFast.packedGroup 6 0x4ab432e801f003a020c83a82b90b9a08da1adc70d226e12148e641ff81c2084402d8341071e07fa1a0c70d0722197415882bd255a007c00e816920e90af689b859e809b019ca1e804c820b0d6c1438e328173073c65840b79e6235b40c88e74809b0ec400283a5057a02e406a804d070a02dc3e0810501ba199440282878dc6254a082c3850b1e1f0406c80d504d23a5c13e810500762a5c40283f114da1a42082c38504fa04142fa858f0f82036406a82691d2e0014889811109ea12cc4a088190d2229b403e83eb1e3d09f66c88caf032236da082ccfd198e066470d40b7809a02e41d88005074a0af4033851902b602dc2a28005070a14640ad880523a20e142c780d50e1a1b8c21d8b770e4a1eac11d8a990b9a195c32340b7a2264c9c24b90e7239101369638005074a02e432e910307620af4033851900b6056c5828543057e4fa432e9423016e013426540b9876200141d291d1057a019c3868373072224741f18545056a1c342a28173000a474448e865d22260aec56f8c050a3203940ad808b21ce04e402d865d05762b7c05c8601050e0a2c13e870d0a8a05cc2a18463020a0c0c01483b7078211541a0830b0bd60e049444341800a0d0439283f70e5a0da45bd839714b90fde52d86fb02c62de21a0c43b16de43941ad93850dc63e247988ed920d637e2082c10505e21a542f5919f07020d6c9c2834123b236a46278b8a87c70f8c156859e87c719743c482bb15be2c1402d851887630e941d88005057a0384332932322424b1a1eccb770b6e1d7a1d8c39f07620ccc03343b1a58e0e9438f800500ce15342a382bd27124e1c93443698e5a313c5bd8b9d0bf62f4a050c0a112be38dc0d58d1a866b472420084c6866750f41c842f788964d2a0b9c65d269e05cc63442efa77e396a15ec3db00ce1c3400283a502a62f6c28c80dd0b0e105c97a802582a6044c0128677295611c42ee85f7260d0a5e873894483fb03d487840bb83fa28da042c3331815019e05d8067010a00140c182f7107e21044088bdd052e1c2c9088a23111e1c9c86785790d0a0e3c32c93c528720c9c2339405150e474c8ec83d8852f02ec002806705ee060c042883f12162f74420859b111e15e4384838f0cb24f1435b84950f8619c4233848908be0c9c13c845d150e0af41a482ef23c2003414b42bd800a0af217bd1d12826056401a921106a502ee0338085000a060c04e80bb02e345dc0b840bba302005c0aa80bb072219649e289210ce102eea1192c7080a256204ed181002e001404e806b285e123c908803521764f142bc81ae813b0014a0981af0986442405d857880cf019c04e839f02e3227c1c8403581ca19dc90780dd00d601b42cd87c308e2195c01a4067866a00141d286650ba6474403382f7013a02140c1921102e20dcc1c894390cb24f1451190cf08ce501412b83b106b631ec62b91d906d20f660028a1b142a281c50c85d9142d0ec61a08d9f1b5247643718acb156a298455f8bfd08750d060028341143a29645168a3723b20b321a0c0050dc60ec48ec83408763396c78781911a9505c6a268005030605c21a0ca11067a283a19ac09d07f60e7a033c085013a0bdc00283a50cca019c2e991d10b364f142338463092a019c32c888f000a060c091850d0db646e412b83351b3e36a48ec834106b6315c1b4c1d103b636d21a0cbe90dc62e1c5658a6111be2afa19ac00503060cd41ad82bd857a108a19ac005057a2fa2033c00503060e441c280d5100a1b8c44780670af217d215eca4f1476290419f8a0c813b45dc0028085013a223c16e857903060bdc15e884086631a1431342f7800a2f6c1d242bd8ba64b1c2338da70b8d02de15f941d057902761c7836b23a20e9a042c085016e0274908942e813b0bdc04e8ad3072102de04e82f7072202dc1d241fd82d6293204ed06f013a00140c182f7056e0ac4198839b03f90cc617b82b7010a1c2c1d280e11782223c9bc42f7800a0e7c1d182af81c2504a04ec005093e02745d4913e813b4a7c042809d05620abc8c08a230046007407b92f926ea223c052942f0daa0cd2157c005093e0e9204ec005093e0e8a042c085013a089e4479244813b021405b8005010a03842e99413093e444c8e88183013a0acc44794230af20b7497091951b4e09941a091cc813b0014042849f0306223ca11865d0cea15e416e9449252a02741574085874602141c881ffa78a223c9a54085874600140c1838f056e0ac404281fd911e292c0fc857905ba007c00e8dc513e641d2042c3a3000a166c24a929f056e508c0fc8675003a0214231811300de14ac904850d0d1e4a620fcd177111e02920bac131026a008c07e879c82e73e8493c40d5974203520b8c57905ba0e142fa412387ba392205dd3cb09824e1a04ecc131876064c6494005817630b40918005013a083c1a7818507de24141fe853e8247001404e839b02e61c8404e8005041e02ec0ac8c2d02e2048a005d1b300161422091c005013a05641a9827902e60e6c05d8c2d024621bc93a9181125243ac1b481e702ea1442091c0bb02e641944478123000a02740ac8353266a0e1413a8173073602ec9a88afb1f4a3f946b28c77053a2a7a0b9c173000a02741cd944c82e70274107800502b230b405d817102e630b430f94b6830f1f8c3304173800a02740ac835304ea) (ReplayFast.packedGroup 6 0x484436894c104b2485491886d30d261a148e785cf121608ec193893f036a057c18786e3037e10ec16585c11df908ee1d2867101061fc49678231a96a1fb20e4c7c3018d06fe55a8ab10a2e2aca0d0cadf06dd02761f8907080430014010800d02e60084033883f034206fc0339063013906fe01083a683430084033883f001a00142cd83a1282a46020b3cea719ce062c74a4147a97e3c5a01ac64708be19d2010c067001a00140108035016f054c089851905ea033a01ac00d00ce0084002911323a20e6c0a380b70ba6490c8318034816f00844478005001a0e34033911323a20e6c0a394c1071608cc38781670522435c14780bd05a245b4235846708da44044a18665146602dc33b82e50d3e08c432b81a1024618041da83b7037e1c945bb8c5d17a2165c5ec41bf800a04840df8c7b18ae07444a58cfb053a3bfa0dfc43b11c20cf45884167800a04848e8911300ce0034a60870f08aa09440b393c308ce11b431d82b922021a542ff4167a3b2367a0a3d4c1248e43840e28c0515bd0086002800d071a04841d2806700424a7c8c08a8705ea119c067cadf220100861d28067000a00341c6838b039252dc83180210242150c2a294c11216057c11d829121ae491c147911912ae45b4233846d1ed644041388a330fda033c21585ef075216f40a3816703a206fc80b423b902211541cc82c311c2173c870834926ea18ec1e991e08393019c006870f000a210494f8121150e0e948c082f5220218ec14787c30115019e0b4800d00ce028644790db0add019e00280a100ce05cc00641c580ee49dc1294173a3a20e7c0ac83530a322b7c88340a180ce487477d4067801a0d9c1c6870f00ce4cf42b7406780ce0014889948301421c9c36986850d26044426440a180ce0e6c0029483001a0d9c1c6838b0e1e028423380dd08da140c4a186770cca084460e8657101604e40b981a1834248dc39285b30ad6376c73f90011afa299c7d741739592099465f81730e4a30942de90051f660bfc7414173887605cc41d8bf901a651ea0b9d03b0dc6400a050c067000a520c00683670e1e028401a90e30b36174c332933d0f09028600690d700ce0e6c1c6838b0a9e15340029113290600341b28367214e2a04050822d098e13248e480270242195c8538c150142520c00291d10476153c889800d0e1e391400291d12226301422e832f12e2094422a88c70aca05cc48b86e108760db45bb82c909be2fbc08b90ee814300148e886570476444ca41800d258a1c7c15c9277014204865298a5b0e5a2972050c0a108aa05cc09081a18b6e48da0b9c399116a2cb2090cd6b035639ca050c45b08aa0e644704081888e10e454040678e66001404090e3001a0d9c1c6870f267a15bc16e806710263e3400290e3241e033c1d286770cea09e432b8109098e4b140108c0b201e379426884f1061617bc0508471206a0f3ca0c87d50fb603a43f3876b024211fc0e2842680cf0e343878367267a15bc7c6846708be435c0338bf508ba0b1c933845518861c9a05fc0671f1a07240ed8e051a0502060068367214e151c04087270b12008411640818a8e003424b80811026033c1d28677017e19ec26385bb066a1ae42008c1507524b3c05085ef028f0f941e687eb090102fe2c380208103151c7c6838d08ce435c5fa8455058e019e6e781a1194d013605f817321423a9200fc01f002a00741459074804b05ac51b400d804a013400282af001a42a403390e72302007405280e3258e0a5a006c025009a019c040800d285e051c87380aa828f0e8c012838f009a00343f8808100ce0d04963408380e201cc1a9400da422003404082b500cd01fe3728dc6801b019c0268025010209349638349068e038c956801f002a020c03f800d12420b541f0840307f20ffc21f937519960a6400283a305660e3c9298455028e098413e80630b820bba13ecdb11b1e0b0c16381891b85098646882611fd617047a942619b62363c16281891b91051e21d8369028e1b7c7f58f6f04c239d40a0929a828f3fc47ba81471f224a6a126c1ad05620af20fcce93038636da040c3a3004a020403385470a9e01340fc9321200e0e440368adf0cee465c1264173838a06fc74940bf9ebe3b440dd8f1c804b019c2c680bf009a019c386800502e64744889941302b20e6c1a980e501ba483c56f86772956308c9f4830304fa4bd42ee86db00490c0e845824d849a4b3a13ec3850d22163c13e82c708a905ce05f806702e60ad62b9913e82e70134033865d02e6460400b82f1068e0ad448e8adf0b3d0bc65498670856b0d1c85d41738cba02fc02680670e1a21045ee8811107e15142a1935f071e115448582c30702173c02384ad063e0c9457582f10d424dd487682b52846449c25f8302817f013403380052152153c2a3912d02e60e6c002941301ba0394937872115be308c9f48d2b017e0ccc1b483d918ed0da622a90e516dd0cce5b0901082e7019c2a3804d07461c342a7833321523e3400294a902e60e041a38349123a19748bb9423258e4cfc00b892086b71b7c3718ff8809b01342c68066857319dc1f98674820b08b439340b7820a02da0ffc4972391013600283a500ce0ec402681ff073d089e6f78ed1039e3c720ffc1ff01c21c3456f920f2956396415e822683ff0384108805b23a21c340ff835b073a))) (q (q (ReplayFast.packedGroup 6 0x118423c456586fe423c14085e306c2201c340437b970a0dec5c18b7d0e5a424c5c0449185d20a04a4d437b970a00645c089cf239e2d342ae8b290d6e487c542837b14462bfc5bf8491067a0c5c562455d80320034823454f8abe2b5a275c6cd0d66125420444e7872e273226ac8231092209c3da881f0d4e0cf42b284d510710c0e8e783031446139c181943d1446279c4f88491219e27742be8493242226e435b936d0ab6487c3ad9401134a25a219ac2830d8608fc5e24303860617bc32c9211239e0064909849106e6271c4da843b134646b410f43038b9617bc32c9211239e006435b943d219a484c90f849106e6087c86784eb06060cd44d891ad133d0c0e00c89e913aa25ec32a8302866b172c19a8999136626bc353878a866b0c5c63c833d0f92268419a899c89d727244d6899b138a27044e182e70d4e00da274c6012845124632c921120ae19d4233824c866b201c8a9430380320c0c2ae915312d64d444ef4303881600641418705100e153c150ca2313f5087e4cb8085a42250048678963130626344c48117043e264c15091d5010a1cb44ca40859326260c4c486c7130a0bac4c6877d219a50f44c38981010a262c8c9833d18410a8610f8993131a262428b8983054226344b18581130a0bac38390950efa262c0c185c7186e0c0a150c98d043e264c396943d1329087e4c4898312c626144b286b3043e26442e582a10926262c36493d28543045c363898d0b02261417587070efa20e45b987ad0a260a8210fc77d130a260c4b18989131a160427586b3043e4552150c319066e43e210fc6c9022e1b1c1758707047a23bc3d687b310721fcc248909f043e0cd412887ef079209c415084e889d7260c08b86c7131a16044c285c90cfe263c8d19159079208f427587f511dd17662bc88c68b9f140c33b45cd8d0e1a5c26445c782d605bc4b1428b851640f2031d10b00c50fde1fb92048383070471f8d8d03ae384a0e0c1c11b2e06f471341c1839607046c5409f827e03ac04f45c189ba136c7ff45bb80d646421f0cc6f139a0f845b345b784e20b42195c9971412273206bc0d7036e0cac51d43b18d1a0cb2199ceb107620cca2d6c6570c3219ba2cfceb3291e00a212ac02704a915ce963856b88b611848ba45658d8248922acd0ed13fd153e2e5866b0e7500960b2802485c709a4171834287ff0ffc6038c528a9b05bc84841699e861b8c78d408182d20202111c1690445007e0b4801e852305a4148448382d2120a11bc169046d15260b493c2806b05a401a454582d22a022a1c169106114ee0b4853a82af05a40ab453f82d245e2291c1691cb114460b48e308a1f05a47c0450582d2214a281c16924a113fe0b4859e89f705a49ae44f182d24cfa277c16915b513b60b48cba89cb05a480544df82d23bca267c1691ff913360b492e2898b05a49bc410182d20402193c169064d128e0b48b50891f05a45fd448d82d24732240c16910cd11fe0b4948688f305a488c446b82d24fda10ac169042911a60b4911c88bb05a4853445b82d24d7a22cc1692161115e0b4933c889705a495e444982d24b4a223c16908d110fe0b486f0886b05a427f432982d20ca2218c169099d10b60b4845c885705a4282442782d2492a045c169011510960b48844881f05a4323440982d21a820a7c169092a1c3c359915d030a053c7fe44018ca6194454543ff97ee30c21fec97f23d626aa1fdd1eb12f50f3e1e7896e86df4b841b7400f851e003a098c0fb23363da409843f79efe25dc1bc897287e72ebc2c18bbe86b70d6c272902c86df0dbc54343e38d522c5a1f0c165125d0f660b48ace87a72c3c9be43cf93c6160c4f6425395d6094a1e6cae7072e2de2199ceb106663a2c8418e948783289452d833d14610ed67088e3e8763073474543a7874e0ec40ec81cd03c236ba1d8c3a716d63be40ea8dd0874f0e9c1d88fdf1ddd0ec60e081cb1b710e9e5b58f72874331542ac4125824a35c21c0c68d1a510dbe09a929d026d096e46e825a86db23fc8c7436982c236b21a4cead10a10d068d3892c85df1a4c17743358bce4ec20f4c40303d10cce0e0923a865706e4195432587163e9a18fc0d922e50c0e363868285e31a2c47b42ef894a128a170c39518d90af6359891a856b21c4396886c852f03ec878429181c611248e6419b9c723144618819b188909f68d9853084cb251c4b0872d12b9098604b8b9a849b4a048dc423b88ce19d211bc65b229e191a084c6570cb6042494886768463062c69e41678f7a1e8417040ab88ce2a1a054c72d16f100866c084c51e81003605481670042003488282311d5502a6447802102ce00341c580a9052a4384055423181c250d2055d245176202aa0dfc6951291059e006802102ce4c8c00281bf122a0bd490a41bf801a00840b393230716001431a815b290644548de4167804200340b3935318120e920b3d33100cf223c9b8402180421a74033800d0c7e44020afc15f06220c3c66f8e8d03163a820afc167062634e47a7818b1e0d02de15f9103104208da010c02100ce003400291cf0e4e484434286950d261b4c3689231242a5304880863b052a057c88991d124860ae405b86710a32189402d823082bf003401080670e4e1a54880863b2422057c17883a482bf0014006870f0042019c91a87270d2a440431d82950392) (ReplayFast.packedGroup 6 0x165430c451fa0ae27da26ac58b045e45a45808868829f161c0a743d98d96183c80a42e18a8a27d2042c7030e0e48441ec865d2846021435f86a30e5a18644da82eb072a0b8426a89ef0c962c4c2ad941f18ce0a0c10f44d58a721afc3008609134627c428f84d5112e087a29cc5c90b9651044f742e185d6279447c858309260b842c28626810b1c1c1ec8a23087615ac042921113760bac4fd853913d2164428f86a1043e259419a45398e0615f4249855f23d21c5c40185388ad71aac33f4085a42226ec963870b109e41fc63c856b01090f6690883d90d7e1a8c3968619136a25e41ca9147022e508417587c50ab61ebc1b883190dc6321c58989e487b325ec21d828107b2410c4f443d9a42226ec2be84930abe2694a0083d88e0f1c544ed870713bd1c5684989e28e0f1cb4382c9e306062782376c28527d91b9e512822914191b064e6800507c115062c185408bc720948f545df8bc64754079822c8937126c17a84088abb1b0447844c982ca2f2a254c4c90952131a28bc6e7157a1c1455e86ed1572087c0028a130dce1b740068ac30a2e157455790cd2356177c4e98aba8e0b1cb456046ed95861b9c36e86ed0df71b4c378c00d0e551bb60428ac28dcf2afc8498ac28a9b05f42a646e586ee45ea370c1931ecd1b7e51e913310991b5e77781931c691b0e3468685065d1b060028da48d7b19841d246b195be1a6c494441393ae0c0c4ec40df8c76037c045426d84da1ef21b6d2210d9e1c3c45f814d06da083c90185290d661332098c13108250db641a834b0d9e0db20fbc1f721891a968ba84310bf91a861ec896e811b1b3404645938cba4b1c24193e887b3415c2c9858d0c7e0c0c4b6872d119e25aa046c6b322ba0f645ad4015802a023200fc015003d0a2e00a828a8b5b00542d6469d802a437a1d0c01507411a6e00a8b468d2300543c8421b802a086a243c015090d193600a864c8d17005439740b1802a02c2287c0150a1d0d2600a83488d0700544a64661802a3e0a1d6c015075916e600a87928b63005440e42f1802a0bc22d4c015261d167e00a892080af005402b4481802a1202209c0150825159600a87868ac7005482a42ef802a0bba2a6c015208914f600a92be86d700547e142b5802a3d8a0afc0151e99029600a8ec0814700547594075802a3aa2014c0150051017e00a807480bb0054493405b80b640ac2df902680b716a4a354059994214f4205837a808f10942bc404582d61592021ce9d1b82076c9364015856a016c02c8015002f0014108401582be028c02382b500b6016400b801500ba017c4a3856d225e029449a836b02fe31d444482090086151c6908459012e22c2021c0a3128e0ad402d805d00b2017c1b5888902be31d4023856d008601147fd854b250d09960e38dc882bf5044051805b00b2010c022805d00be2a1c44440a3a126415c00682b48093000c31f404782be436c0af804714960c92023c04302be435c4618047008a01249b592110e4e153448186d3126e0dac2dc88808093099445682b500b20054051804302be435c02d8049008e011492088350a9a0dac440912f1262025c6558cdf03860844687415f82be006449282b50ac6058c2cf45639832057c00c82b50ac6167e00288808ac7230c00b8015037205fc2b1415f98320ad400b801502be2494461836b02fe22040b18563808e010c022866086d7001415a415f856a005c00a800502fe057c90882b5000a016c02c805d00be222415a800500b6016402180450422003444a415f86d6306415a815f111622c444c8893115222449b58377067a0c5c453436b802a0174a54838f258e4ab41b5415f80b60ad400b8015000a05fc0898059008e010c14c80a30ac6057c45b887b072e4a220afc2b500b2005414c80a300ba016c1a98017000a05fc0898211056a011c022815f0369158e02e805b06a60ad400b8015000a05fc021804510fa22e447d892311aa0e6419e86468a9b230c4aa823f1205141e2b1854c88f309fc41e440f8b62373215ac2b510e60c0c43c42b590f2424c15a43d7845a471c26385070d723052149c6c510d50236831817d02f6105c2c3870d0cae103c23c808d05260f5c2cf8d1908ed1a0624a84b30a15141633585048c0b1b1c122c55f04891416362823f0c09007e32e870d003e141233fc9a7001a415c58e436382de124c175839506c61c54617467b83b2074c768466f9b963a3c522466981ba122c035806d05720f7442f409182fa024219fc33f1415199e2d88e288cc703745ed46479e2e3b1c0e78de88a8b0c0c4fb44f18a8a13c20e0c895253e07020d1cef91e52067c0d18e271a124a7c32346619b62367a323c431112918fe52989670c5b424c314c00d20ad189e316925e8c3715ec0a788f08c33000c4b3461381f6470a22fc45f0859180e8c0827500463f6202ac3f102920152272c6b309c917fe97881188bfb0afc8818fa08bf7101446d426d84da2f3a2fbc65d003d026e075809b05fe1d722f9c2791b0904ae09386db025517be08b85ee8b83170476545ef85ce18322f5d0c528650fde362866b047e17ca1c2c38507ed0d8e36383628bcf003459d44e58a8e139436486cd0b35178e21a81368bbf006456385dd801a46aa2dcc399171d147e3868572849f093c2fe851f0b7209e40ac8d8501ba0b5a2e3d0d70cea)) (q (ReplayFast.packedGroup 6 0x6e40838093035217d4420819101ba0e6c43f8e7704220c440a68e9a80a30c2c0c88107012636540dc884123a2444c73b8da703c2490c6028f4500a213d47c985bd0041081e10e87ee840b1784a6141bb84320ab4a61418d892a0f5a0a3c0e3088a1734246404989a2012209fc1e70c25032673c8e0d03ba364a057d0131da207746f7407b80f602bc0e381cb19ce10c46d140afa41a10c46b8407b9ee63a9c68b81dd0862372201fcff703ba37a2015c63f066a0d340a3803f00561b3429d402b8c7e0cd41a68147007e06ec0c6848f015e2f6c06e80e5119a36a41f88e95027e36e424f8cff1e1a032436e802b1e5a14ec36590a51e0e36c412e807a815f12dc2948e3b0d9213ba015c3e519fe00ac01e813f015e13743fb931d07ea11f43ea82631e6e107c48983cb1e060ea4965403f831a051c1a6820501c218fc19a8431089e00fc467911323a216a4157863d266e155c291839e840b06ec0c68e951c3a04ec016803d028e0d3436e823d19fe06a478e839b1e2e3c3413480d1040a03743328f310dfa081c796825f1e0e0c4c86383f108ca3cba12fd0b908da0302103c13b005a00f412f4205837633fc0a3823d1c3a06a478e8f0d01a20e6c78b8269031a3a5409d802d007a0d3436e863f089e00fc102820702b636a437e90b91e5a097e1f38c40840f08f40dd818d1d2a051c70e8cff03523c741cd8f17040a18fc227803f1e1a09a409d802d222647441a685191c66305c79690b90e02428a102c2d725123c1c1898ab2831b0d340a3863f066a11fa0a3c1bb069a18fc19a823d028e4a7c48586df031a10c440b83a7007e0dbc2068134828f08f431f8eef040a081c36e833506662a1c74a843119fe242c01581a51e66099c0a3825f07da119c25b8e2907e23a6212fc26904bd0fb601e90c7022e4c7425b8e9884cf3a5401e86dd0986055425b84af098213b474c85031e56180c79b83ed14fe3c0c13387fa83770d3436e863f066a08f422984cf121603cc24781bb1d4e345c01e802b03323dc4280801b0a3e13f47ac84c302aa12dc25784c10a7e3a648c085030c061b2c09f873f00463dd486090ae89fb18fc267823d08a6242c07981bb1a2e06647b8834d0dba3a9c09e8d17005608f448584b71d3213f428d851f81a23d4a28dc01b007a1cfa280cd1700563a9c01e863f150e08f448583350d1a13b409c815508ce051c0df8e291d320fc429287fb01a644ac27ec2691ea506ee0dd818b19cd13b634a853e899f114c1a6863f066a089c23fc14d0d6611fa113c6dd0c7e08f411380dd17b60844a098665099e04e48f384671c6613b401e85011992354c6b6802d07e2351413480d909fa3ad2280c03d005606440698e751cc60fc472b90bd04d213f608b931c89db38340c88ce6844f18fc11e80b9005606640cb81911b4e089c1cd86471b3e034413484ed1b46383401d8bdb096e03946d488cd029213a2276c63f0736191c6cf8269007a073c09e8d9317b612dc0728da9119a13a61f88bf8817302e467344538c7e08f40b18335086213a422991d12226038429e814d089e00fc2768eab044e2d645908193022e3832276c45301c20d3431f833508624744889853d029a113c274803f119e18f415785a9266e148c2ab44538c7e0cd421884e9047a0e9c54386df031a00fc09a881706de1036034840d08a613b2274c0f3093e2a1a1a6c23d001a10ec31f823d091e13a41a683a723a2444c0a68c050a7a43548f3938509fa387467f802d03523c741cd8f170dc609a40a18c171e623ddc79644fd83ae364c0c88cb0866b1c3c3868334869b18fc247823d069a242c8e89113029a4c5c8e1434d8862036c1a6870f120230d2274c333089e0374a098665288a133c64e843123cd133e0e98e0d185206442188ce6891f03cc1998bdb01ba113e93683298652075c0e98da2865336e40ee8e9480a308f400690cf0c7e00fc2948051084610d414791010d3e133c366846d0a1901461a583a5007e433c06e94130ba61994028800f8c7e108c0078434807f18fc11e803f0652003400c8a8709ea13f43598b5b089e123a0cfc6b3064e45720c6c6d7031a067c70e4329847a00fc00690cf0c7e242c54384f50652133c45f8422899f1c3c14791010d1a0c9c1c04329847a003431f90cf06520db421acb3d07322b72194c23d001a433c9058422807f110401f839b22b90906134824080a30e048a5403f88820064366911323a21acc24a852900a214042e9814d180a03240708a950dba08f41938435099e11fc19480d515ea0c2c01f8e970f82163c54b880507e242f2028c5290dba18fc2688da900a21fec3ec915d06a214646cf884b1199123e2c385788883003411e433591f230d218dd29f091e142a170c3990c1909ce94f8b5a847b08f4139821e847b08f44e389f70e1615141709093219e15cc53e808484e709cc4f88a2313ed09ce11e89c713ee48444da851f0a8a09cc86789da84e70bac1ca8117066a18342748a7c847b0b844fb909308761a8c39386d313b61b444f890fd242226d428f870313460b9c19e823d043e0e6428d84930b1a279211ec9f7242226d4849843b13460cf417385450e522a7428f87270da6276c08b82e112f2194c36886bb0d261a1487e828f21ae0b442e38467047a195c33b831b13de18041398c4b08821eb228fc63f0a3e) (ReplayFast.packedGroup 6 0x5e00285190d6203dc33b801701f2094c33c86ef0032520c0028d2f08ae15bc2544253801a005a07cc6f30019005e00b8c6281ef0014157839b000a0c0418a80f705be1ac487583850a3219dc3e08279261a0d4c40290930b7a094a07bc0f7000a474207bc005230203e407b830106a60c3428c85ce862b0c04002801923a20d4a180c0050a320b7c908839b0602005c882834b0616308ca268455001a0c540c5929f095a47642c743018736441416f944d07090b7ea11869b258d0a7e90983848483435c12841c19f4e0a240e090eb01c24b649819275073e4a141e1805c83830a248758fa701c20a2496c839f2662056413a835283534df47da8d89038e0f4a0d3d4c9162a501c5ce41a38c5a04820c4ca3f04820cfc526415583720ffc0d181c103121b8202dc05b1ede47c47b940cb87e6297205bd2d10df1026656a857d15a101e693a8683185601e42188cf1014a3b4c05b80991c1e06a416f84511a560c0475c4099814a520c1d14079814a05f40bd8683185636ac76d9275005201e404c8155237a3abc681868d0d2a069c065853f0a22126495540b7a4ea17f42dd80b680f33b4c76286830d4202940be83551b56340c0aa829f00f10b7e7668ed31c1e0bf4228429f8d061a840528ed3053e33c499192c31a0502660528ec51da6026414f8cf126463abc39981a681333b4c6d58ec506aa02940be80791d5e1a0c25c82df1a061a8203cc0cd29064c047078cf1035201e448480991d7e1d2c3e68389060249e475c44b9814a05f47698ecd074a520c9808e0f19e20bf40d4845085bf42a40d341559da60a647628dab019a520c7078edb058e0b7c07082af1d9a050c17e826905b61e7c3dd90ab061605543d491d118190b7e6d58ec51db60b1c7698cf1035245d410f40cb853233c40658ec5058e42a463e8ecd0eaa09a416f44af898e001433284af097213042cd8b5b0cd113066218c47084a003225cc4af000a310c62384c70972162421287d6897312bc002800d16b6233a257c4c702b6001428c8665093f0374631449b83060e2c991403f807e3b1a248d4611db1123e6588ce70386345a246c70f05120e2c2c9447f8e5a424c4bd447d8e5a27a2229d1390f96481a1b0c28106fa15fc0b7908f0a9e0d84403867d10b22312139c273030911464d58303212626a433f872d04791046208868b0a5e45821fcc3f9245d0ad615a850c851b0a041ba87390551094e211802a832f05d41b6834b0032094c721417586da00640ba90c3032e0e420bac28d0cba44341a5817507490a361b6834b0032390a0bac65d0696114410f800502e9094e1868572832f0d2c160865d221a114445f8175051a46cc34841759eda05343678175042204640708253032d11461a586cf0c464052032c9cd137e01944ff444f9fa23fbc1628dfc888b111481385a7204511162de85ab205510a617582830cd608fc44b88150c1a209c0e7945e881b1944205850687eb017447f43ed8a9613c41cf43e58d1a219204dc13d0135045608a85c087af001c6ca407580ea15321e5c1b901ad01162b3804486eb0dd424842f7804e2da2127c6d9049d038e07182f681bf190c06f43b18e1e126a095c49502550e8634f83a082031a3408043ab8b2a232a086c03b02190ea6296852f00bd0dbe2b68b4315e6178c53d43598e5a26ea18ac315068704840028335a0b208f218ad211219e415c0068314815302a45bd4315935a0c5404289bc862b26b44de837d12e90c3e30590b684cf14a4999425d87320e5428b4241946e006451c423195de08c472783131c1908c6188830f1c0d0556592815484330e645a441978d0a0ec205dcd71196207746734025817600940b18b648317062c76a8f2903a2404a0c5c67b1e3a077c74940eb83be07846d04007800e00142188021848230ea003c0050042198c0758ef700424a7c0c584671e7a001c7a085bf216618fa003c0eb0316119c79e8d071dee008425d8f3907d610a42368f3b07561f4c3f485c3000e3c420c5c02101d63bdc94f8f451c4216bc31f41559f9e2c9476d83131fe903ae01080eb1ade062c7b880dd000a2f6a075c02101d64a7c10c8335111a46040aa802317e6065c1858315046209c486083530d961122118c2311ea1065e0758021035e001419a888d230203dc07c8197020e0d0c12e8267220218ec14787c30115099e002826724220f842f3834d88c2483a133c005144e05ac1338a2a868700141b9834300320d2c5108a27145e05ac1ac8a2b121a439c3288a2886871c3c880850312510cd607593fa84cf003496e425d800a0906387870b0e1a0f8210cccf103163aba0cbd29f21650466366915a81d7001433180219082037407581970736114443f8e770042097410c402184d22104077813d0622074408c8769000a1efc1a186e30cca00820cbc5f51f76065c66942199c1e0644678411d8f721d6425c40eb81d6210400bc0dd002d03ae7128d070432210409c814d02b23a6c43f803d01d6099c08e8767066a090422843359082056c01083f107ce3cf42328e7c84cf21040ad8021029a3a6c26d84dd1e8a11b473e4219820e024c0d485f51082064473b82191d360c441cd887e8433041c04982191082037412ec1ed043b053410842198126041c6ca8107012606a42fa8051012621041cd845110fe232473b405180a2)))) (q (q (q (ReplayFast.packedGroup 6 0x83c10681ef03ce08f4041844f0b42231c2d585a7073e06e46d28763075603a40508c031bde37e46fb84f90aca100c97e92ed04ea0a441b58ca912fd03a61cf8c8121323fac7f484f908064bf4976829106d60a7a050cdb1058a03347e69255096613e43a88fc91f323f2a041c39f04e237741918257285a4d22019c39f03da083410782d72502377419180830b6219c200fc1ed041a001400f809905ae00cc10f40998cb24f1424491e08067007c00281ed0736002494f865903de083c04c8bef22ae363c17f8032813308f405080e9058a37f42d380991bf103a611e8fef0b4e02647f540a1847a3f442d38fcd013302842b2401f83de415c107820d03de079c0f6839b003e001494f81b90686065c2d88041061a1bdc37e873d0a52100c025855d026614dc6fe8fef1fee39e4810903301d20fa4086401f8c3e007c1c8400385ae000c92c888f01320c1c2ec40b981722d0a073c005136d02e64db80e7168202e459780190df5039e59c872d167e424c5a140b9968602e45a08b3921261cb459f40b9803226dc59f8aed0d4e436c5918b390d7e003415391ab1665028613b8670813f35446ef82c31bcd01f623380e680e30a540144053911e2762024c6a122ca087c88384e68083015c33b403d8afe132491491a4802f12548e3842701e5003e0ac801680130014228400182b60534677800119da0564671828702b60534677815919c61b8c0008ced0b7a338406c83f104d2054c65c802d027201a4038869d101a0af439f86cb0082412c675400182b205346718ce104d2056c677815319722f7c0008cd900d201bc0388691001e006400482fd19ca0bc41c08ce7229623a42ad84e519e6061482985a711e208f42118ba5167a2f342b8921509a6100417c400980321b740ac814d19c6054c0ad813900d201c41a287b90eb21f4c17886fd11d201c4037869102b60534677815319722f840008cd902b204e408780e9001200f42bc866d07d900f620f8443077a33a2007c14d00e201bc348815902b633bc0008cd919c61b8c21d85b30b4e33c467980a122e100060a68001007a0834007815300921a82000c20d007a003c0b0815902a6000406a86a0800300f4000820d001e1a840c98d4304d2056c0b08153100a03b431f81590272169c3718d6725e60c2c1898d3700a6202400681f7212d014e08e83448003054c0a68cb901de0564662815b19a2003c029820d0c7e04e4037807119861a8405c82690b4e33542338ca3019a000466092f3061601f43b385d105561344666800d2666428a03ec7532591014e106800f02a6056c0298cd103a2333a029c153007a003c350816102b6064c40281d11ac1012665c819319c900f601e800f029a056409c807d009233846a080ef1a8a1b8c1804049807a05646a0803d029a3384029807d007a003c07781390dc601246a4809f02361dac3e78520813f137426d8d4708c6353a03ec03d02b6352a01ec14d02b2054c0ad803d00fa027c007814d02b2054c0ad8139034607c412181950c7e089c2d38d5c832b054c0ac8cc5001e06540ac84dd09b635542318d5c848708341214301862217fa121c1f1007a003c0ac815302b618fc2d3822711d6323c4194227801e04e40ad815302b2053404f81a30d4218b4037800d07021bf4307931f061a117c233824d19f2397450f41f18272054c0ac814d007a32e46718cdd01da0bfc37184b11149027e04f800f03a1027e01e814d02b2054c0ad807d9ab233bc6688d3105fe323c6b6403d813e003c0a6815902b600f46ac8ce3009316f402488c0807b027c007814d02a6056c13481d119de334401e86dd044e090c2d58d8303e235b403e8cb28487000c2688194844f1a84121863e807b056c01e82270876090e00685ab1b05089e10686a0807b056c0a98cd101b205340ac813900e200f41f589391aea0ebc35980b6807b00b4677803d04d23ad4838830b204a0a6418741d18b7a18fc002823c813f003c0a6815902a6056c09c809f0347355c1348ccf19da35f43718d6b06224bc4210409f82c2003c04f820d0d4218fc0a6815902a6056c03781a3061a4b9c37e90c5037619b422f844b03a1068e31f81a30e121c6438d921f24f22a64225800d03a3074467785a719e507460e885a71ab232cc0008d3a83a3357469380011a7d06560028242813f0834007815302b6065404f82271afe003c2de863e813f003c0a6815b0c7e027c67785b319e1027e007815302b606540e88227013e13742318d78813f089c04f8cb501de003c08d87670ea64b240668d4c844f003c2d9863e83a3003c0b0815303a2238c35041d1801e054c0ad8195001e169c31f409f801e05340a9809f06021a8204fc00f02a6056c04f81959b0233440ca86a0813f056c233814d01ce003c0ad815302c2027c26d846108ce15540568a430a6a0f5c350409f88ce238c6c18cd5013e13742328d7a81731b8c662400f829a003c05681d50171003e0a681d1001e33cc0ec8ce6801f05640a681d119c632940ad8cef037205842338ced19ce0a1c2de83812296424c00741d182b2074c0e88d711aa607440ad8d6d03a2053405c81d1037205340b084671ad60a1c2de8226860333c40ca8cb885bf0ca40ef81e103b23662157c6db249a0cba129c1e103be36aa0ffc22f03fd03e66df81dd1d3503de81781dd1bf5) (ReplayFast.packedGroup 6 0x474160835507261e34487890701ce15a42ed91ea81e30474030800506aa0b04195811d00c2048c09e86ab000a0d5439881b90e0651743e387c50f2e208c3d3876d02b203c44df415980c200144ff413d80c206e408e872d05060b041aa8af317fe23d458c8c790cd608fc3628133062e0b343e3914504d61e5c411813d059e0a4c1a280cd04d9048e1aa871118fd01861aa871118fe048c44792e706aa047439881b728ba44c442d8159192e2c5c0308b9482b315a42b689d882471cb43888121024615b45014083873e0d3c1a892410c1e0e8c33b83f9010504ce1c982eb0e5a0a0c335860d23da20541fb823f112e04f41348345104e1edc39b874d059e033492a40f18f5e0ba43358283047e1b1418b82cd23d2225c1499145059e0c74134833b01e2033427083e90ec104b62b88410823b0474160817524221cb4094c00514050476908811d05821c440ba812102470e5c39682830e221c945868651111e2e6a08ec72d0ada065c9088a028237424c53b41158b965192087c66f0b46103c681410d84521ff43d383088203475436784cc81e713ac2cd40ef80322812076c563065901ce2c186c70e060d8c38980728147071c53840a183be379204cc4050107039402f407385d60e542498c590a82124c9c7406f813e113a021c3690085019608a8ecb1d9e135c764403983a6075c6d5403782ba1bcc7e34025869600148c6401f801e0e7a00cc0190072009486d801f0d6e1964a26921f26da50f411e89cd08a225fc1b9855b13da1a9c17482810816114c350806f006e1c1ca318064806f00dc2e5855880cb007c86d80250072006432c84510d6e487c4bf943d13da51341b9823d139a0ba4205828126da156c22986a100de43b4032812d18d61b6c2ca868080cb436c01c801900ca129c10f406f939a0ba4353823d13f2172401b8707001645346e94019803200e4012841f21b62dbc35b8005287a18fc2798659243e2c44a378a9f23ba0a341ba828128522f0a00cc06f003200340028039004a107c86d86b70bba487c1f08183248a4d2c49e406f804a0a9400c800d000a196401c90db289a0e3c2ee83e1030601cc76b893d014202643e1806f0ce2167c13b8083096e06d42d78cf51dca384c04b88fc8143361c7a140998d5e1f0c244805f0a56020e2d78ef480e7436c00280190bba060c01c83e1289a003432c801f073601cc87693c523a2444c0c183e10d1230140b486af0a120abc232824d01ae0b7c1e08f1680e7474488992fb0cea199460281690d5e19c424a81230c49016620b842c804b00e48668b930e22104c00c800d004a17745c64025a19a1c4420980051482082402c8163004a2e5432f90db003e14cc2bf81831df2003c0b486890ce9016601290db16e22d5c35a805921a22d9a02cd0db0a662734002818314761b0400c8b6f001a15842bf85771e89009686d8019004a00e45ab805916de2d9c4e685610d82001400685771476060c2bf8f4480b3436c00c8575001a2732012c02500730c0c00c8628804b43343888413000a290458182e906ee007c35b921f1516193c9f88374803f433400c801f0606280a00fc0190bba436c00c843b0d6e487c388801f001a001482b8183004a46fc0c482091df249146848097154d007e00c843b0d6e487c5c48b5315120a042b0816b0cfe00145d18a3f0f9215fc4038059219e2e6a005c00b0b620fba005d3510016001411e944d20b1002e2ca800526a20e6c1b98003041a007c384838f071a01cc32c86b7001624cc01c91ab094e087c04180990cee50c4494844b08ed026630080648107150c27b82210202111c1004039a6a208f40dc85090132129c9e2832b08ca00e2005c00300161a42039c0990e8d007e1cd80030182001411e935120b1002616b8083106d000e0f781e703da000c004801f025a04a40399351000a0b5c11e821f01420caca6085a10146231c85a88f281430c0c86d832a803f07b400482d70006079c0f7801f00e6001410f80a101de3694076861f07421a4c196839b139a0d5c0c340ef83de411a076d2591b4902866d88f05059636ca039c1ed00120b5c00181ef00e5007e0f6800905ae000c0f7801f00e7027c002821e803f083409980ff03ce07bc82b8072801307bc82b80a1003e07b4106820f00124a048ba80ed049a50e4308864c81db435c1c84009800a4a7c00480a1003e0e6c00181ed03ce07bc0dc87490656087c074838d0c3e53041a1855d04ce0962050c1ef041a06e48238099014103a607482c70de903a66f68d9705fe375a050c1970685020e2fd8c228067085c137841921da08d200fc01f06460e7a00fc1ef003e020c019801f0006079c0f7820f01420944138839e81431d243d494c1057e3af2019c01f03da07bc106820f010600cca0185f90bf611d2041d1a923a60e7a019c01f0e9207b41078033057e1ea4584839e8067007c00181ed03ce07bc106820f010600cc6ee40838e92515c0028009253e157410f82fb24360eac16382590f1a1ea43a1401f841a083c00f8ddd073d01ce92c855c803f0e7c0f68073003d000e0028002803f007c8c34033a3a64d24293849507a9007e358942d05aa4d22001c1ef20ae07bc0f6801f0066087c107820d03ce020c227839f014203a41a5801909aa04cc252800281d308f48d590588143007c019821f03da)) (q (ReplayFast.packedGroup 6 0xd3c0ae80370806002c088415d8d1200de33b827902ba1bcc33480368313039424f41878312046a03cd10f00f1001e00383a682db02f486b40f983ce03de31686a0818b34b48f281f8815b03dc76d40858b02203a039c677040a19d2030c0610e0d00e68e2803901f1018604282a7047a021407780ad03e20184073865d043e0afc3384061810a03bc0f886a100c227b403980c480c3021403080c5832e26fa030c70d03e21a841ca8117018a01841d240c58d8e07c4175830b010a03bc0568337063211443d6905f0f4a061c1828225037d0186350811703e20e54185808509a2490c030839b05263b42030c0c523a2444c38680ad00c2038431e85a905e2155c1488adf09fd0186268830b24861a8408b81f1072a08f404280ef015a0a647638ec31d2a339c030816d0e89031610186a103e20e54175823d010a05840f1877720be0a4c1ae40ad810a02b411e8197054902b604282a703e202144df82eb12fe0a0415080ef047a039c10c821f0d964b9c4fc86a900a602b460d40538486014a056c395049a03143504085a8021a840f88085242207dc1758395015a087c1419043041a08fc4238217047902b690881f70d421c2c2b99057144608042bd824d050202b40f281611eb608fa042c27d043e134411e90930e1607c4042857306fa11fa13ec23d00a207c210cc21904f90afe8a8848684fb424c0774219a12607c443b92e713f2192c354845105260864a11912312fe276412185db0e2d08660f8909325ce27e411e8051043e065c4df82eb0c02188430782190cba4b1c8b783f500ad0866149845112fe06548e58bba83e308f40f889c9212627320f8c72d03e1029e00282a5090e029a10bc7c90ef2201c3e28371190e32842da81e3822e16040f141c39e923adc0e18dd4842b0864573411593be18b45d64045808a2eb408a86f082530a3c3878456808b291c5ae8129175a1c2c21d804515220a1410a837b042e48445984217842e0dfc1ca840d09fe2e7a022cbad042e01145cf858d208e09f45984129948e2d745d6870b042e0dfc2bd904716622e44898885b087615b40948c97082e2e9c5288a9104fb2ff4117837a84f71b7c8038f8c846b04543934221a31a52048c54189812e06220f7c58124b5045682b858d0d92003413e811508fa0454364800d0419045615f86c9001a09f4161822104fa1b2400682bf058609ec368823503de1a9c1738115111e104a161c27b0d2a485436486bb0e5a157c33f82e70d5609141fd42bf8d92003413e86d506b21b54364800d03ed09f6364827c84f709ec364844120ad09f622090fc84f71b2487e800d04f61b4c39689de84f71b2436990fd001a1c120dfc65d050a4b1c24186ec830f087c07789cd0656485a08fcb57169e061c396909316a5012e0258ee109b23b8a025c04b2082138c81b404b89b240e2011c02300da054c0258530822704f40d8404b8096008c07281531d221122025c02301ca488a011c02302a6012c08992db04f9044e38581128097012c0df8e91023d06fe15f82a6823f008c0a98113873e10fc089404b80464b6c201805d073d008e5ed84ab037e054c011827d00064b6c201931f061a012c253402397b6000c255839b037e12ec0a9827d25b6100c98f83a9061a012c21585e9125250c4089811f004609ec27d82388583157c1b0427d808209f215fc0050cc909960ee82648557049494f920c82bb101c0ae805e80330064a5b40cb8032032a153c0190669011e00c8046854b006482c42a180323132054c01901510a7e00c88f28527006463f428d80321152090c019024109de00c88e084eb006488f427180321c92137c0190c3909b600c82c884d700645bb426780320c1a12cc01915e9094600c82dc8487006445a423f80324e2a11ac0191351089e00c8bd284430064500421780322eaa106c01913d5080600c897c83ef00644de41f18032272a0f7c01913f907b600c8bcc83cf006452e41d180322d2a0e3c01916d906de00c8bd8836b006457441b180322eba0d3c01917ad069600c8b9c83470064554419980322efa0cac0190721064e00c8af0831f006458f418980322caa0c3c01916a905d600c857882bf057ca6083492202106c20e82f5005105ae21a863e82cf09ac3034159944a0e0c5064145828a30c40cc8bea828b063c0d28be4804334bc010411b94e6006453c872d023629ea0a0c019179a16045d7413d8032297408b8b4a8267195423c41298b0215fc5cf4123828205147b7404f809e3722080c151020104760b3834481e316044f14071a98201c4880405181ce500409180f101ce047439681290ada0144516843702c6410c8dd8b3480a304a42b6812301e21cb463c87c72262208c42d8c9700a2295432b90ed0ce247d452c4051824604a42b68c790f921dcc17580e705060d54388820902c606c40d99043030652dc0284129824603c4073811d0e5a0d544dd80850d420bac87a904d13d1048e07880e7023a1cb41bf837d137611fc1c994230c02048c350842913f604a436893d313d104a603990cf0e0d048e39680f101ce0dfc1be847f2846180408e89bb06f206e409982a081e3424c073c0610e5a04a408e828305820d54398812301e2455430786cb221a43b4a11912307ca192409e81590726039c579415998362c341f1413d8e2210940d340e780c2) (ReplayFast.packedGroup 6 0x380407090570dc6002402083cc807337f47fb8fef205639e486a803b115609a4066802d013900c601a80f70072015c385870d0061015e01c80350236043407b84310116198c3174039807200d402b86370c8219d4242829e80af015c07b80dd0cca0434007811b0862022c331880501aa169c5c5405781ee03743328035021a003c08d8051061a1bf402b814d0316022e06e80f7032a19742b9808a81cb1a1c0f1403981ee00e406e821d0072037401a810d01ee199433192dd1636173411684310e56157447140398016047c01a810d01ee0144090929f17b600e40728251241e49ba090d11323a201442578c63180a051c16f88e2823f00d496e40f1821a003c8ae8022806b0434007839f023e03dc086800d23a2003c028819500160a6484980f10dfa065c32e93330c2e0f2c12b888f0f8608ec01a92c7098a08445ed85d30376118c9c292891f1204e46d48d9d197e2a6c28b83b902c60f9c796411f81ee0434006800f0022065407882850cba00d208dc10d1a46003c78440ed800e071a05ec431074d007e94f83328023007c0864007800e04343149093000f001c5da8b6f04b2043407b8b110e1a01444478b932966213c83f843706ea2b742b98a9e800f001c316810c800f001c57e810d04ea03dc028816516de15fc391888f023d001e08682750ace03dc0288007162215fc396816f0cfe0e540cb8af2800f043413a856701ee01440b286ab000e15fc8478ba3070e153a003c00701ee00440cb8422802303dc028810d04ea159c0b285330dca05bc898857b0aba216c58094b3192e4adc5c983c51785001e07b8051021a09d40b2800d02361cb40088ba5000e1b94898885b2966223c5c940078a66060c2b38051072e108c56e80bd02ea06340058006817b04ac36d913d224642d424280bd168a030c2d685f3224e03b208dc6ab05d214cc0c1856700a2059421d857f181e0b0462d8c3d1e8a0f345538b9b08b610e4963410d812a03e40868b750479043607780f9a19e018207bc00500c24d44153809580c21b3410c408383da2c4454f85971785014602880f7032e0482028c051010618a43504083a12601465188083012a014422c8a3a812b1a8407c8a0d0ca60564090863f144a0b9c3558883110e15b45e4885710aa1f843c7810d1482025c04a92e714ae1b9c645859705520eec1518339067618c418f8432821b03e43558497025a15c4359810d14ad025641592e714ad020e0418095071628ec028c63f01f20484028830d0cba287c33a92e708b606fc23085ea812b18fc07c8a4f0abe289451882e70d5628348f588570ef6181452481210d9a14a48b58a2514ae228c90c4083824218fc07c8a4f0abe221c5188a25041a28340ac91eb012a287c9738a570106176c51d40838b8e18e40418222812b03e431f855f23d6215c3c787e10ef6194c36e82e71106221c13f888f25ce290452b840b02664864154811b1916459c04a833b02cd08361068a3b03824d4a106c63f01f20144186865d143e19d4973944b08b6118486282d280b30a1496380592845081623b8d1908dd080619b83d883ff00a41e8834081672a6405941f38d4615aa08dc47b077610ba063c0c7023504de3338e98826b22943c0822a803b04d409b8069003905be0b781f283f34d9c0ff41e58e1e07920fbc1df04c907ce847835f0c5644ea069c0d313a104c630f813083e334bc27841e787fa03ba0c6c12b092a00840f3818c83d7157c2b3823c83cf1b6c85f831a83cb0e2c35241e38d1e1be2073c0fb02061a6403b86c30e9d02a614680e7015106c61358a9e82f30e7c00783a282e31b34294925682bb39947514083832e49d41cf80832181056e47892110269055e2a58175087a4f2a063c39914c5007600e80c6812307cc048413d844e068c114818e82331a341d283810232008a088c1b9150e45c4681410184e22c42078c68702323a22053d0cf046a0182048c0fb247d01ce2cc91eb044d00de25e81568017008c005815b0a5219a4108403187c230f2011c02300c23f0438780310d660404910815b042203748e88519006e125c03982f302b901ce0118061046a008c11e8fc100621a840ad821101ba018438786b3020248848e8824100e60b5c10f80e10122278c4df90ff13fd01ce16b821f20a603c4037403780c2233c4ad83cf24c2090416b81108063008c0308fc10006488401b888f00621bdc039810b04ce5004030810b000608f46d280a703d640bc8048ee3062226fa053c061041e029a085c17902bd01ce0308843003100c62d88fc0804700140ad8211004600dc0b8839e8047078c3eb88cf092e078c3eb8e8902b614640ae91130fae056c10880dd01c2078c3598e89020248840b680910a32105c23883df004e008c1d985470ae2156c82583c90b1a0c943e180730c921f5c0f1857b0bd2056c28c86770c02079417286b31d12040410880e101ba474401181e7027a00c45d28add178e2cf421a810a827b06c40da813d034e0b840e841e7955a2c645798b070732042e08b8504806300c412b8d9d006e144c101919910b21cd42e2836f0462367c08591d915360c7c23d8acc83cb03e45128a570bc62832048c6b30d960bdc1d890930b36105c21282f3012200a20f1c7d702b6084428c80dd187d05762158676822301bc10f403782b600dc072840300be))) (q (q (ReplayFast.packedGroup 6 0x1c3404682a680870a9c02989e3032e26fc030810b00a2045c02b8373008608f202bc0790149010e0308197137e278c38681b9022e125c2a9808b0d66177c81f8ed300861bac26f404383de00d41d2403989aa053c04a402d815e043c68180bd0159007e00f8056803b09a408e4019a20218ec1478548802f001c00b8051074e531c11a802d11e2005c01c8043253e10c48eb823d003201c400e9425245901c687092470a1e02a406f8f770b3900b6a638019005a015400b8039253e09cc03f8885108100b61d1801780724744889814d180a001c00b9105025e03f40d04017800e00e48e89113180a531c005839b005a005c34680ce802f02c488991d1180a4a7c00b84cb02ea113433a40438e1e001a01cc007019a014401c804301ba198c33284a102ee493c03840cd8162531c11a88f100a200e402180230cc6033488a911b098e0eb41df8266819b531c00c40c58af64cdc4788b63017f105c37e80e5266e06249998bdb0d66132c825800708de0814147842c807715eca1388f0805b0e940a6924320ee218c011830b01fe00ec05f8197005902fe1d2806f829a0b6201dcb6302b500b6431814d0296014405f806f018a050c01680d5007607547f7902b019a09a437190c70876145408a40d59c020a1c28c8dfe80df01bc4318f131e3609a40a58e270286370401d802d019a490c185814d00463d0c28c8f3f07e205a4863406fa4860c8c16b806f001e087a062ce791c4e07546cb40bf9bda3fdc0ea8f1a8113464407d8d19146a054491384f9211a0224035852921d211bc62586728153191406f846e803f007c05440bd8a26041c2ad80bd207e110205ec55b037202f42cd81070ab6144c08240bd820e2d6c22040af9b9a1242056cf9b1f8902a60fb8da303963a9a021c2df0085027602888f10b36015e02b920c812704fca4091c2811742a41ed407f846a0a9a02ccaf307322ab202bc95123f901561c5800680730ccc0fd805080270e2c1cf4011845e4772004c49d241e0ae42a8942b096a47e2003c01301ee444c00481830072002ca41810d001e4e248968571000e1bf415e83c726221752003c00901ee00440ca80071a5e15ca003c03901ee00240c180070026151c6398c62800f004c07b911323a200240c180390a8e00440ca9483021a003c6978051180a17dc82b84ff01160164a11817f055a4bf40738207079600fc0648007031e06d417f915717dd001e05480068073004c0058009290603dc0c180390219013e05682531c06076c7714039a22640fc00681f88023004400940358a8e40fc5ad8022806302bc0758ed503b637c2009c013074500be0e58d93033a32c2010ce051bc9004e0ca865d002603dc0049389225a060c697802101f60a2c15d83a5151a463494286db093a0c8435c84088043065432e801301ee00240c18d2f021a01441d290a90ae6006c05f8547035200840ce848f003e32da010c021003e47f2010c04f0249006e04381c8802703dc0048d2f08620a5c0fe8093021a01440098e3d022201ec00f8950802703dc0048d2f0862014414b8013032a0acc0fe8299021a00bc7e28031019a00847d1801b03863a9c131813b20e100860288021074900c602883a51b92008600f91fd22ea008406b834b00190086849800c803f07dc0e681e11b3500260048021003e03dc02880bd0012008407b8c4900a1008600f857b0062065415882b7021a0034010830d090500862bd8031258e065200fc021003e002407b83a700a1007e0868009006a20fc0ca801f0af6531c01c404d83da15fc0cc403990823e140ba40218af6008201ac0f700124a7c0288035003e15ec199403581ee002494f8a8700a10086004801f01ee0144543810d0012003401080f70d660c9c1d24021803e002408680f700a21a1c34786970e1a05141ff8021001a3a240ba852911ce143454a929f0bd9007e004810d01ee014401a801f23ad00d6018804d032900c6004811b021a03dc0288031006a3bb47b3816301da00e441f929f096e03142338f60807303dc028810d0012046c01a8f67001a311402a8057018900d6004811b021a03dc0288209006a20fc01c805502aa01fc0de800d1866015e1cf834b033e3daa02ac43125863254026c467258d00e6004811b021a03dc02880c5086203b40b18c32806b03dc028800902364a7c02640318012046c08680f700a206bc0d6819b253e10c40624009823600e4004810d001e03dc02880310076075c0ee8f151e163a4c13480cd253e053470d8519005a050c79185ab182e2fe479083f11e4a03c47bb4031823600e40048031006a03dc0288db703a636840a6851918c500e60048031006a043400780f700a2065400582df253e053428c803900ae027406a80551b6a07646f440d59bc607646d9409d9bf207646de40579b7607646fb405581ee014408685a500aa058c076405581b2052414c8db90dc645d412e82e2807300ec0eb81e11e2e3c3479884451c3a435413480cd029200b42744009806200d4086800f023603dc02880091e363ca46e0819500760a640058f351e263d0c0ed82c704d2033474e82db253e05343d18e270a3200b402a8f3e801300c401a810d023603dc02880091be2073c76a929f029a18d43174009806200d4086800f01ee01440ca829900160da494f814d0a3200e40ea8d271bda) (ReplayFast.packedGroup 6 0x1740118051006600e4006803d003e4abc8c88d1900da01ac034909d0042014400f834d111e05d415c804d00121b6442e403d804600e4006805d00a2000c0098001046a0e94191803d051a018c0e6809e807b000c0098033074a0d1c191805d151a00e400091911a3243dc03682b880730db4001403380ba008c001801700630db400640278a8e03ca001c2350002009c02e805100920154063865300b2008c0b5856d233221643b983730e1e00c40b08367209e115c0014025804a007a018c235000201740b580230026005c00683a500620bd4880863b0b7100c600b8051004646048c58a87255e119c8bf80b4804f004c1d14025a31a0e92009c013000208d402e8051004a0e7c02a800b004600341b686fd0c2e01640b58049018e18042b685e301720e6457040138026053402e81890421004e02e8001046a00c4009800b0046005c8e89113011631cc991803906da49dc03b82af11da0714146810100661a4c01380e907be00ec0ab847680730144005805902d60124063872d0d5615b410a8bc922be4ccc37e80c50c2e215c64886010ef6027ca56403180ba0144000823507361ac40e090eb220e31cc02c8049018e0e0c0184025801e008a001cacd07322cb2000c00121b2491c00190e324c2008c2eb9331046a1c3c01290d7032e22bc547809104920604081803911e200f4889800f00160ae41ef85c7111e19b41338175201a012c022403d8e1e4364000828f2662491c001802324c2009486b8091008608dc0ba403980461b6c12d84810a16003c25a8042804b436411a800d00e2166a001c0012652491c0bd817d21b20bbc1b980232662065c457800d049605b404580250d7a1984469800b00061b0c2654025891207fa000d0d9007a000433190d6800300e401e800b0046003c86c91d1051e01541b9800100060b442e3933304aa0422001c20321b2008c006801702c200940f983b7046a171c447865702121924688855b0e2e21643b981b30362020c04b881a800300e401e800b0046003c86c911323a20a3c001805500a208d4020800d21ae0374961821105a20d34447804d00fa11940d882770202015c08b806500020cf4130405784da2e92026c2b90cee17e42374041807a008c007800b057900f6011803d001a05b486b8467074a0d4402040438046014400f92c3008601340508f5c809b021c026404380a2007c04380230086013607a86150301010e7ae81cd03be381201ec03921b2005c1b2802300aa014414783a50116088400f92c3007a00860108f5c807b00e414783a5066e0154012870f0ab600f416882370b8e011c3658ae3066243040138108807b08d40d882770202171c32b82e719162f443968bc2804307340ef8020807305e40114025804a00e401e90d9046a0184021805f221e0272021c073046a00f486c8039004a01849a981a300be443c026802324c234ac021404d807a00e40128061010e01cc9a9823521b20134028818f221e166c0119261030203d41da8f5d02ea082c11c805680e700e401e802500c24d4c990828f01b60b5202fc02321b2079402f8039004a08d486c804d007a018403980791eba03d486b80c3030101e6094817480e7436401e802500c2498400680718d9a14a486b8a8f012211b415a4061a1b20a3c11a801729824404011800d0b361a3434a8529115e450c356404380a2044c0f6820902b9009611a90d900a2010c0db8039074a0d44012816d21ae119c0204025846a4364028803d0046079402181b70072005c1d28025069e05c40a092e70166044c09e8eba8073436401c8061046a00f40288043036e008c007800b051e000c06090d9017e005a030c23521b2014401c8023001e010c0db828f02324404a41803480bb0014011404d809a014201cc023001e4984147803d0006002c01c86fd05aa0b4412f9241190500e60059261051e00f400182350072017406590d70a1222bc03e930b0ced017611a803d036e008c007839f00160dcc0f28017201a520c99186010e8201740d1818f067a0b9c2e386571776089a02ec19311d604a40c340038006024a02bd0891e9500f601180570dba4cc4994800500a201741b982350362171c0cc81ed0cb600f40d2405fa586435a02ec023000a01440218057846a0db40db404983a20e640da40438dba123411a802300860a3c86b82d124f2003401181a308ba069404b81b90e1a10c40c7826f002e07b40b08209209e1dc43b7877b0f4e11a432b8227027a17c49f38d0d03a2069c037824e80871b742468235004606d401c826f031e08bc0dc801702f605840f681a304fe008c0d293710486025c82787710eea1e3c42d841720ba0aa403982250cae00540f88141053500e600680238046029c0774023804603e411a8023854e008c4f6809508a207ac02189ff0072180430b862313f2178c28e897e8087008c4f681eb032e26fc22882e7221a43b432e89f912fe08046454039a862008c4f681eb032e26fc22882e70d560c343628039043e116c0f3823d07de09144f14039a86219dc494830d09f6008c4f6897f03ce194c13f8857107a12144ec4023854e00e4153809508a2065c4df80430ab6278c01186010c1e185c4ff89f90bc625fc10d80550512079402880490bde087a011c67700ae1bf401183a480af122c244805c80a7122c02f40438086)) (q (ReplayFast.packedGroup 5 0x4c10980170bca0af200bd33711d20e0436e8027030a03147fb8e791ae23eb47f7829d0269004e011800f00161bf41cf80550e8205ec0be80292646022c000823522ba0af401a80c5075e004a00ac1b924c20024871800d0022008c0079113000604fc00082350e1e002c1cf808b0dfa0e0402a849b0e8213ac359861b119e02dc009cfef1dba3fdc73c902b1ae23eb481080d107ce026a008c023001a002400181b9000208d438783a5231a42a41d1935306ce0d94008834d002610c497382d109463e340238ae30d961ba419890c11efa19da009c023255e34647c6888f0cee1ba4023401186ca008c0dc870f003e009c13d917f0059003600883a300220e94011800d0372004c387843100120d9c008848d0006000411a918d215250bc03d8125232206c405185b701664622009c0110012000c0dc8023001a0092008c00b001212349918003027e06e4000823500220d9c1cd948300464744889800d002631cc1a682d10b8e0134336807d06b6045421d808504ed004e011800d037202ec01f80c904ee04040d5833d009e10ec222808504da05dc44d86ff08864a4400a8174802306e40b94009800606e400082350e1e008c00b802b001a0824004815f0b361b340088f710dbe4a7c01b8c5f026d004601181b9002e0034366853b16b5002601181b9002e003436e80010006530483982350e1e002400791d1222608cc00581190dfa4ccc8808019019e0264641828f073a301409c81532512191c6cf8ab71f1208c400e863305fe0644781400983720004001802b20e600241d281f511ad00260dc801700460e74485929f0155000e0dc8003002e00c40114003800648840b081b905da4cc400082350046003400482032646520c007832f00ee1a4c36d9279001606c460f810123fe00ec47881410b4e156c0088c8c80130e940dc870f00064884011800d003e10c4000807b266208d41a390a9024a20a405181b11bd602cc8ce86570035000e0dc836d0006008c0a6806f0a32003463140038372002493a80fb220e0a5401480012662000c87180e300464a7c40040098372000c1b693310002401c011929f1f1a002494f80012662401c0118f8d001a008494f81270db611ac0f484bf082a01d41238052801302040ba400386da03ec0dc8023001a000c0488181011e11ca001c36d0372008c006800300124644044806d00d601a4098922707ba0ae2004c36d0372008c0068009266200040098021951a0e92009d29f0046134423580670556385c0178d171c6a12fc25a8d6900b6048c0698f6e80134cc40008023253e019c7c6400386da22bc25683a48003000c17680130002) (ReplayFast.packedGroup 1 0x23000a001c02880030372000411a870f00120034008813f0046003c00a800b073e022c37e80552646))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29330 : (runProg 6 (evenMask 217) (s29330,get4 s29330 0) p29330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h63 h64 h78 h88 h90 h95 h96 h103 h106 h112 h120
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29330 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7718,(R u1 Z12 1)⟩,⟨(R Z757 u95 95),(R Z4901 u78 78),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u68 Z1860 68),(R Z6066 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,Z7028,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z4116,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),Z5113,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z6460 u88 88) u95 95),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z2928 57),Z7159,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4361,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R Z5360 u90 90),Z1305,Z1305⟩,⟨Z2233,Z6772,Z2233,Z2233⟩,⟨Z3105,Z7310,Z3105,Z3105⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4768 u78 78) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1517,Z5677,Z1517,Z1517⟩,⟨Z2408,Z6874,Z2408,Z2408⟩,⟨Z3493,Z7476,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R Z7779 u95 95),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4937 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1929,Z6189,Z1929,Z1929⟩,⟨(R u120 Z2709 120),Z7062,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z270,Z4160,Z270,Z270⟩,⟨Z1093,Z5180,Z1093,Z1093⟩,⟨(R u121 Z2125 121),Z6654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z7189,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z519,Z4404,Z519,Z519⟩,⟨Z1370,(R Z5424 u112 112),Z1370,Z1370⟩,⟨(R Z2266 u42 42),Z6789,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3207 u128 128),Z7355,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z665,(R (R Z4791 u78 78) u90 90),Z665,Z665⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5795 u63 63),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u64 Z2457 64),Z6907,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3548,(R Z7522 u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,Z7843,(R u4 (R u1 Z92 1) 4)⟩,⟨Z938,(R Z5001 u63 63),Z938,Z938⟩,⟨Z1959,Z6298,Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z7080,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u103 Z322 103),Z4236,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1129,Z5233,Z1129,Z1129⟩,⟨(R u106 Z2180 106),Z6735,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3003 57),Z7225,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4648 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),Z5497,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2321,(R Z6818 u88 88),Z2321,Z2321⟩,⟨Z3357,Z7388,Z3357,Z3357⟩⟩,⟨⟨Z709,(R Z4814 u78 78),Z709,Z709⟩,⟨(R u106 Z1746 106),(R Z5840 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u64 Z2473 64),Z6929,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3589,(R Z7579 u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3986 u78 78) u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),Z5070,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2007 103),Z6382,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2785 117),Z7118,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4288 u90 90) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5302 u63 63),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2204,(R Z6752 u88 88),Z2204,Z2204⟩,⟨(R u64 Z3070 64),Z7283,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z599,(R Z4732 u63 63),Z599,Z599⟩,⟨Z1472,(R Z5559 u112 112),Z1472,Z1472⟩,⟨Z2352,Z6842,Z2352,Z2352⟩,⟨Z3422,Z7447,Z3422,Z3422⟩⟩,⟨⟨Z725,(R Z4874 u78 78),Z725,Z725⟩,⟨Z1818,Z5964,Z1818,Z1818⟩,⟨Z2599,(R Z6972 u88 88),Z2599,Z2599⟩,⟨Z3675,(R (R Z7643 u88 88) u95 95),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7727,(R u1 Z16 1)⟩,⟨Z762,Z4915,Z762,Z762⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R u120 Z2693 120),Z7042,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4120 u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),Z5135,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6520,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u121 Z2932 121),Z7167,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z446,(R Z4368 u63 63),Z446,Z446⟩,⟨Z1313,(R Z5394 u90 90),Z1313,Z1313⟩,⟨Z2237,Z6776,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7332 u88 88),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z653,(R Z4775 u78 78),Z653,Z653⟩,⟨(R Z1521 u32 32),Z5684,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2439,Z6884,Z2439,Z2439⟩,⟨Z3503,Z7483,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7787 u95 95),(R u65 Z34 65)⟩,⟨Z882,Z4954,Z882,Z882⟩,⟨Z1937,(R Z6200 u95 95),Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z7066,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4180,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1101,(R Z5192 u63 63),Z1101,Z1101⟩,⟨(R u106 Z2164 106),Z6717,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2951 57),Z7195,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z532,(R Z4420 u63 63),Z532,Z532⟩,⟨Z1381,Z5445,Z1381,Z1381⟩,⟨(R u106 Z2271 106),Z6795,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R (R Z3261 u95 95) u119 119) u128 128),Z7359,(R (R (R Z3261 u95 95) u119 119) u128 128),(R (R (R Z3261 u95 95) u119 119) u128 128)⟩⟩,⟨⟨Z669,(R (R Z4797 u78 78) u90 90),Z669,Z669⟩,⟨Z1659,(R Z5806 u63 63),Z1659,Z1659⟩,⟨Z2461,Z6912,Z2461,Z2461⟩,⟨Z3568,(R Z7534 u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z948,(R Z5028 u63 63),Z948,Z948⟩,⟨Z1965,(R Z6316 u95 95),Z1965,Z1965⟩,⟨Z2753,Z7087,Z2753,Z2753⟩⟩,⟨⟨Z334,(R Z4251 u63 63),Z334,Z334⟩,⟨Z1138,(R Z5251 u112 112),Z1138,Z1138⟩,⟨(R u106 Z2185 106),(R Z6739 u95 95),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3026 121),Z7241,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4676,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1426 96),(R Z5507 u63 63),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2328,(R Z6823 u88 88),Z2328,Z2328⟩,⟨Z3376,(R Z7402 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z713,(R Z4823 u78 78),Z713,Z713⟩,⟨Z1765,(R Z5850 u112 112),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6937 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3595,(R Z7597 u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4001 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R (R Z5081 u90 90) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2016 103),(R Z6404 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2789 117),Z7131,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,(R Z4294 u90 90),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5312 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,Z6756,Z2214,Z2214⟩,⟨Z3087,(R Z7295 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z607,(R Z4746 u78 78),Z607,Z607⟩,⟨(R Z1495 u95 95),(R Z5567 u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2362,(R Z6848 u95 95),Z2362,Z2362⟩,⟨Z3428,(R Z7453 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z733,(R Z4880 u78 78),Z733,Z733⟩,⟨(R u4 Z1828 4),Z5970,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2607,(R Z6983 u95 95),Z2607,Z2607⟩,⟨Z3690,(R (R Z7654 u88 88) u95 95),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7737 u95 95),(R u65 Z22 65)⟩,⟨(R (R Z806 u78 78) u112 112),Z4922,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u117 Z1905 117),Z6154,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2698 120),Z7050,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z225,(R Z4128 u90 90),Z225,Z225⟩,⟨(R u117 Z1065 117),Z5162,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2083,Z6550,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7177,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4388,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1347,(R (R (R Z5402 u63 63) u90 90) u112 112),Z1347,Z1347⟩,⟨Z2241,(R Z6781 u88 88),Z2241,Z2241⟩,⟨Z3158,(R Z7339 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z657,(R Z4779 u78 78),Z657,Z657⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5691 u112 112),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2443,Z6891,Z2443,Z2443⟩,⟨Z3533,Z7499,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R Z7792 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z903,(R Z4965 u63 63),Z903,Z903⟩,⟨Z1946,Z6236,Z1946,Z1946⟩,⟨(R u53 Z2735 53),Z7071,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z303 u39 39),(R Z4188 u63 63),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1110,Z5213,Z1110,Z1110⟩,⟨(R u106 Z2171 106),(R Z6722 u95 95),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2974 121),Z7199,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z541,Z4508,Z541,Z541⟩,⟨Z1391,Z5478,Z1391,Z1391⟩,⟨(R Z2293 u112 112),Z6801,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3321,(R Z7365 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z675,(R Z4804 u78 78),Z675,Z675⟩,⟨(R u65 Z1692 65),(R Z5820 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,Z6919,Z2465,Z2465⟩,⟨Z3577,Z7553,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z964,(R Z5039 u112 112),Z964,Z964⟩,⟨Z1969,Z6336,Z1969,Z1969⟩,⟨(R u53 Z2761 53),Z7103,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4257 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z5284 u63 63),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2189,Z6743,Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R Z7248 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4690 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1439 96),Z5527,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2342,Z6829,Z2342,Z2342⟩,⟨Z3385,Z7419,Z3385,Z3385⟩⟩,⟨⟨Z717,(R Z4841 u78 78),Z717,Z717⟩,⟨(R u103 Z1792 103),(R Z5861 u63 63),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6943,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R Z7602 u95 95),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4040 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),Z5088,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u103 Z2026 103) u119 119),Z6412,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R Z7137 u95 95),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4305 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5325 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,Z6760,Z2220,Z2220⟩,⟨Z3094,Z7300,Z3094,Z3094⟩⟩,⟨⟨Z637,(R Z4751 u78 78),Z637,Z637⟩,⟨(R Z1499 u95 95),(R Z5576 u63 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2379 106),(R Z6853 u95 95),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3455,(R Z7457 u95 95),Z3455,Z3455⟩⟩,⟨⟨Z740,(R (R Z4884 u78 78) u112 112),Z740,Z740⟩,⟨(R u4 Z1836 4),Z6014,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z6998,Z2623,Z2623⟩,⟨Z3719,(R (R Z7658 u88 88) u95 95),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,Z7760,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6176,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u120 Z2704 120),Z7057,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z249,Z4136,Z249,Z249⟩,⟨Z1076,(R Z5172 u112 112),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6584 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),Z7183,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z514,(R Z4396 u112 112),Z514,Z514⟩,⟨Z1364,(R (R Z5411 u63 63) u90 90),Z1364,Z1364⟩,⟨Z2250,Z6785,Z2250,Z2250⟩,⟨Z3203,Z7349,Z3203,Z3203⟩⟩,⟨⟨Z661,(R (R Z4784 u78 78) u90 90),Z661,Z661⟩,⟨Z1570,Z5705,Z1570,Z1570⟩,⟨(R u103 Z2447 103),Z6901,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3543,(R Z7506 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,Z7827,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z915 u90 90),Z4977,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1952,Z6278,Z1952,Z1952⟩,⟨(R u117 Z2740 117),Z7076,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z315,Z4200,Z315,Z315⟩,⟨(R Z1124 u88 88),Z5226,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u106 Z2176 106),Z6731,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7211,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z546,(R Z4618 u63 63),Z546,Z546⟩,⟨Z1396,(R Z5488 u112 112),Z1396,Z1396⟩,⟨Z2316,(R Z6809 u95 95),Z2316,Z2316⟩,⟨Z3341,Z7373,Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z4808 u78 78),Z705,Z705⟩,⟨Z1715,(R Z5831 u63 63),Z1715,Z1715⟩,⟨Z2469,(R Z6923 u95 95),Z2469,Z2469⟩,⟨Z3582,(R Z7573 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z969,Z5048,Z969,Z969⟩,⟨Z1974,Z6362,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7112 u88 88),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4268 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z5295 u112 112),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2195,Z6748,Z2195,Z2195⟩,⟨(R u121 Z3040 121),(R Z7260 u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4708 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1459,(R Z5552 u112 112),Z1459,Z1459⟩,⟨Z2347,Z6834,Z2347,Z2347⟩,⟨Z3413,(R Z7435 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z721,(R (R Z4848 u63 63) u78 78),Z721,Z721⟩,⟨(R u103 Z1803 103),(R Z5872 u63 63),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2581,Z6961,Z2581,Z2581⟩,⟨Z3647,(R Z7637 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4048 u63 63) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1016 68),Z5100,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z7142 u95 95),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4312 u63 63) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1291,(R Z5337 u90 90),Z1291,Z1291⟩,⟨Z2224,(R Z6767 u88 88),Z2224,Z2224⟩,⟨(R Z3101 u128 128),Z7304,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z641,(R (R Z4761 u78 78) u112 112),Z641,Z641⟩,⟨Z1507,(R Z5585 u63 63),Z1507,Z1507⟩,⟨(R (R Z2398 u78 78) u112 112),Z6865,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3465,Z7464,Z3465,Z3465⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4893 u63 63) u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u68 Z1851 68),Z6044,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,(R Z7004 u95 95),Z2649,Z2649⟩,⟨Z3727,(R Z7703 u95 95),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7719,(R u1 Z13 1)⟩,⟨Z758,(R (R Z4902 u63 63) u78 78),Z758,Z758⟩,⟨(R u68 Z1862 68),(R Z6068 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,Z7031,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),(R Z4117 u63 63),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R Z5114 u63 63),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2056 u56 56),(R Z6474 u88 88),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2929 57),Z7163,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1309,(R (R Z5362 u63 63) u90 90),Z1309,Z1309⟩,⟨Z2234,Z6773,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7311 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4769 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1518,Z5678,Z1518,Z1518⟩,⟨Z2414,Z6875,Z2414,Z2414⟩,⟨Z3495,Z7479,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7782 u95 95),(R u65 Z31 65)⟩,⟨Z859,(R Z4949 u90 90),Z859,Z859⟩,⟨Z1931,Z6190,Z1931,Z1931⟩,⟨(R u120 Z2710 120),Z7063,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4164 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1097,(R Z5182 u63 63),Z1097,Z1097⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7190 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z525,Z4412,Z525,Z525⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨Z2267,Z6790,Z2267,Z2267⟩,⟨(R Z3208 u128 128),Z7356,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z666,(R (R (R Z4792 u78 78) u90 90) u112 112),Z666,Z666⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5799 u112 112),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2458,(R Z6908 u95 95),Z2458,Z2458⟩,⟨Z3550,Z7525,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,Z7846,(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,Z5021,Z940,Z940⟩,⟨Z1961,(R Z6302 u88 88),Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z7082,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4248,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1134,(R Z5234 u63 63),Z1134,Z1134⟩,⟨(R u106 Z2181 106),(R Z6736 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3013 57),(R (R Z7229 u88 88) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4670 u63 63) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R Z5498 u63 63),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2322,(R Z6819 u88 88),Z2322,Z2322⟩,⟨Z3372,Z7389,Z3372,Z3372⟩⟩,⟨⟨Z710,(R Z4817 u78 78),Z710,Z710⟩,⟨Z1750,(R (R Z5842 u63 63) u112 112),Z1750,Z1750⟩,⟨(R u64 Z2474 64),Z6933,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3591,Z7580,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3988 u78 78) u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R Z5072 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2008 103),Z6388,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2786 117),(R Z7119 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4289 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5306 u63 63),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2207,Z6753,Z2207,Z2207⟩,⟨(R u64 Z3071 64),Z7287,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z602,(R Z4734 u78 78),Z602,Z602⟩,⟨Z1473,Z5561,Z1473,Z1473⟩,⟨Z2356,Z6843,Z2356,Z2356⟩,⟨Z3424,Z7448,Z3424,Z3424⟩⟩,⟨⟨Z728,(R (R Z4875 u63 63) u78 78),Z728,Z728⟩,⟨(R u4 Z1822 4),Z5966,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,(R (R Z6973 u88 88) u95 95),Z2601,Z2601⟩,⟨Z3677,(R Z7646 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7728,(R u1 Z18 1)⟩,⟨(R Z783 u32 32),Z4918,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u53 Z1879 53),Z6110,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2694,Z7043,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z4124,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),(R Z5137 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6526,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z2933 121),Z7173,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z452,Z4373,Z452,Z452⟩,⟨Z1341,(R (R Z5396 u63 63) u90 90),Z1341,Z1341⟩,⟨Z2238,Z6777,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7333 u88 88),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z654,(R Z4776 u78 78),Z654,Z654⟩,⟨(R u96 Z1528 96),Z5685,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2440,Z6885,Z2440,Z2440⟩,⟨Z3527,Z7490,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R Z7788 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,Z4958,Z885,Z885⟩,⟨Z1939,Z6220,Z1939,Z1939⟩,⟨(R u53 Z2725 53),Z7068,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4181,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1102,(R (R Z5201 u90 90) u112 112),Z1102,Z1102⟩,⟨(R u106 Z2166 106),Z6718,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2953 57),Z7196,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z535,Z4481,Z535,Z535⟩,⟨(R Z1388 u95 95),Z5452,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2272 106),Z6796,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3263 u95 95) u119 119),(R Z7362 u95 95),(R (R Z3263 u95 95) u119 119),(R (R Z3263 u95 95) u119 119)⟩⟩,⟨⟨Z670,(R (R (R Z4798 u63 63) u78 78) u90 90),Z670,Z670⟩,⟨(R u1 Z1663 1),Z5814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2462 64),Z6913,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3570,(R Z7535 u95 95),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z954,(R Z5029 u112 112),Z954,Z954⟩,⟨Z1966,Z6326,Z1966,Z1966⟩,⟨(R u53 Z2758 53),Z7091,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4252 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1146,Z5255,Z1146,Z1146⟩,⟨(R u106 Z2186 106),Z6740,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3027 121),Z7243,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4685,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1427 96),(R Z5508 u63 63),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2330,(R Z6824 u88 88),Z2330,Z2330⟩,⟨Z3378,Z7408,Z3378,Z3378⟩⟩,⟨⟨Z714,(R Z4824 u78 78),Z714,Z714⟩,⟨(R Z1787 u39 39),(R (R Z5851 u63 63) u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6940,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3596,(R Z7598 u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4017 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z5085 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2018 103),Z6406,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2819 53),Z7132,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4296 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5320 u90 90) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z6757,Z2215,Z2215⟩,⟨Z3088,Z7296,Z3088,Z3088⟩⟩,⟨⟨Z609,(R Z4748 u78 78),Z609,Z609⟩,⟨(R Z1496 u95 95),(R Z5569 u112 112),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2363,(R Z6850 u95 95),Z2363,Z2363⟩,⟨Z3430,(R Z7454 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z735,(R Z4881 u78 78),Z735,Z735⟩,⟨(R u4 Z1831 4),Z5972,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2608,Z6988,Z2608,Z2608⟩,⟨Z3691,(R (R Z7655 u88 88) u95 95),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R Z7738 u95 95),(R u65 Z23 65)⟩,⟨Z811,Z4923,Z811,Z811⟩,⟨(R u117 Z1907 117),Z6156,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2699 120),Z7053,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z228,Z4132,Z228,Z228⟩,⟨(R u117 Z1067 117),(R Z5164 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),Z6556,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),Z7178,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4389,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1349,(R Z5405 u90 90),Z1349,Z1349⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,⟨(R u64 Z3170 64),(R Z7340 u88 88),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z658,(R Z4781 u78 78),Z658,Z658⟩,⟨Z1564,(R (R Z5692 u63 63) u112 112),Z1564,Z1564⟩,⟨(R u103 Z2444 103),(R Z6892 u95 95),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3534,(R Z7501 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R Z7794 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z911 u90 90),(R Z4972 u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1948,Z6256,Z1948,Z1948⟩,⟨(R u53 Z2736 53),Z7072,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4190 u90 90),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1119,(R Z5215 u112 112),Z1119,Z1119⟩,⟨(R u106 Z2173 106),Z6726,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7200,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z543,(R Z4510 u63 63),Z543,Z543⟩,⟨(R Z1392 u95 95),Z5482,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2295,Z6803,Z2295,Z2295⟩,⟨Z3331,(R Z7366 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z676,(R Z4805 u78 78),Z676,Z676⟩,⟨(R u65 Z1700 65),(R Z5821 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2466 64),(R Z6920 u88 88),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3578,Z7557,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z966,(R (R Z5041 u63 63) u112 112),Z966,Z966⟩,⟨Z1970,Z6340,Z1970,Z1970⟩,⟨(R u53 Z2762 53),(R Z7107 u88 88),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4258 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1178 u88 88) u119 119),(R Z5285 u112 112),(R (R Z1178 u88 88) u119 119),(R (R Z1178 u88 88) u119 119)⟩,⟨Z2190,Z6744,Z2190,Z2190⟩,⟨(R u121 Z3037 121),Z7253,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4692 u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1444 u90 90),Z5529,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2344,(R Z6830 u95 95),Z2344,Z2344⟩,⟨Z3386,(R (R Z7425 u88 88) u95 95),Z3386,Z3386⟩⟩,⟨⟨Z718,(R (R Z4842 u78 78) u112 112),Z718,Z718⟩,⟨(R u103 Z1797 103),(R Z5862 u63 63),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6949,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R Z7603 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4044 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R Z5095 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z6414 u95 95),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u120 (R (R Z2908 u88 88) u119 119) 120),(R Z7139 u95 95),(R u120 (R (R Z2908 u88 88) u119 119) 120),(R u120 (R (R Z2908 u88 88) u119 119) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4308 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5326 u63 63) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,Z6761,Z2221,Z2221⟩,⟨Z3098,Z7301,Z3098,Z3098⟩⟩,⟨⟨Z638,(R (R Z4752 u78 78) u90 90),Z638,Z638⟩,⟨Z1500,Z5578,Z1500,Z1500⟩,⟨(R u106 Z2380 106),(R Z6854 u95 95),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3456,(R Z7458 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z742,(R (R Z4886 u78 78) u112 112),Z742,Z742⟩,⟨(R u4 Z1837 4),Z6016,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,(R Z7001 u95 95),Z2635,Z2635⟩,⟨Z3722,(R Z7700 u95 95),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,Z7763,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4930 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z6178,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2705 120),Z7058,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z250,Z4144,Z250,Z250⟩,⟨Z1087,(R Z5175 u112 112),Z1087,Z1087⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6588 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2942 121),Z7184,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z515,Z4397,Z515,Z515⟩,⟨Z1365,(R Z5415 u90 90),Z1365,Z1365⟩,⟨(R Z2263 u42 42),Z6786,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3204,Z7350,Z3204,Z3204⟩⟩,⟨⟨Z662,(R (R Z4785 u78 78) u90 90),Z662,Z662⟩,⟨(R u96 Z1644 96),(R Z5706 u63 63),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2450 u112 112),Z6902,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3545,(R Z7508 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,Z7833,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z916 u90 90),(R Z4978 u63 63),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1954,Z6280,Z1954,Z1954⟩,⟨(R u117 Z2741 117),Z7077,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4228 u112 112),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R Z1125 u88 88),Z5227,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2177 106),Z6732,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2999,Z7212,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),(R Z4620 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1397,(R Z5491 u112 112),Z1397,Z1397⟩,⟨Z2318,Z6813,Z2318,Z2318⟩,⟨Z3351,Z7379,Z3351,Z3351⟩⟩,⟨⟨Z706,(R Z4810 u78 78),Z706,Z706⟩,⟨Z1724,Z5835,Z1724,Z1724⟩,⟨(R u64 Z2470 64),Z6926,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3583,(R Z7574 u88 88),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z970,(R Z5055 u63 63),Z970,Z970⟩,⟨Z1975,(R Z6366 u95 95),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7113 u88 88),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4280 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z5296 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2196,Z6749,Z2196,Z2196⟩,⟨(R u121 Z3041 121),(R Z7261 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4726 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,Z5554,Z1469,Z1469⟩,⟨Z2348,Z6835,Z2348,Z2348⟩,⟨Z3415,Z7440,Z3415,Z3415⟩⟩,⟨⟨Z722,(R (R Z4869 u78 78) u112 112),Z722,Z722⟩,⟨Z1805,Z5899,Z1805,Z1805⟩,⟨Z2582,Z6964,Z2582,Z2582⟩,⟨Z3651,(R Z7639 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4064,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1018 u88 88),(R Z5101 u63 63),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2041,Z6442,Z2041,Z2041⟩,⟨(R u57 Z2917 57),(R Z7143 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4316,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R Z5338 u90 90),Z1299,Z1299⟩,⟨Z2225,Z6768,Z2225,Z2225⟩,⟨Z3102,Z7305,Z3102,Z3102⟩⟩,⟨⟨Z644,(R Z4765 u78 78),Z644,Z644⟩,⟨Z1508,(R Z5586 u63 63),Z1508,Z1508⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,⟨Z3472,Z7470,Z3472,Z3472⟩⟩,⟨⟨(R Z754 u95 95),(R Z4895 u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u68 Z1853 68),Z6050,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2660 u119 119),(R Z7005 u95 95),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3729,Z7713,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7723,(R u1 Z14 1)⟩,⟨Z759,(R (R Z4903 u63 63) u78 78),Z759,Z759⟩,⟨(R u68 Z1863 68),Z6084,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,Z7038,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z208 65),(R Z4118 u63 63),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),Z5129,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6494,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u121 Z2930 121),Z7164,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z436,(R Z4366 u63 63),Z436,Z436⟩,⟨Z1310,(R Z5387 u90 90),Z1310,Z1310⟩,⟨Z2235,Z6774,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7320 u88 88),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4770 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1519,(R Z5679 u63 63),Z1519,Z1519⟩,⟨(R Z2423 u39 39),Z6876,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3500,Z7480,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R Z7783 u95 95),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4951 u63 63) u90 90),Z864,Z864⟩,⟨Z1933,Z6194,Z1933,Z1933⟩,⟨Z2716,Z7064,Z2716,Z2716⟩⟩,⟨⟨(R Z276 u78 78),Z4165,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1098,(R Z5186 u63 63),Z1098,Z1098⟩,⟨(R u121 Z2128 121),Z6714,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z7192,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z526,Z4416,Z526,Z526⟩,⟨Z1376,Z5426,Z1376,Z1376⟩,⟨(R Z2268 u42 42),Z6791,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3258 u119 119) u128 128),Z7357,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z667,(R (R Z4793 u78 78) u90 90),Z667,Z667⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z5801 u63 63) u112 112),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2459,Z6910,Z2459,Z2459⟩,⟨Z3564,Z7527,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z941,(R Z5022 u112 112),Z941,Z941⟩,⟨Z1963,Z6312,Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R Z7083 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u103 Z327 103),(R Z4249 u63 63),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1135,Z5249,Z1135,Z1135⟩,⟨(R u106 Z2183 106),Z6737,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3014 57),(R Z7234 u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4671 u63 63) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),Z5501,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2323,(R (R Z6820 u88 88) u95 95),Z2323,Z2323⟩,⟨Z3373,Z7392,Z3373,Z3373⟩⟩,⟨⟨Z711,(R Z4818 u78 78),Z711,Z711⟩,⟨(R u106 Z1755 106),(R Z5844 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2476,(R Z6934 u88 88),Z2476,Z2476⟩,⟨Z3593,Z7584,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3993 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z5074 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2010 103),Z6394,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2787 117),Z7124,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4290 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,Z5310,Z1235,Z1235⟩,⟨Z2210,Z6754,Z2210,Z2210⟩,⟨Z3076,Z7293,Z3076,Z3076⟩⟩,⟨⟨Z603,(R Z4736 u78 78),Z603,Z603⟩,⟨Z1479,Z5563,Z1479,Z1479⟩,⟨Z2357,Z6844,Z2357,Z2357⟩,⟨Z3425,Z7449,Z3425,Z3425⟩⟩,⟨⟨Z731,(R (R Z4876 u78 78) u112 112),Z731,Z731⟩,⟨(R u4 Z1825 4),Z5968,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,(R Z6978 u88 88),Z2602,Z2602⟩,⟨Z3679,(R Z7648 u88 88),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7730,(R u65 Z20 65)⟩,⟨(R u96 Z790 96),(R Z4920 u63 63),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6118,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2696,(R Z7044 u95 95),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z218 65),(R Z4125 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R Z5158 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u120 Z2068 120),(R Z6534 u95 95),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2934 121),Z7175,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4376,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1344,(R (R Z5400 u90 90) u112 112),Z1344,Z1344⟩,⟨Z2239,Z6779,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7334 u88 88) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z655,(R (R Z4777 u78 78) u112 112),Z655,Z655⟩,⟨(R u96 Z1530 96),(R Z5686 u63 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u103 Z2441 103),Z6886,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3530,Z7491,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R Z7789 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,Z4963,Z887,Z887⟩,⟨Z1942,Z6226,Z1942,Z1942⟩,⟨(R u53 Z2731 53),Z7069,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z4184,Z281,Z281⟩,⟨Z1107,(R (R Z5207 u63 63) u90 90),Z1107,Z1107⟩,⟨(R u106 Z2167 106),Z6720,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2955 57),Z7197,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z538,Z4489,Z538,Z538⟩,⟨(R Z1389 u95 95),(R Z5453 u63 63),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2282 106),(R Z6797 u95 95),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3276 64),(R Z7363 u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z671,(R Z4799 u78 78),Z671,Z671⟩,⟨(R u1 Z1668 1),(R Z5815 u63 63),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,Z6914,Z2463,Z2463⟩,⟨Z3574,(R Z7536 u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z958,Z5033,Z958,Z958⟩,⟨Z1967,Z6330,Z1967,Z1967⟩,⟨(R u53 Z2759 53),Z7096,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4254 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1151,(R Z5257 u63 63),Z1151,Z1151⟩,⟨(R u106 Z2187 106),Z6741,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3028 121),Z7244,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4686,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1429,Z5523,Z1429,Z1429⟩,⟨Z2334,(R Z6825 u88 88),Z2334,Z2334⟩,⟨Z3382,(R Z7411 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z715,(R (R Z4825 u63 63) u78 78),Z715,Z715⟩,⟨(R Z1788 u39 39),(R (R Z5852 u63 63) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6941,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3603,(R Z7600 u95 95),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4024 u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),(R Z5086 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2021 103),Z6408,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2897 120),Z7133,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4302 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5321 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z6758,Z2217,Z2217⟩,⟨Z3092,Z7297,Z3092,Z3092⟩⟩,⟨⟨Z613,(R Z4749 u78 78),Z613,Z613⟩,⟨(R Z1497 u95 95),(R Z5570 u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2364,(R Z6851 u95 95),Z2364,Z2364⟩,⟨Z3451,(R Z7455 u95 95),Z3451,Z3451⟩⟩,⟨⟨Z736,(R (R Z4882 u63 63) u78 78),Z736,Z736⟩,⟨(R u4 Z1833 4),Z6009,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z6989,Z2611,Z2611⟩,⟨Z3692,(R (R Z7656 u88 88) u95 95),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R Z7739 u95 95),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4925,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6162,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2701,Z7055,Z2701,Z2701⟩⟩,⟨⟨Z244,Z4133,Z244,Z244⟩,⟨(R u117 Z1069 117),Z5166,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6560,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),(R Z7179 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4392,Z493,Z493⟩,⟨Z1358,(R Z5406 u90 90),Z1358,Z1358⟩,⟨Z2247,Z6783,Z2247,Z2247⟩,⟨(R u64 Z3171 64),Z7343,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z659,(R Z4782 u78 78),Z659,Z659⟩,⟨Z1565,(R Z5697 u63 63),Z1565,Z1565⟩,⟨(R u103 Z2445 103),Z6897,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3539,(R Z7502 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,Z7799,(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,Z4974,Z913,Z913⟩,⟨Z1949,(R Z6260 u95 95),Z1949,Z1949⟩,⟨(R u117 Z2738 117),(R Z7073 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z306 u39 39),Z4194,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1120,Z5219,Z1120,Z1120⟩,⟨(R u106 Z2174 106),Z6727,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2977 121),Z7202,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z544,(R Z4512 u63 63),Z544,Z544⟩,⟨(R Z1393 u95 95),Z5485,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2299,Z6807,Z2299,Z2299⟩,⟨Z3337,(R Z7367 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z677,(R (R Z4806 u78 78) u112 112),Z677,Z677⟩,⟨Z1706,(R (R Z5822 u63 63) u112 112),Z1706,Z1706⟩,⟨Z2467,Z6921,Z2467,Z2467⟩,⟨Z3579,(R Z7567 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z967,Z5044,Z967,Z967⟩,⟨Z1971,Z6350,Z1971,Z1971⟩,⟨(R u53 Z2763 53),(R Z7108 u88 88),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4260 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z5291 u63 63),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2193,Z6745,Z2193,Z2193⟩,⟨(R u121 Z3038 121),Z7254,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4704,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨Z2345,Z6832,Z2345,Z2345⟩,⟨Z3388,(R Z7428 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z719,(R Z4846 u78 78),Z719,Z719⟩,⟨Z1799,(R Z5867 u63 63),Z1799,Z1799⟩,⟨Z2560,(R Z6950 u95 95),Z2560,Z2560⟩,⟨Z3642,(R Z7633 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4046 u63 63) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),Z5096,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z6416 u95 95),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R Z7140 u95 95),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4309 u63 63) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5333 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z6764,Z2222,Z2222⟩,⟨(R Z3099 u128 128),Z7302,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z639,(R Z4753 u78 78),Z639,Z639⟩,⟨Z1505,Z5579,Z1505,Z1505⟩,⟨Z2382,Z6858,Z2382,Z2382⟩,⟨Z3458,(R Z7459 u95 95),Z3458,Z3458⟩⟩,⟨⟨Z744,(R (R Z4887 u78 78) u112 112),Z744,Z744⟩,⟨(R u4 Z1838 4),Z6036,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,(R Z7002 u95 95),Z2639,Z2639⟩,⟨Z3724,(R Z7701 u95 95),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3783,(R Z7772 u95 95),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4934,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1917 117),Z6182,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,(R Z7059 u95 95),Z2706,Z2706⟩⟩,⟨⟨Z251,Z4156,Z251,Z251⟩,⟨Z1088,(R Z5176 u112 112),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z6592 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z7185,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,Z4398,Z517,Z517⟩,⟨Z1367,(R (R Z5416 u63 63) u90 90),Z1367,Z1367⟩,⟨(R Z2264 u42 42),Z6787,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3205 u128 128),(R Z7353 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z663,(R (R Z4787 u78 78) u90 90),Z663,Z663⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5707 u63 63),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2455,Z6904,Z2455,Z2455⟩,⟨Z3546,(R Z7509 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,Z7834,(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,(R Z4995 u112 112),Z917,Z917⟩,⟨Z1955,Z6284,Z1955,Z1955⟩,⟨(R u117 Z2747 117),Z7078,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4229,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1126 u88 88),(R Z5228 u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2178 106),Z6733,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3001 57),(R Z7218 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4625,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,(R (R Z5493 u63 63) u112 112),Z1398,Z1398⟩,⟨Z2319,Z6814,Z2319,Z2319⟩,⟨Z3353,Z7384,Z3353,Z3353⟩⟩,⟨⟨Z707,(R Z4811 u78 78),Z707,Z707⟩,⟨(R Z1734 u42 42),(R Z5836 u63 63),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2471 64),Z6927,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3585,(R Z7575 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R Z5056 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2004 103),(R Z6368 u95 95),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7114 u88 88),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4281 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5297 u63 63) u112 112),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2198,Z6750,Z2198,Z2198⟩,⟨Z3052,(R Z7262 u95 95),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z592 68),(R Z4728 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,Z5556,Z1470,Z1470⟩,⟨Z2350,Z6836,Z2350,Z2350⟩,⟨Z3417,Z7441,Z3417,Z3417⟩⟩,⟨⟨Z723,(R Z4871 u78 78),Z723,Z723⟩,⟨(R u103 Z1808 103),Z5958,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2585,Z6967,Z2585,Z2585⟩,⟨Z3671,(R Z7640 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4068,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1023,(R Z5108 u112 112),Z1023,Z1023⟩,⟨(R Z2052 u39 39),(R Z6450 u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2918 57),Z7154,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R (R Z5339 u63 63) u90 90),Z1300,Z1300⟩,⟨Z2228,Z6769,Z2228,Z2228⟩,⟨(R Z3103 u128 128),Z7307,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z645,(R Z4766 u78 78),Z645,Z645⟩,⟨Z1509,(R Z5673 u112 112),Z1509,Z1509⟩,⟨Z2402,Z6869,Z2402,Z2402⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩,⟨⟨(R Z755 u95 95),(R Z4896 u78 78),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u68 Z1854 68),Z6052,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2661 u119 119),(R Z7006 u95 95),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3732,Z7714,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7724,(R u1 Z15 1)⟩,⟨Z760,Z4904,Z760,Z760⟩,⟨(R u68 Z1864 68),Z6092,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2691 u56 56),Z7040,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4119 u63 63),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),Z5132,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2060 103),(R Z6498 u95 95),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2931 121),Z7165,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z440,(R Z4367 u63 63),Z440,Z440⟩,⟨Z1311,(R (R Z5389 u63 63) u90 90),Z1311,Z1311⟩,⟨Z2236,Z6775,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7323 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4772 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1520,(R Z5680 u112 112),Z1520,Z1520⟩,⟨(R u103 Z2438 103),Z6878,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3501,Z7481,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R Z7784 u95 95),(R u65 Z33 65)⟩,⟨Z873,Z4952,Z873,Z873⟩,⟨Z1935,(R Z6198 u95 95),Z1935,Z1935⟩,⟨(R u53 Z2722 53),Z7065,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z277,Z4172,Z277,Z277⟩,⟨Z1100,(R Z5191 u63 63),Z1100,Z1100⟩,⟨(R u106 Z2163 106),Z6716,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2950 57),(R Z7193 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z529,(R Z4418 u63 63),Z529,Z529⟩,⟨Z1377,(R Z5430 u63 63),Z1377,Z1377⟩,⟨(R u106 Z2270 106),Z6793,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3259 u95 95) u119 119) u128 128),Z7358,(R (R (R Z3259 u95 95) u119 119) u128 128),(R (R (R Z3259 u95 95) u119 119) u128 128)⟩⟩,⟨⟨Z668,(R (R Z4796 u78 78) u90 90),Z668,Z668⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5804,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6911,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3566,Z7528,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z945,Z5026,Z945,Z945⟩,⟨Z1964,(R Z6314 u95 95),Z1964,Z1964⟩,⟨(R (R u117 Z2752 117) u119 119),Z7085,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨Z328,(R Z4250 u63 63),Z328,Z328⟩,⟨Z1137,Z5250,Z1137,Z1137⟩,⟨(R u106 Z2184 106),Z6738,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3015 57),(R Z7239 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4672 u63 63) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1425 96),(R Z5502 u63 63),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2325,(R Z6822 u88 88),Z2325,Z2325⟩,⟨Z3375,Z7398,Z3375,Z3375⟩⟩,⟨⟨Z712,(R (R Z4819 u78 78) u112 112),Z712,Z712⟩,⟨Z1761,(R (R Z5846 u63 63) u112 112),Z1761,Z1761⟩,⟨Z2507,Z6936,Z2507,Z2507⟩,⟨Z3594,Z7586,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3996 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R Z5076 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2012 103),(R Z6402 u88 88),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2788 117),(R Z7128 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z384 u88 88),(R Z4292 u90 90),(R Z384 u88 88),(R Z384 u88 88)⟩,⟨(R u57 Z1239 57),(R Z5311 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z6755 u95 95),Z2212,Z2212⟩,⟨Z3086,Z7294,Z3086,Z3086⟩⟩,⟨⟨Z605,(R (R Z4744 u78 78) u112 112),Z605,Z605⟩,⟨Z1481,(R Z5565 u63 63),Z1481,Z1481⟩,⟨Z2358,Z6845,Z2358,Z2358⟩,⟨Z3427,Z7450,Z3427,Z3427⟩⟩,⟨⟨Z732,(R Z4878 u78 78),Z732,Z732⟩,⟨(R u4 Z1827 4),Z5969,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2605,(R Z6979 u88 88),Z2605,Z2605⟩,⟨Z3689,(R Z7649 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7733 u95 95),(R u65 Z21 65)⟩,⟨(R u96 Z792 96),(R Z4921 u90 90),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 Z1903 117),(R Z6134 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2697 120),Z7049,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4126 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),Z5159,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 Z2072 120),Z6546,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2935 121),(R Z7176 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4385,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1346,(R (R Z5401 u90 90) u112 112),Z1346,Z1346⟩,⟨Z2240,Z6780,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7338 u88 88),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z656,(R Z4778 u78 78),Z656,Z656⟩,⟨(R u96 Z1541 96),(R Z5690 u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u103 Z2442 103),Z6888,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3531,(R Z7492 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,(R Z7791 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,Z4964,Z888,Z888⟩,⟨Z1945,Z6234,Z1945,Z1945⟩,⟨(R u53 Z2732 53),(R Z7070 u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,(R Z4186 u63 63),Z302,Z302⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨(R u106 Z2169 106),Z6721,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2973 121),Z7198,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z540,Z4505,Z540,Z540⟩,⟨(R Z1390 u95 95),Z5475,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2284 106),Z6800,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3317,(R Z7364 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z672,(R Z4801 u78 78),Z672,Z672⟩,⟨(R u65 Z1689 65),(R Z5816 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2464 64),Z6917,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3575,Z7552,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z961,(R Z5035 u63 63),Z961,Z961⟩,⟨Z1968,Z6334,Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R Z7098 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4256 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1155,(R Z5278 u112 112),Z1155,Z1155⟩,⟨(R u106 Z2188 106),Z6742,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3029 121),Z7245,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4688,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1438 96),(R Z5525 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2336,(R Z6826 u88 88),Z2336,Z2336⟩,⟨Z3384,(R Z7414 u95 95),Z3384,Z3384⟩⟩,⟨⟨Z716,(R Z4840 u78 78),Z716,Z716⟩,⟨(R Z1790 u39 39),(R Z5856 u63 63),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6942,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z7601 u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4025 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R (R Z5087 u63 63) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u103 Z2024 103) u119 119),Z6410,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z7134,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4304 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5324 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z6759,Z2219,Z2219⟩,⟨Z3093,(R Z7298 u95 95),Z3093,Z3093⟩⟩,⟨⟨Z615,(R (R Z4750 u63 63) u78 78),Z615,Z615⟩,⟨Z1498,(R (R Z5571 u63 63) u112 112),Z1498,Z1498⟩,⟨Z2368,(R Z6852 u95 95),Z2368,Z2368⟩,⟨Z3454,(R Z7456 u95 95),Z3454,Z3454⟩⟩,⟨⟨Z738,(R (R Z4883 u78 78) u112 112),Z738,Z738⟩,⟨(R u4 Z1834 4),Z6013,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z6992 u95 95),Z2613,Z2613⟩,⟨Z3718,(R (R Z7657 u88 88) u95 95),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,Z7754,(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4928,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6172,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u120 Z2703 120),(R Z7056 u88 88),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z248,Z4134,Z248,Z248⟩,⟨Z1070,(R Z5171 u63 63),Z1070,Z1070⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6582 u95 95),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2940 121),Z7182,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,(R Z4393 u112 112),Z512,Z512⟩,⟨Z1363,(R (R Z5407 u63 63) u90 90),Z1363,Z1363⟩,⟨Z2248,(R Z6784 u95 95),Z2248,Z2248⟩,⟨Z3183,(R Z7344 u95 95),Z3183,Z3183⟩⟩,⟨⟨Z660,(R (R Z4783 u63 63) u78 78),Z660,Z660⟩,⟨Z1567,(R Z5701 u63 63),Z1567,Z1567⟩,⟨Z2446,Z6898,Z2446,Z2446⟩,⟨Z3540,(R (R Z7503 u88 88) u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,Z7823,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z914 u90 90),Z4976,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1950,Z6273,Z1950,Z1950⟩,⟨(R u117 Z2739 117),Z7075,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z309,Z4196,Z309,Z309⟩,⟨Z1122,(R Z5221 u63 63),Z1122,Z1122⟩,⟨(R u106 Z2175 106),Z6728,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7206 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z545,Z4616,Z545,Z545⟩,⟨Z1394,(R Z5487 u63 63),Z1394,Z1394⟩,⟨Z2302,Z6808,Z2302,Z2302⟩,⟨Z3339,(R Z7368 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z678,(R Z4807 u78 78),Z678,Z678⟩,⟨Z1712,(R Z5827 u63 63),Z1712,Z1712⟩,⟨(R u64 Z2468 64),Z6922,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3581,(R Z7568 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z968,(R Z5046 u63 63),Z968,Z968⟩,⟨Z1973,Z6358,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7109 u88 88) u95 95),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4265 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z5292 u112 112),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2194,Z6746,Z2194,Z2194⟩,⟨(R u121 Z3039 121),(R Z7259 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4706 u63 63),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R Z5531 u63 63),Z1450,Z1450⟩,⟨Z2346,Z6833,Z2346,Z2346⟩,⟨Z3412,(R Z7430 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z720,(R Z4847 u78 78),Z720,Z720⟩,⟨(R u103 Z1802 103),(R Z5868 u63 63),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2576,Z6956,Z2576,Z2576⟩,⟨Z3645,(R (R Z7634 u88 88) u95 95),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4047 u63 63) u78 78),Z175,Z175⟩,⟨(R u68 Z1012 68),Z5099,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u103 Z2029 103) u119 119),Z6430,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R Z7141 u95 95),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4310 u63 63) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z5334 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2223,Z6766,Z2223,Z2223⟩,⟨(R Z3100 u128 128),Z7303,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z640,(R Z4754 u78 78),Z640,Z640⟩,⟨Z1506,(R Z5580 u63 63),Z1506,Z1506⟩,⟨(R u106 Z2391 106),Z6864,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3462,Z7462,Z3462,Z3462⟩⟩,⟨⟨Z746,(R (R (R Z4888 u63 63) u78 78) u112 112),Z746,Z746⟩,⟨(R u68 Z1848 68),Z6040,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,(R Z7003 u95 95),Z2647,Z2647⟩,⟨Z3725,(R Z7702 u95 95),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3786,(R Z7778 u95 95),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4936 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨Z2707,Z7061,Z2707,Z2707⟩⟩,⟨⟨Z254,Z4157,Z254,Z254⟩,⟨Z1090,(R (R Z5177 u63 63) u112 112),Z1090,Z1090⟩,⟨(R u121 Z2123 121),(R Z6594 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z7188,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z518,Z4400,Z518,Z518⟩,⟨Z1369,(R (R Z5417 u63 63) u90 90),Z1369,Z1369⟩,⟨(R Z2265 u42 42),Z6788,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3206 u128 128),Z7354,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z664,(R (R Z4790 u78 78) u90 90),Z664,Z664⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z5793,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2456,(R Z6905 u88 88),Z2456,Z2456⟩,⟨Z3547,Z7518,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3840,Z7837,(R u4 (R u1 Z91 1) 4)⟩,⟨Z935,Z4999,Z935,Z935⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨(R u117 Z2748 117),Z7079,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,Z4232,Z321,Z321⟩,⟨(R Z1128 u88 88),Z5232,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2179 106),Z6734,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3002 57),Z7223,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4646 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1409,Z5496,Z1409,Z1409⟩,⟨Z2320,Z6815,Z2320,Z2320⟩,⟨Z3355,Z7385,Z3355,Z3355⟩⟩,⟨⟨Z708,(R (R Z4812 u63 63) u78 78),Z708,Z708⟩,⟨(R u106 Z1743 106),(R Z5837 u63 63),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2472,Z6928,Z2472,Z2472⟩,⟨Z3586,(R Z7576 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3977 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R Z5066 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2005 103),Z6378,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2784 117),(R Z7115 u88 88),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4284 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1205 u56 56),Z5300,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2202,Z6751,Z2202,Z2202⟩,⟨(R u64 Z3069 64),Z7274,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z595,(R Z4730 u63 63),Z595,Z595⟩,⟨Z1471,(R Z5558 u63 63),Z1471,Z1471⟩,⟨Z2351,(R Z6839 u95 95),Z2351,Z2351⟩,⟨Z3418,(R Z7444 u95 95),Z3418,Z3418⟩⟩,⟨⟨Z724,(R Z4873 u78 78),Z724,Z724⟩,⟨Z1815,Z5961,Z1815,Z1815⟩,⟨Z2598,Z6968,Z2598,Z2598⟩,⟨Z3674,(R Z7641 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4088,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),Z5109,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6458 u88 88) u95 95),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2926 57),Z7158,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4352,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5354 u90 90),Z1302,Z1302⟩,⟨Z2230,(R Z6770 u95 95),Z2230,Z2230⟩,⟨(R Z3104 u128 128),Z7309,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4767 u63 63) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1510,Z5675,Z1510,Z1510⟩,⟨Z2405,Z6870,Z2405,Z2405⟩,⟨Z3491,Z7475,Z3491,Z3491⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4897 u63 63) u78 78),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1857 68),(R Z6054 u88 88),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2665 u119 119),Z7024,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3733,Z7715,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29330 ok29330)
