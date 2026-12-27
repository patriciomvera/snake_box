import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s16219 : Store4 := (node (node (node (node (node (lf 548869) (lf 3959808043) (lf 14832853197) (lf 8926494832)) (node (lf 11476787339) (lf 1531963) (lf 1941675) (lf 117661569302606)) (node (lf 3825410069) (lf 98530627489893313900199942) (lf 3195149) (lf 103363622961166)) (node (lf 105014166282391) (lf 122609573945543) (lf 3391845) (lf 107763951239216))) (node (node (lf 1335443) (lf 91277957943850287122169894) (lf 122610245099727) (lf 119857371365406)) (node (lf 6420178585566483398790) (lf 68723570860085) (lf 8523735119) (lf 139652607492186)) (node (lf 10404369013426501148682) (lf 7047028805) (lf 3227927) (lf 10737680404)) (node (lf 8191075032088930599054) (lf 62127843418129) (lf 3473785) (lf 114361826410556))) (node (node (lf 1237127) (lf 8781505959233624260750) (lf 13134568226422340206628) (lf 917548)) (node (lf 9731956877) (lf 12819325087) (lf 8523800679) (lf 855780692867924016)) (node (lf 14832607373) (lf 14698520779) (lf 3408175) (lf 104463671476246)) (node (lf 92370051022980) (lf 14765719748) (lf 963857190736281630) (lf 122059750096976))) (node (node (lf 1253521) (lf 11363464596172608782372) (lf 66528037642341) (lf 13825065012)) (node (lf 10182836929063844724740) (lf 4094107697) (lf 14093884496544365527102) (lf 107761535320076)) (node (lf 52231030448159) (lf 121510062301325) (lf 3342663) (lf 107762877497376)) (node (lf 7046766629) (lf 14564384969) (lf 963883579015348302) (lf 7046766629)))) (node (node (node (lf 155659) (lf 12550758539) (lf 1826911) (lf 10603560990)) (node (lf 9887797121270329483268) (lf 94905178124558541550600218) (lf 130857723052202) (lf 13825409102)) (node (lf 5973155865) (lf 127008023109831) (lf 3162383) (lf 114358739402766)) (node (lf 122608365609119) (lf 122609439662223) (lf 3457387) (lf 120958090969136))) (node (node (lf 106501) (lf 97318524477583) (lf 140202699579599) (lf 10604183582)) (node (lf 7600842271574514024582) (lf 8389107757) (lf 16040911055) (lf 15435956326)) (node (lf 14698373275) (lf 13490512069) (lf 3162395) (lf 12616957972)) (node (lf 8191210140077751713934) (lf 114912858316945) (lf 3375485) (lf 127555966140476))) (node (node (lf 335879) (lf 7583703087) (lf 108203214782563847118798886) (lf 139646433361964)) (node (lf 10805715085) (lf 140200551866527) (lf 1693419988264484920) (lf 5903597691702104670220)) (node (lf 120958896783500) (lf 14698504387) (lf 3391803) (lf 127553416003606)) (node (lf 10847144907794660253702) (lf 48934106488855) (lf 95666571690028) (lf 10847144907794660253702))) (node (node (lf 1646745) (lf 12819161239) (lf 128108541313192) (lf 139646433361972)) (node (lf 10256777027746147745798) (lf 1441185969646010416) (lf 140203706269886) (lf 127552744914956)) (node (lf 34636696870927) (lf 8707854109071898132676) (lf 3342673) (lf 122056528871456)) (node (lf 11342766245) (lf 52233044189211) (lf 14362386518) (lf 11342766245)))) (node (node (node (lf 548883) (lf 33538393350157) (lf 69825364451407) (lf 86868935213086)) (node (lf 1171471) (lf 104466222637210) (lf 8389501029) (lf 119861129461846)) (node (lf 12416458905) (lf 8486466157489772093574) (lf 3326223) (lf 122055320911886)) (node (lf 105014032031887) (lf 8781587041621250719886) (lf 3441009) (lf 104465953177656))) (node (node (lf 1155205) (lf 131403519221903) (lf 1144036915530088654) (lf 86869472477214)) (node (lf 3288473615) (lf 4228341807) (lf 16040714415) (lf 17046683760)) (node (lf 12684894363) (lf 14027399365) (lf 3178785) (lf 14898937876)) (node (lf 10805829777) (lf 114912791199888) (lf 3473789) (lf 127556100358206))) (node (node (lf 598057) (lf 11879694504) (lf 127558852591782) (lf 119858445107246)) (node (lf 14027071633) (lf 140200551768223) (lf 1040507) (lf 6493974566855176880140)) (node (lf 18144022454287) (lf 44535388872717) (lf 3522881) (lf 104463939911706)) (node (lf 15503581351) (lf 119311441649815) (lf 11678031918) (lf 15503581351))) (node (node (lf 1006739467) (lf 104465954029718) (lf 893003) (lf 12483264570)) (node (lf 14429642899) (lf 4765294659) (lf 3383707) (lf 6493974567954688507918)) (node (lf 52228882882575) (lf 8707854107422429315212) (lf 3277145) (lf 127554355527716)) (node (lf 11879653541) (lf 122060556427466) (lf 15436128358) (lf 11879653541)))) (node (node (node (lf 1597573) (lf 26941189316623) (lf 52232641437727) (lf 918821193455861790)) (node (lf 81605370723245044590043142) (lf 4094124085) (lf 7584211047) (lf 126458467762266)) (node (lf 50031738740763) (lf 5973286983) (lf 3277077) (lf 10066509844)) (node (lf 122606218043535) (lf 1712209) (lf 3375481) (lf 127555697705016))) (node (node (lf 188423) (lf 7010555477762724118670) (lf 1144036915261587614) (lf 1144009971319816236)) (node (lf 5435957261) (lf 8523341871) (lf 974931) (lf 126452159529060)) (node (lf 14832607387) (lf 15638077641) (lf 3162407) (lf 87970996813846)) (node (lf 11208532131) (lf 14832836805) (lf 3408255) (lf 114362497499206))) (node (node (lf 1187973) (lf 3959857203) (lf 66527500755045) (lf 139649654702126)) (node (lf 1812111379) (lf 4228358177) (lf 1711436586065690684) (lf 7674638245168773726220)) (node (lf 34636831121431) (lf 112713566560397) (lf 3162439) (lf 96767761055776)) (node (lf 3288670247) (lf 122060220711062) (lf 6711312391) (lf 3288670247))) (node (node (lf 1812062219) (lf 8120639541) (lf 811051) (lf 113263388508236)) (node (lf 2214797335) (lf 97926681079912863791333380) (lf 3260681) (lf 91268994875406)) (node (lf 88521357615247) (lf 44535523106831) (lf 3342685) (lf 101166881374256)) (node (lf 15637815465) (lf 122060489179290) (lf 17046741118) (lf 15637815465))))) (node (node (node (node (lf 90119) (lf 11745452195) (lf 1810651) (lf 783713199668428830)) (node (lf 13624270987) (lf 34638710399003) (lf 1958091) (lf 119860592590926)) (node (lf 5972893717) (lf 98531217785703672605851654) (lf 3244301) (lf 104463134605326)) (node (lf 122606352326807) (lf 114912858267791) (lf 3457381) (lf 108863462883376))) (node (node (lf 1597587) (lf 91277957943850287122169870) (lf 140202699612375) (lf 10604019742)) (node (lf 7600770206283894702214) (lf 68723570860077) (lf 8523735087) (lf 15435874404)) (node (lf 12550660251) (lf 5973352521) (lf 3277079) (lf 11811553300)) (node (lf 8191210140627843104918) (lf 12396576851988690042896) (lf 3539321) (lf 118759872987196))) (node (node (lf 1368199) (lf 1450033) (lf 1892455) (lf 983084)) (node (lf 10805715087) (lf 17114325179) (lf 8523800663) (lf 11811971120)) (node (lf 103364831690892) (lf 13893198019) (lf 3457327) (lf 114359276273686)) (node (lf 11275640964) (lf 1761367) (lf 981871589245796382) (lf 127557308317776))) (node (node (lf 1384593) (lf 12819308711) (lf 15638249672) (lf 917556)) (node (lf 1243022086067363844) (lf 4094107681) (lf 17114710238) (lf 114358605185036)) (node (lf 17044242358287) (lf 130306155323533) (lf 3211601) (lf 108862389141536)) (node (lf 3825606697) (lf 14564384921) (lf 981897977524863054) (lf 3825606697)))) (node (node (node (lf 286731) (lf 33538124898317) (lf 52232909938767) (lf 86869740453918)) (node (lf 13758472331) (lf 105016045559963) (lf 7584194661) (lf 13825441870)) (node (lf 10805780631) (lf 7896134315035445444742) (lf 3211535) (lf 118756785979406)) (node (lf 87421577519247) (lf 131406606491791) (lf 3285391) (lf 122057602613296))) (node (node (lf 172037) (lf 131403519221927) (lf 122609976598687) (lf 10604216350)) (node (lf 1187857) (lf 68723570810925) (lf 16040911023) (lf 15436021862)) (node (lf 120409073901723) (lf 14027399367) (lf 3195163) (lf 13288128532)) (node (lf 1318945) (lf 114912791199944) (lf 3391869) (lf 114361960628286))) (node (node (lf 204817) (lf 7583703085) (lf 128108608413863) (lf 102266258800686)) (node (lf 11879456909) (lf 12819226783) (lf 1693419988264353848) (lf 6493893502061884063756)) (node (lf 120958896832652) (lf 14698504331) (lf 3350935) (lf 87971265249306)) (node (lf 11745435815) (lf 52232641372183) (lf 1105964) (lf 11745435815))) (node (node (lf 1646761) (lf 12752191654) (lf 128108541313192) (lf 918836586081779770)) (node (lf 10256777031044749778950) (lf 1441185969645944864) (lf 3195139) (lf 9529622542)) (node (lf 52228882915343) (lf 8117504253868195217548) (lf 3178841) (lf 127554087092256)) (node (lf 11879653543) (lf 52232909840411) (lf 14362402902) (lf 11879653543)))) (node (node (node (lf 77978150488493595035746308) (lf 33538124849165) (lf 52232909873183) (lf 837756399626174494)) (node (lf 81604190059559036492267526) (lf 103366643761306) (lf 7315693613) (lf 14362214486)) (node (lf 14563942553) (lf 1646665) (lf 3178773) (lf 127552879132686)) (node (lf 122606218076303) (lf 8781650092566125297806) (lf 3457393) (lf 114361557975096))) (node (node (lf 1351813) (lf 105015105904783) (lf 1004422578034032798) (lf 1035914783767707678)) (node (lf 5435957263) (lf 4228341791) (lf 62129722499121) (lf 1015928)) (node (lf 14832378011) (lf 14564270277) (lf 3211553) (lf 15570108436)) (node (lf 88521290481808) (lf 114912791167120) (lf 3539325) (lf 114362363281476))) (node (node (lf 79791760605869320014184452) (lf 11879694480) (lf 130857387475110) (lf 11677859886)) (node (lf 14027202705) (lf 1144019321196232862) (lf 1007707) (lf 7674566187574735667212)) (node (lf 34636831121435) (lf 51132727140365) (lf 3195205) (lf 114359544709146)) (node (lf 8486285992611741450374) (lf 122609976533143) (lf 11678048302) (lf 8486285992611741450374))) (node (node (lf 1812045835) (lf 12752044182) (lf 892971) (lf 139650460008506)) (node (lf 14429708439) (lf 13356277955) (lf 3178761) (lf 7674566188674247294990)) (node (lf 52231030431767) (lf 8707854109071898083468) (lf 3342681) (lf 96768163708966)) (node (lf 12416524453) (lf 122060556427418) (lf 1089648) (lf 12416524453)))) (node (node (node (lf 1204363) (lf 34637904994319) (lf 69825364418591) (lf 918821193724297246)) (node (lf 81605370723245044522893318) (lf 4094124077) (lf 8523751535) (lf 14630649946)) (node (lf 10404224882845061103626) (lf 7047028807) (lf 3326229) (lf 855768595756695572)) (node (lf 122608365592727) (lf 62127843434573) (lf 3408249) (lf 104466221613116))) (node (node (lf 319495) (lf 8781505959783715651750) (lf 827491) (lf 426028)) (node (lf 3288604689) (lf 8523341855) (lf 974899) (lf 139646433362020)) (node (lf 12684894349) (lf 15638143177) (lf 3227943) (lf 96767089967126)) (node (lf 93469629776035) (lf 1810649) (lf 3441023) (lf 120959567364166))) (node (node (lf 1253509) (lf 33538930286613) (lf 66528037642343) (lf 1144009971320356910)) (node (lf 1812127763) (lf 4228325425) (lf 14093884496544902529118) (lf 96766418878476)) (node (lf 52229017165847) (lf 121510062301381) (lf 3211591) (lf 101165807632416)) (node (lf 3825541159) (lf 1777753) (lf 8926396468) (lf 3825541159))) (node (node (lf 9597722763) (lf 66524279119913) (lf 109412288176133264657432618) (lf 13691191372)) (node (lf 3825410071) (lf 918844288368394372) (lf 3293449) (lf 7674638246268285353998)) (node (lf 105014166282395) (lf 52232238784527) (lf 3162463) (lf 103365904662576)) (node (lf 15637881001) (lf 1810525) (lf 17046757502) (lf 15637881001))))) (node (node (node (node (lf 155655) (lf 12550791339) (lf 14832853197) (lf 837756396002181150)) (node (lf 9887652990688889487364) (lf 94905178124558541550665770) (lf 1958059) (lf 126457662455886)) (node (lf 3825475609) (lf 98531217821735768226848774) (lf 3260685) (lf 107761669537806)) (node (lf 105014166282383) (lf 122609573945487) (lf 3457383) (lf 114361021104176))) (node (node (lf 1597603) (lf 97318524510351) (lf 122610245099679) (lf 126454441230366)) (node (lf 7600842263877932630150) (lf 4094074925) (lf 7449731119) (lf 917604)) (node (lf 14698143899) (lf 7047094345) (lf 3293463) (lf 12348489748)) (node (lf 8191210140627843104910) (lf 12396716465226540187664) (lf 3187075) (lf 120958896275516))) (node (node (lf 1630343) (lf 3288719405) (lf 57731273252903) (lf 1015852)) (node (lf 11879456911) (lf 105015911243935) (lf 66527500640313) (lf 11812167728)) (node (lf 120957017735308) (lf 14698537163) (lf 3473717) (lf 120956346138646)) (node (lf 1368103) (lf 52232775721031) (lf 10604290078) (lf 127558113624156))) (node (node (lf 1646737) (lf 12819308695) (lf 15638249640) (lf 983092)) (node (lf 10256524826167014998022) (lf 4094042145) (lf 17114710206) (lf 120955675049996)) (node (lf 34636696870935) (lf 121509793800333) (lf 3244369) (lf 114359947362336)) (node (lf 7046832169) (lf 119311374549144) (lf 13825515598) (lf 7046832169)))) (node (node (node (lf 548875) (lf 33538393350181) (lf 69825364451415) (lf 918821190502875166)) (node (lf 13758505101) (lf 103916399583387) (lf 8389533805) (lf 139651802185806)) (node (lf 12416393367) (lf 8486430125394151096454) (lf 3244303) (lf 120955809267726)) (node (lf 105014032031895) (lf 8781650092566125297862) (lf 3375473) (lf 127555160834096))) (node (node (lf 303109) (lf 105015240155279) (lf 140202699579551) (lf 139648580960286)) (node (lf 1140973581) (lf 1548474) (lf 17114718415) (lf 983152)) (node (lf 8043618172539877081226) (lf 14564270279) (lf 3244315) (lf 13959299092)) (node (lf 1297054836638023696) (lf 941365585509941392) (lf 3416479) (lf 120959030493246))) (node (node (lf 335889) (lf 7583703081) (lf 130857454854342) (lf 112161863598126)) (node (lf 14026940557) (lf 17114325167) (lf 1693419987324829752) (lf 738667307118788620)) (node (lf 1302559) (lf 1679437) (lf 3408193) (lf 96767358402586)) (node (lf 11745419427) (lf 122610110881991) (lf 8926396460) (lf 11745419427))) (node (node (lf 7379454317793767374980) (lf 12752191638) (lf 15638003880) (lf 12483166266)) (node (lf 10256777031044682629126) (lf 1441184869865881632) (lf 3416479) (lf 82472901722126)) (node (lf 52231030431771) (lf 8707800064226900869260) (lf 3211609) (lf 96768029491236)) (node (lf 12416524455) (lf 104576584825608357357961290) (lf 14630821978) (lf 12416524455)))) (node (node (node (lf 1138821) (lf 90673421238059478307651620) (lf 69825364451359) (lf 837756400431480862)) (node (lf 81605370651179753903570950) (lf 104466155389082) (lf 8389501005) (lf 14362280022)) (node (lf 14564139161) (lf 4899528773) (lf 3195157) (lf 720658405899026452)) (node (lf 122608365592731) (lf 8781650092566125265038) (lf 3482023) (lf 120958627840056))) (node (node (lf 1613957) (lf 105015105872015) (lf 1144036915530088606) (lf 1144001175227334686)) (node (lf 2214731789) (lf 8523341883) (lf 62129454063665) (lf 17046683768)) (node (lf 12684845197) (lf 15638012101) (lf 3244321) (lf 84672461881366)) (node (lf 1335331) (lf 114912656949392) (lf 3359103) (lf 120959433146436))) (node (node (lf 1187975) (lf 97318457376912) (lf 1908841) (lf 11677925422)) (node (lf 1204243) (lf 4228358201) (lf 1007675) (lf 87970325725196)) (node (lf 52229017165851) (lf 51132458639373) (lf 3227973) (lf 127553684439066)) (node (lf 1384489) (lf 122060287959238) (lf 95666438012974) (lf 1384489))) (node (node (lf 2885787659) (lf 1515577) (lf 909387) (lf 102262098395194)) (node (lf 7895918115861830975622) (lf 111063963566275) (lf 3211529) (lf 87970459942926)) (node (lf 52231030431759) (lf 1695823) (lf 3359067) (lf 101166210285606)) (node (lf 15637749925) (lf 999920078253801626) (lf 1106032) (lf 15637749925)))) (node (node (node (lf 1335435) (lf 34637770711055) (lf 69825364353055) (lf 113260301500446)) (node (lf 113811198697611) (lf 8389107771) (lf 7584211023) (lf 14630715482)) (node (lf 10404368998033136959498) (lf 5436416069) (lf 3162391) (lf 10334978068)) (node (lf 122608365592719) (lf 62127843434513) (lf 3424633) (lf 107764756545596))) (node (node (lf 581639) (lf 8781505959783715651726) (lf 843875) (lf 819244)) (node (lf 5436088337) (lf 69823216705567) (lf 811059) (lf 8322482276)) (node (lf 14832377997) (lf 6107553867) (lf 3309863) (lf 101165136543766)) (node (lf 55528894341157) (lf 1777861) (lf 3473791) (lf 122059079008326))) (node (node (lf 1384581) (lf 31339638464533) (lf 62129454243881) (lf 12482723892)) (node (lf 10403111059) (lf 4228325409) (lf 14093884496544902529086) (lf 101164465455116)) (node (lf 34636831121423) (lf 114912724033677) (lf 3227975) (lf 103364830920736)) (node (lf 7046766631) (lf 1549287205854838808) (lf 8053489671) (lf 7046766631))) (node (node (lf 10403029131) (lf 8120639529) (lf 1958125) (lf 13691224140)) (node (lf 5972893719) (lf 1630279) (lf 3326217) (lf 96766553096206)) (node (lf 122606352326811) (lf 52232104501263) (lf 3318163) (lf 104465416306736)) (node (lf 3154485291) (lf 68725718605901) (lf 8926396516) (lf 3154485291))))) (node (node (node (node (lf 548871) (lf 12550758563) (lf 1810637) (lf 918821190502809630)) (node (lf 9887797105876965343236) (lf 94905178124558541550665754) (lf 1663147) (lf 13825343566)) (node (lf 5972959257) (lf 118211393151171) (lf 3326221) (lf 108861181181966)) (node (lf 122606352326799) (lf 122609439694991) (lf 3359083) (lf 118759067680816))) (node (node (lf 7158066364012550996100) (lf 105015240155303) (lf 140202699612319) (lf 10604118046)) (node (lf 7600842271574581174406) (lf 8389107765) (lf 17114718439) (lf 983140)) (node (lf 12550627475) (lf 7047159881) (lf 3326231) (lf 972880879511109652)) (node (lf 8191210140627843072142) (lf 12396716465226405969936) (lf 3219847) (lf 122058407919676))) (node (node (lf 139271) (lf 62125695688749) (lf 108203214782563847118798918) (lf 17046683692)) (node (lf 14026940559) (lf 140200551866543) (lf 1693419988264484952) (lf 12751495230)) (node (lf 120958896832666) (lf 13893197963) (lf 3359035) (lf 122055857782806)) (node (lf 10846892702916925472774) (lf 52232775720983) (lf 10603446279) (lf 127558247841886))) (node (node (lf 1384601) (lf 12416508055) (lf 128108541313192) (lf 1015860)) (node (lf 84023517438318590189256710) (lf 3825606689) (lf 17114579134) (lf 122055186694156)) (node (lf 52228882915351) (lf 130305886822541) (lf 3260753) (lf 120957017227296)) (node (lf 7046897705) (lf 1794139) (lf 981902375571374166) (lf 7046897705)))) (node (node (node (lf 286739) (lf 26941055082509) (lf 52232909938719) (lf 10603626526)) (node (lf 918813498284261508) (lf 104466222637226) (lf 7584194605) (lf 9371981930616901648462)) (node (lf 14563877015) (lf 8486466154191170060422) (lf 3260687) (lf 8560289127390813863950)) (node (lf 122606218076311) (lf 8191291231262545068174) (lf 3408241) (lf 103366441533496))) (node (node (lf 565253) (lf 131404458762415) (lf 140202699514015) (lf 1035914782559731742)) (node (lf 2214731791) (lf 1564735) (lf 17114718383) (lf 1015920)) (node (lf 10805797005) (lf 15638012103) (lf 3277083) (lf 14764703764)) (node (lf 10805829785) (lf 941365585509941392) (lf 3441021) (lf 122058542137406))) (node (node (lf 598033) (lf 97318457376912) (lf 130857454854310) (lf 113261375242286)) (node (lf 11879587985) (lf 17114325151) (lf 1024123) (lf 6493947545257412608012)) (node (lf 18144022454295) (lf 51132727140421) (lf 3473729) (lf 103364428267546)) (node (lf 15503515811) (lf 122610110881943) (lf 963865986829303854) (lf 15503515811))) (node (node (lf 1138699) (lf 12349390998) (lf 909421) (lf 12483231802)) (node (lf 10671546515) (lf 1597507) (lf 3547567) (lf 84671925010446)) (node (lf 34636696838159) (lf 8707854109071898132620) (lf 3227993) (lf 103365099356196)) (node (lf 15637749927) (lf 122610379350171) (lf 1089636) (lf 15637749927)))) (node (node (node (lf 1204357) (lf 1433647) (lf 69825364418639) (lf 112160789856286)) (node (lf 81605370723237347941498886) (lf 1548349) (lf 8389500973) (lf 139652339056726)) (node (lf 1269787) (lf 5436416071) (lf 3227925) (lf 828744798566531092)) (node (lf 105014031999119) (lf 8781650092016033906830) (lf 3252619) (lf 122058139484216))) (node (node (lf 122887) (lf 131404458745999) (lf 1144036915530023070) (lf 11677319212)) (node (lf 3288473613) (lf 4228243487) (lf 13577312605488510992432) (lf 17046683772)) (node (lf 14832328845) (lf 14564335817) (lf 3277089) (lf 6789122477532624715798)) (node (lf 2617548835) (lf 6107619411) (lf 3383707) (lf 122058944790596))) (node (node (lf 1384583) (lf 11879645328) (lf 62129454243941) (lf 11677958190)) (node (lf 1543675923) (lf 4228358193) (lf 1711436586065690716) (lf 90169349013516)) (node (lf 18144022421519) (lf 114912724082829) (lf 3342661) (lf 7674638256163890004000)) (node (lf 2751782949) (lf 999917878962077846) (lf 1089588) (lf 2751782949))) (node (node (lf 5033271307) (lf 3825639465) (lf 909355) (lf 1144016568390123578)) (node (lf 1677910037) (lf 11953832472922519257092) (lf 3227913) (lf 90169483231246)) (node (lf 88521357615255) (lf 52232238784583) (lf 3391835) (lf 103365233573926)) (node (lf 12416589993) (lf 120960977551514) (lf 1089660) (lf 12416589993)))) (node (node (node (lf 1597579) (lf 91276186993368266130636814) (lf 12913148743045081579550) (lf 117658348077086)) (node (lf 113811198828687) (lf 33539064504365) (lf 8523735143) (lf 14630748250)) (node (lf 10404369013426501148690) (lf 5973286981) (lf 3211543) (lf 828750296124751892)) (node (lf 7010483411371519295630) (lf 62127843418185) (lf 3449251) (lf 108864268189756))) (node (node (lf 1171591) (lf 8781505959783715618958) (lf 57731139018789) (lf 15435874348)) (node (lf 5436219409) (lf 12819325103) (lf 8523817079) (lf 126452159676518)) (node (lf 14832607393) (lf 13893214411) (lf 3457325) (lf 103364159832086)) (node (lf 92370051022980) (lf 1810629) (lf 927828393717252126) (lf 120960238452816))) (node (node (lf 1646725) (lf 33538661720085) (lf 66527500754985) (lf 13690830900)) (node (lf 1243006692703223812) (lf 4228259873) (lf 14093884496544902398014) (lf 103363488743436)) (node (lf 52229017165839) (lf 130306960662733) (lf 3260743) (lf 104464342564896)) (node (lf 3825541157) (lf 1549304248486395928) (lf 13691297868) (lf 3825541157))) (node (node (lf 10403045515) (lf 12416516248) (lf 1941707) (lf 139651667968076)) (node (lf 2214797333) (lf 47834058006599) (lf 3178765) (lf 101164599672846)) (node (lf 88521357582479) (lf 114912858300559) (lf 3342687) (lf 7674728336952530599984)) (node (lf 3959791659) (lf 191321265094732) (lf 8926494820) (lf 3959791659))))))
set_option maxRecDepth 524288 in
private def p16219 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10341f6488b89760a12444c0db01c9221e05880af0ead221603c8094910702f405986f091031484072424f83ee093a224c329089121fe2bc85ba90fb12a40e7845290f7038443cc5150a3d07860f0881490ef141428c428784b20a641434875857e081414a4873897e137a438c0dd01e9219e102886710a121be16184e490db12a4184844c90d70cec23642cd895e0b32434c4af058e13a2433c1390529129e25484a68b1712942c5486585f60f02431c06107692186258848887db12fc1f645778922133a253c309071911d625384e288e3125c15484d887db15dc1f6847108ea133c3ff84da90bf0aec26f485d8ffe136242dc2f3061521660ab870c85f3156c29c82f890af0bdc2ab805290ab01fc050485389da166a428c205051d213e03f80a8909b14e417b4839868a100c1f840138026142a40fc51d09d5203e03f87d28feb01fc0514401868210041f845ad895e138a2d3c495099d029e06380a68b4b0f341f2459f8dea0564376459d867a0fb22cbc1f908d5165625684e28b270314053458b83fa11ea1c7c483071d1126179830e810700f40414081807e020221ec43d0891160601c8838888f10f4223428989aa0a222bfc0410fe9032e065825685f300bc17c42f7805e0bda042c0290109021e0148086811300a404440e9807203a2073c03901cd03b601c80ec81d700e407540e580720392070c02b01c1024e01b8092812f00dc04b4095806e025204dc0370135026601b8098838f00ec0e340e38056038a0e4c03b0391037e01580de860700f41814301807a0c02182c03d0609137e26884de8afb16b42c045058b161412287c58b0a1d159e2c585668abf162c2af45558b2e155229dc5970a7514862cb85208a2f165c28b455d8b2e157223dc59508f515ee2ca85928af3167c2ce454b8a9615fa2b9c54b0af1155e2a585568ad3152c2b945618a9615a22a9c54b0ac114f62be853c8027169c00945398b4e154a295c5a70a5513f62d2857a89f7169429c405389fa014a27ac4fb00a513ce27a805289d713cc029401389d6004a26bc4d1101d0a1626a8284850f135414344cf899e135a3e6c4cf0f990fb626983ec888310ec2204803807e21323e9c03f103d1b5e258880283a7010c0e9430f808a0c3a186c04506190c2e022830a8623011418840a5807e0292054c03f015103d602080f4814f00fc05340a1807e0282051c03f0145023e018808e838700cc0e141c18066070217dc03505f50dfe26787d2842300fc1bf420d8422083436b482985ce1daa041c3171051020605080810106122224fc75d0f1e0b9c3bd4449893e11221bfc0c706fe213604180a290970b041a348498d3e105431543d7808a0f5a423c68b08221a7a26ec4cf09b916de24884d9899e13622a2c2bb0a8914fe2ca853e89bb13642db84dc901700c400b80150296050c1f7812c8b0716cc27782e88a8b133c40584d884c309842c185950a892116112822d0529142601b85a50a120252223c49f088d13de2cb84f700a520a61d2882900a5210e28485a50a6206b2420c3cd07a2069a41fc56b0a3b169428e44f989f2014a418c1ad1062148241ec56d0a2b169c28a483b87fa19fa41cc0d701cd102e41c868d08161a5a41cc40d08221a02280c6a10d06105c348412182421402139c041008609ca2b7c5970add20de29888358b4a1422419c56f1063165c29a482f8b4e140227cc4f901be162c28c482d87be07a602981e90ae120a641484f6905715bc414c5970ac9209e063806c904b0454036428983fe0a8c1444575895e15d22dac4a709c9161606781b28a8f16542c24223848a088a26ec5b50a8e134426e84bb0509208e1d885a89043130424f84da903f0314051481d88ca206e0fb827e90330aa412282ea902f0d0420083f68a531694294481583d2014a409c48707ed162624d84da88f7162423d45ab899e130c26f44ed89da16aa1c9c09f0725138626884e090230c243e4480f89421382406c5ab0b5a1532148c2c10529094e160829084a3094c0318250868f03cc1394343868e0d0c013480b8ffe202626884c1093e13722c3c4a90612114a2bac2c709c90b3616684e489e313c42c3847a897312541fe841109a2135c2d484f10aea16d425c4807849612da2c7c5ab0b5a163a402c4d109b91fe616082050ff1200e04f8205058a08f2400c0f304d91ffe2db85b48ffb109407983d889b7134426d47fb822a09fa3fcc12305291fde2ba85b78b6e16a22a1c5950a851fd605480a70036018407a41e98b1613e20dfc03303d206fa3f9c5150243169c299411f8242002408f41bf837206fa3f8c04303da01b23f7c32b07020eca3f6c045065e01b23f5c76b096a1d923f4c111036515662d285588fcf0ce403647e589620e5a1d8c5b70a8d0eae1d5806507611f8e07981a88fc3068c11681a08fbf14842cb850c8aa30d041fb44b989a2128419e84db09720fb2277c4ef0aa11f76210834507e11f6e21087d9868a0fe23e9c497055613623e8c4d10fb1152626887d309e216a43e8854909da16e43ecc4e108de13623ebc5b90fab16b42a447d389a2151c2da82870976137a3e8c28908e613623e7c33508d515de26885750aee13c427685a90b72135c23784da8f9b125426c44cb84f2132a3e5c5b70b691f2625581d108a51196030806704ad118e231806b08c9) (ReplayFast.packedGroup 6 0xaec20d85aa872712c41c9458d840a0b1414a44f1900e13c42c6488d821a03d2437c34907e1166e2cd85d8890b21bc24289aa87eb16a423b83f48b23164425b480590ba201214fc259053e22324d9c1f908d920ce0838832928f03e44a3455d81721572499c3151265000601e8000920703fc481498f82c6263a418c0db106125c60ee897092f302cc4bc493f816a24fa4b7c0f912dd269e07e89a68aab0c9c2aa491182022442472c0b311c924b6059892c92470c8449149b181fe037a44cc0ad113126be0898940921b07d44864905866a0bea454c1931209227619588a8910f02b444e48838166221a260c0bf110510f6260843c8b0303dc2c044478982111a4d2c0c1134911a601b846891df0304477485b859e10ba194c32910b526b6258809f048126ae161828e8faf06c40d7806c87eb0ec41424341868210141fa446f88de11cc3eb482583ee20924d4c32b07020c424d3c3c901b603a24d2c07b112a12c405049a38316268c25888549347062c3fa49a1818e0e140c987f4933f12c41c84977821213da2aac10912ed001e017855509ee001c17b499d818a21524cdc485090e0e5a284c1ad120614c4004850893330d341d6499782a223f24cac51711551f9e0fc87e6932703441da4991818a02024c7c92701b6220211fc8350a3a025400480e4847308fc2428238931b030c3fa498b88460fc24c4c5290a2523de06b88f6928b0c7417883771289261e07b88ae930b0f4c07a455d92760ddc2ae48a5905e24f22adc301114a156a4c1c353130301c44c04971843a25c24c0c0ad010d25fe1f4841e92fb06dc0e3497b805e0c7440a41218242021a494c32d00d9239603c89288d532394354497982d224a2385c1990e1525de26283de86170cac1c1830a92eb0e240c3889492e7205429b81ac92e311140e4496f829e06b22d2c32d022616924b6c33b12d125ae29981ac92d3044c0184967822a250a4b2c0d701ee0f0c453496386ba0eb24b0c51701bd257e05c8351010d257605c8353127b01cc043456581fe056c4a3455d8aca158c2ae882f127a0c5c180495b87d21882418c0f9029e20c4073495983f601b24abc113018606ca4aac113036523de07b88f692a705dc438495182fa06ca4a7c071015a02524a6c11301a205340d948f781be144c28e88f692970dd41d14949865a0c2a4a3c0d7120525161e58300927f20bc29c893e928707ec13f4941866e0f9249fc35505ee24f60068086916b00f445a493b862e0ddc1d1492f831e24ba49cc355010d24de19b80d1075924d62b285630a2e20bc45180e0926700f4178885691c7056c471408383be00b408280bd010524c607f88aa925f0f3c48f492d86f6057c04a492b843a024a494c3790129249e0b1888489f300ac27c49258056040c19184f892470bc422283029243064442a491f821e21c2018c031019201b248ec0d304ad246e19b83b492330c54178830105ee14e42ad48f3871e0cfc1c688bf096223ca2cac4290b29245e11282310911245606c83949227063c438491181b20974070490f80ce01a4225846a921b0cd42364833835a20cc1ee490b821e0f3c07a41e1805a03f401c832703c1242606c883d8206037c41e83dc920f0e24185490587121fd2000c55f102a00041804903835a1fcc06f490186520e2442d47e781a61f9a47fc02f063e205247ec07901252246057889091f7096c08080e091f303dc47bc0d701c923d606088f380f60282478c073010923be03d80a491db148c07348eb80c6018413f48e980d201ac13f48e781ce20fc1ee4121824206b2472c45908b61a92471c0f901cd1c2e1c288948e0b0cc4066835d07691be606683ac8def105c30e4681883a1a02233c06900ce119a2eec0d3076510be256842f09d1176624d84bf100911a601c84690dd907a60f483dc88d300f4383803b0df211a4225871304ce06fc37f86f70bba1c2c1de85d90e0911a601d86f9007a1c1c13386ff11c60f4438581bf08d21bdc2ee871291c71bfc01d86f9007a1c1c2248705037e1bdc23487130bb310fc47185d888d307bc19784688bbb13142ee88e384ba1baa470c1eb03f2114246fc0c310a92376020803f0351236e09588d9852a121c1fc48d786820fc23fbc1f30385167608580f4899f133c3fb859c91ab11842634591899215e42c84807891e201a446c1ff0509166e44685ba8afb118422084c90afa166a469c11311a303440d948cf854213622abc21d038d14462a9851088ff12ac11d4373821e0f4407a436d88fa120c1b6436b86e611fc1b54293840e0a4a1cac31505e2037c2ab82f6871f0e3c1ca48cd80ce0f92465c2cf09cd23263c1837d0df9231e06983b4918b03341d948c3859a0942460c403024a0fca45fc47d09060dba2abc5570a3522f608983e49177040c45548b9896a1f1a45bc06b00c60eca45ac31b09ed22ce25581d1089d22c61ab83630911223e060888e915f035c06f48ad90ee037a455c0d901bd22a61c083d30615229e2c0851f114b145406f48a38012021a44cc07111312286417850a913f038443c80e6913b01c404b48819102143244cc0951132142a44dc0db023a039c290852c913320bc0434897823a14a427f489580f6030405147d7900a1f5c1424893819e1fa2448c15701f2221406d850d0a42039a447c07b011d22362bc84c887db)) (q (ReplayFast.packedGroup 6 0x24c2252c353011112860bf81b2893302f40d6449581f6263a249c22d04a111e625b858f042911be0c287e8880b053447b433d867a1ada1f6c5af09910fae0f781d28727042c1c942c982160b221c9c0cf05910dfe2c185b6867b20ec35042d78932127434742c9830206ca160c009136107b619b83b2814b07b40524273866e209a122c49709b10826124878883db016c42582c1100207b413f4207848a092c2ea40a590960b0440081ed04e603cc09188e911d6163414a82070fae0824052819e85870edc1f642b98e120df43dc42b78f821ef41bc8710856b128426d41fd872607f44e342ab891a126c25f82ab056a0b5416b8590856b0aac246849b097e17642cd858b0b790aae246857b09b1081e079842b0582081c4e289b4843f19b410f82ab056a189c358841d0d021a1a15ac21f05561ac4349841b0c4d0aae336840911b60b04336421f8cda0b0c3368409043d0a9603884ba853f0d4c1bd889885130b9416f879a849f0114494421f825223620ffc10d122507f6195830e8233046434e81ff080a1acc0fe866f0aa2045c32186a7049e0a220ffc6b303fa19bc33d84950cca233c2d483b103fe046434e82cf043d093e08c869d03fa19bc15982b5056218a435a86730ca9046608c86b284470ac43be4201891e13c208cc1ff101a07fc08c862910b61a240fe866f053a0ac411184d509b216c42d484790401046632181fd0cde0acc08c82890d4d088e24b864283ff1ab435a81fd0cde123424d864303fe0a8c15a84dc844316d40e9421f8c520acc14f8642842b123426c4207840e0a520fec2ab10ea085416086b30caa087c35a84a309a2088c32181fd042a0aac15b84970ea21b1c19e866508120dfc46d85b10d3a0fac23d421f842a26f434e84d30592195410f8643048a07f415b8665044209d4475885b049e1a2436082e90a9e196c24786ac8443085416486550c8609140fe82b710b61a2413584a5038a08842a084ed06fe1aca111c2150556094a10fc643054a199210ac2ab10ea08540d586430caa0adc249421588de1acc33286430552125c15588750caa09140fe8629056e0dfc2d885b30a7e150c277821505d209d412e821f0d6a128c15c815f0445087e161826b038a087c0a8871a8927124c359446f8c860aac43a8655048a09443ac42ab855604a434e42ab856e190c15586b508de1ab412588c30ef911be15582c30d6910ee39f81570e010aae1558415024618a2155c6650c861acc24b82b705560ae219ec6430d66125c15b82970573217426b84e109be208434484a309861aac32a88110d290ade15b865510ea048c31482bb08de1ad215bc6430cca0adc31482b90d6a26f434e885b0d120cf426986b306fe16c421d86a688df0adc40643f5856a11bc4e183f509b1203616686548c07092c301428985460a2441185b6892711c44068818887710ec249443f8f0210fc3b646bd82f226322d7c85309b115ee24d84bf0b6216bc2d4857b0af21f2c25b84c905b617622c5c57b0d79124e249858a8b1312fc2c4887f11a918ce25f885e899f1ffc27044a7938a0c24253887d01e20d0a23bc4e109be11dc44542018402196a22bc4570c65109e24884ce859f0b3c213812513551af617084b68477116c22b86bc84070cb418741cd839a080c11d49d790ee261a4eac0dd12b301fc0964339867225624e9c71102ae1d1a26dc4bf09b52746089806d065a0cdc1c7436d87720db24e7c07101251e4616f879090c3081443049cd81ae13e24dec2c9137925e603c8978939703fc27c49c9866e0eb24e3c09f0fc9227e06b889e91cf03f4473437189060dc237bc4030ded271618483d8895712ac22749c388de20124e0c47d117e0dc419883b2937f07bc11c49bd884e236a2c4c4bf0b1126ee243823c8cb70cf432d44ad89ca139c256843293730734135498b8942107426d461f881a187a351c4610d451f8e0a3814b00fa04b23edc0c301451986330865e8847108c2d646f7824a10922a4c2b50a91138e4c5848309c513163d187a9098a1e3a330c66307361982212c42507e51a461f8813907f11a0609487da8ce7109c2d641a78262069a338c2cb0fc5199e20d86908c83122c32082450ca51976333865d054e19c2325c64b08361bda325c6810c3d168e2d186730572192a3f9c7f31372107420a868293731a84209868c8ccf0a7414c8666936f1c040af875c90f721ec33382a50c8921ee15382a90c750dbe09c813506dd1fce31686210822187232cc7670f2a0b9c3c445a3856a0ac432c42cf884e0b3a216c42d09cd138e21184e289d31e9c38081710e7d0d060928340859f0b3c274448b8496092431b442f81ae03dc24542d185a210ba176c5a305d906f613c81bc897b12bc21684bc837b0a940de46bf895e12f616884e888f30ec423c84bd05090a4609582908cb7129423d464988aa22ca30ac043008a114a25dc8430129048603980b50241122e43d80e488830364070438d8fe606b2130c4b1071906f624781bd08c2122c22084bb04c1182e011812c8afb185414d860a86cf118435f435986b20d9c244448b891615f21b4c47d09060da22d1c4ef0b45158615f885080a7014c2b083a28c73196c31c8648936b200442581ed03a526ae24183f888ff074423f465b8496091432d4639849218e2403c01f014515761a9855c8b57) (ReplayFast.packedGroup 6 0x1de2266c1810b390a9e1538279099a136221ec31706ee10f22e1c9d70109170608084f886ab0d542e086e5069e1b822e0c35106a61ed21aac7b30dc60d543df45bf8dfa0de43c145bd856e0dec1bb8706841f1bac1bc872a841b077c0f1876c80070c7400141d183a2083410744958e4a1bac38e84950e310a8e19883b4848b0a8c12243398222034419c4015807e0052270c32309c116ee00d80ef01410c0e1bc89790a220c0a2d9c0c3030e241c1c488068b63033419889628a0f154c28343f581ba223212cc25905320fd2209c6250d0a104c34c45af818a01b22d0c5a10c5a1a5c20786a08b4f010c0f7806c8b43168433386208b43105430f459f8ca60e6c327459b8e9a1d4c25a87548a03102c280448984660844244434b86920d2c013459982661d622c8c06910c5163e039811a8b13035c47d45838072269c18c881e8afb030c454454381fa0c642a1428585420a122bcc0db02c604722bbc15901d5151e056884308d514fe05a8902894f03ac1eac7df129d03c6436858703de073c18484a90c2a129c1ea89c501e2043c1a18015072d09ce06d81650235005600a827289e700543eb424f802a093a253c015094d13ae00a89d089bf005441244db802a1f9a1a1c0150685135600a87f0899f00543f64027802a009a036c01500d9017e1aa805e841f1b7c107876e842b133c10a4221859a0882263c59f02de057439c44c381f6039202cc32300b10b0605a82c0897b00f426d446f818611ba25cc0d911f50b0e06382c2895b0c542c7447f818a16420ebc1d712f911ce057899688d702b44e7445982f2237a223c483138100ce0178932800f24b441b82d080070d440038503010e000c0068032887b05c407b80d707960bdc47642a98afa0a741548604885310a43af876902ea1bd2214c4290f5e0574388442982c2057c38144278eba0b743c7428589da1f5412c88cf08e60a121fac4c307e90e5606b80f70729108e0cd80f4882f02bc28a853305a1104608381ac8717164c1c58990881b031c1d94339802a0ce21f6c3cb10610ede01484f2861b02bc2c142fd815e14fa17bc50f0abe0254006830085a3057c0d642cb805202b427542c38706028a15ac27901c509b6256843484bb0194031846a842702d449e4207840e1d7c16d875a840f0b9c3c841fd863e0bda02ec133026203740bb84d711be01fc061856101461f74096405b81fa039a02cc103078e05c41ee883f0b0100ce0178351063a215a00ac0150066016200ac059002a081c2e640598bae005402c805d04aa016c13f811904f21de20e8c77b0db6084c3b641c584f21e62019c2490065017e1a9877e806b09743914033802a174200cc205057e11fa00bc03909bd005601985df003217b42f78119002e179402f85f10c9200542fb84bf0069017e00a85f7097e116401ac035056a262c20b86f70b8900d601a85bb0b7215e427684c70aee0f6c1fd83c0803317bc08c801507ce00641ed805f082216242f9405f80b6017c2f7811900320f941ed8015097e07f426385a10b32151c3e581c5102217c20e2c01510422024223843d0812105415782fd038a07442e241fd88aa116443685f08033005402d8059006a017402f83c107f607f42f285f70b4e0b0c2d485e90f9620442f88019104107f625c85f6806700cc08c85ef08c217ca019c1190066017402f846d0ee21ccc00a84bf04da18042fe849103fa176a136c01500b6016401a805d00be09b42ff840707820f6c1f2859b0b1109b6155801483fb097c12e83ec802f100c02d803500be0f043ee83e4802b17e400a801705a2171200bc0170bee005402d803500be171425e86bf07ca10241e083fb0bd217b42f285ef076e109a00bc035002e100c1e0401780b6017c21183e4802b053402d80590366053400a85ad029a0ab44054015895e016c02c8017002a00d402f8205058e07f41e0886912160f9421480a3047a206c13641fd858e219a0e8c09f133626b2092c071015a13544e74019824a01b4206830d0b36027c00c84090596074418781fd071e0cfc1da42cb813e0b2c00c8409135a08e424381fd136622ca2cdc40d059603cc13f826c861b0494036859b082204940368019081a0b2c2d780f304da1ff41868943116516be2cd812500da179420bc4170bd1166e092859b00d9104620885ec899b214c266441188221792206c12500da1714206812500da10242d688390bf210742f2440d824a01b42f6812500da10342cdc4090b5a17e2206c4150b89049620485ad0bf610242cd85af0b620b2c46e85b30bc2103409285e28b67105c2f545b18b62170420b85be8b63106c20e85e08b5f0114020840907b1166e0228043007e010420484b10fca0d144cd824105960f642cd841b082a179a2cdc5c1081a170a1d7c0c706560e0c1d7458d82d223f2025c04b009e16322c8c197045a02822c6c58d01cd163e17883008b1b148c2af8300858320bc28a82c08b1721dc49e458381b20544481457b8fbe23e225dc0c5097513ce45284f28aa305340d642c18582021a005c00b038d150e1e483dc8a830c8c1d1882b07b914fe0a88843132d13c603d807f029113be07b889e89c3036c47344df81ee273226ec3e90796226a26dc31912ed135e085895289ab228404244d3816a20c2268c3750601132628a8986897708b449044b78a2a))) (q (q (ReplayFast.packedGroup 6 0x81e34286b30bae0f3c2f541a58dde0ff41f083e3029a0694347814d040e177c0cb85d70e720b9c39e41a58dde0ff40a681a5058a1a3a1fec125027604941f085d90dde23141a68705084a0e0c04f83fc884b04941f085d90dde1c14462842b069a0d5c0d083d1138e0ff624587590d6a1b4a155c119067a0aac33e42db81e60682092c6f107c20f8c3778425029a17f44c981b10b9204940c2817f085a10d432786a7096a0b6c1248119067a0ff4155809f108d0496079812484df0d4c36d41258dde0f8c1f086f10bfa06c42e48993029a0f0c0928375138a0f5423186f2824b0f8c1f081250de6169c13742c5855a0b1424546f38d0a178c2eb87428b93264c0a6842b079e06240c381250d4e172421a806d091626fc2f145fd8bfa1ab236bc2c5055917f6378814d0bfa1b5c1d0817f09161a9a1d0c5fd0dae0dd41a6814d09160e8236bc6d70559049638687890dca082410b81248de31bbc0a241a5833e0f3c0d246ef82460ab21eac6e50e5e1c343a283d50b011bb63c588c907411bae0ca85f08dc706342f8c2070be113be39d84ef0e450e561ca87808dc3031c0f6457988560e3a223c0790af10a963bc8759020a111c36d86fd054a1d6236cc8990e251b4e3a687230f0624543c0468f8f0a1d343ac872301b202f4481462b8ed21e5c3c587b70f7a02ec315449f888e127a16dc7950f120b6c3d645e38d0a166c34785e311560d4c2c5c0b90b151ace3e088b90f1510d6359872c87ef10d421c834507ed12c625889bb133d172602182390b921a9a1b4c3bd06d2114a35bc0ff0a8d070e0f881c286970d2c1fb408586360212244c457091117f606881ec8b3f19ec2cd85fd0b3e12d435b45978676165a2dec15f02b61bb2066c0cd03d90ae60648954856f16f415c82b68da304d417046cf816602fc37e46cd877a0eec1b846cb816a021a092c24b02491b2639c876902e21bd2363c6fd0f1605d43be44898f3220a43c6408189120202360c13905c11afe05b80b90f091ae600b85c10e7917ce1ad814a888f111c2f946b782aa054438746b581fe0414392436d80c622dc1b6436b866e0daa2fdc48b0c521e3221dc43b0eb91306260867b0d0a17ec4a386a08bd717ac3a446b391ee1d0a356c3bd06d517862f0876a8d5718a43b546578e7605643be46518daa1d9c1a987648bf719ec2f08655096a17ea326c235109d0ff632b865107fa193224fc24b093d1a9e39d86a391ee1c8a2fdc5fb0ec9178e07b81010e791116222878c888f02ec2f1436d86da111a350c7490d3b1cec2f5c4b50e8511163b984450f050dc623e8370898313042f546998a56047234ac7090ea6058c3a142e3845a164a170c2e105c50b9633d859b029e0b942e184b50e911a3e36d86e9096a1b8a344c6290e911a163918733096a1cb2340c61d0bd9194e3df8789096a1f122fec67b0b360544384459f8b36054437e41578bfa194c37781570e6910fe21f878c84131efc104859e8ca705440a786ec8bbf1c8417387248b87194c3a6449f8b86177c173849e8cf71fac3ac408f80fa023a33cc2c112d5187630b839b0c39095611382548c63044c4a8460b90de182a317c06b119918ae08280328bf307e42d742478bf2091a188c32d06210b5e24d82d687230d0c1c843e5821e23a407983e485eb0bd40134367855a051a11dc23b06ce1ae230fc01d0c551806300862e848f187c12387148c0302ec300462f8c0202fc05b86d28c3700ac01680290d99182e00f860a88af115c318845b0c5d118630b861b0c41115e23084568c570084096461b87fa18aa1cfc39f0c2d186612586088c1b0f2c06d804a8c07092430146078c0e186430d860d091e0a9a339c24104e1130605d84c08bd717ac260466f81b2240a2f5c0bf0bd5199e1258249024917e607f85f8848f03ec38f408580e200a427b84af0a06091c04244af859620d444342c781b6130a120c04303d601b2102c28b0559032e12880cb055a12bc0f58205058e0902250c0c302161282332c6fd0e9a058c39d465b929e221436746558eb21bf40ab873a8ca71d640a7873a898f131c381875f02ae1d02327c73111ee1d1a324c79305ba1eaa321c07f032204b2314c5f70231189610e81248c3f040407f80f70e6d177e37a86d500e2177a2d7c03f0b5d1856021806c85c71d643bd82e30ef118163c583c70e7513760b384dc87431bf444c86da873b0e841ce86788c03180405a80bd0db1180636880b90ead17fe1a187e48be717cc37880ad0da112562eb873a841f083c24a45fd8e961bd40b187388bf71c240ab87428bf3041407c87168983220c26086fa8bef116c35145f3816a02bc36545c38e461cec36d85c300e21bf223cc48d08f117c63bc875905ba1df22f7c6fd061b1d64391830d0e99177e36a87210b861ce22e5c24b0b95127e392873d0dba177c37f42e184860b82172c7530eca053c3a142e1893e0b94170875a8bdb1e4c17387648b3f167c32645eb81621bca0e3c1b5038d17a605b80168bcf0f2441e45e58326256216fc2df0f61178e05880b70d9103a606b80e8871b03fc1c680e28bc31d240ab87128bbf01c42e145db8e66175c3a445c9849609242e442a3818e0a8a2ecc0cd0769175e4b283e48bab160443c89868ba30cb41e885cd821e0f922e2c34f122914461bc88e50a2212b22cec77503b2) (ReplayFast.packedGroup 6 0x4ec12081250bb61144314419f848e067a0e2c035038a098410a85ad04a109864078593047721141564215806a071411783e31036021410a826102320814214861d04761e4a130c03507c6206c04283bb07e604643f987c106aa1e5a10ac035038a08bc1f1881b010a0a5c20081190fe61e5c11d8429042a094211dc2790c1d0716465808504761bbc0a6803504860a5c1ed81c5035609840bf84350736198408c8355097e0bb42654261806a03cc0d482478dae09420e2c2db006a0f8c1f080c5048217e440d8035038a1f8412841c587a2065c22886ab0c92198431481c5023108ee37784070dee021401a8297047604ec356423b87c60f84121811905b603142fc85af048208ec255844f11de0db211dc2d70bee1f143aa84790f8e0fa434f42318462164a10ac5ad055e08b404683d1056e1a3410a868a845f044c2c241eb886e1fcc3b487110dce1adc39841a7845e089c22940d3890611f41b74085834e234c01a83370bba07ac12380d30476021426383e30482161c126423b806a0cdc2ee88c7034e234c0f5824704760e0c1ec423b867e00d4263823b07c609362cb849484770c242548396834f00d419b85dd03d6091c21581a7013f027c12841a7834e06a20f7c7490ed613bc3aa41eb806a119401a83370bba034c0f58587048e07bc46985970926172424a41ef806a0cdc2ee80d303d6161c1578243052e05340f781ab0982176c11d848d05d6153427684d883df00d419b85dd0856034c0f5858706ea231c1a68597092605340d081350c5207ba123c035066e091c069810f0482010426f826a848f0f441e78035066e231c2ee833f04a208b43f2423d862e0c0a104c34304c100d61dd8034840f160417b852283df1b6437440e78a6214cc28e882f1146039a0d2c841071d023604686c8824b22fc236846303de114a046c5bd13a5022e1e683e307c2125422683bd06e102161c286e0806b00d41e785d1010a022c0d2808d111e0e3a046c035024a06942e8813b011a04d444a85ef08c61f24245408d834a04d404641a5811600d41e780850ba2069411e8131040e0f84092846d08c6018c3e484b50fea08241378460847b0694092814512aa018c43541a5811600d41e78085024a0a5c32986b3011a04c433d8119040e06942ca833d08c2126c25f884902c21234402420782520ab20d2c653079e1acc08c87f308ea139c209826508b609343e1408d810a00d41e786b30ca6174409283f30b360fa40468957071e0adc341408d8b360fa42528620811700d4087808507c21744356813b011602342d3836908c5022e1e788d7024a04d4046808b074223cc0514085898200d42e883cf040e0eac48d80c7015616541ba83370bb2069409288d3008223ac12380dd010a10a414582d30c3e17fa042c46908c20a943b386e50f8a1c343dd86b503ca0212103c337024a234c103813506ae23141b183670982218443685fa840f130401a810f024a234c103826504fe099c45b85870c521dac16f878c840f00d40878337024a17441e78247069a234c02083c3047a0a341ba83a910da01b40ea83bd040e0ab43158629051605843d8428d91a61b84137c2ad051610a211ec035024a17441e7824711a608f44368488847b0d3437086ed055a0a2c14686cd047a180a123c8d3028900d609282c507660b9416281250aee0cec1f18967006a04d4123888f02ad091e12387450bae1cba123c4610d1e1f74340403592ce051432c83c307b604944b3803508aa091c1268651054e1d62126c3db023209341aa87dd0b2a0aac173826e86ab09e4330424d8dba1de41a982a6848f1d0c3b28159040a1eaa01ac2470c021154303865106aa243430d80350bda0e7c12685c712e50a9e25981190cfa0a9c32f4577858a0f0c3508685093f261c289851d01d10b96162812505ca0ece09d89570226255409883e100c623ac43586530de6178c34a42e5858a049417286ad026a023404584b50146055c30c85ee85cb0b1435083e107c61ab409a82e50bae1a12162c125066e234c1d983ab0bb2246c03180c70ff60b143ee849f08c10ece2608577026a04941f183b3066e21b424a85c9134200541c1859f03aa1d8c39c876b0daa1d64390831b0bd1172631485e0892b115c2ed43b387c615dc09a833707661b844758495093f127c32a4495893e1254391459f8d1218a40ad87c68aef0cdc09283c3028a0d5c462836306ea15dc43083668aef23d4245874d0eb21cec44886fc896b21ac25a846289df224438944c188c621ac45b84b583de161a252c67b0b360b940aa83cf0d650b4605782d0800702e40014007817a001a10ac49b0429095605c84a483d707ac12a442d81f215da165c037059510960c589d487fb064432640e981ee03a21dbc0b5076d0e6e346839b0cfd05b63be874d02da1e2a1f2c6250ef90b163b3874510b20b121d0c6530d66166c2cf895a806b1db427780350ef1081e3b189190ec1049609283e1040e04540a683a107ca250c34285d70d3a176a1d0c6e1070610ac1f283d8840f049408a814d07c20ff409883e512860e8434285d7040e19c4245873a840f0f840a68409040e1a9a1d0c3fd02760f841d0899287fb04941fe811507ca250c26043fd87c2049437888c5026a10ac1f281a0858b1b943c486670e1906963ee88d707550496092813b0349)) (q (ReplayFast.packedGroup 6 0x1812044c72300ef007447b4075817a02bc3c280150df901963bd825f033e1db200ec14d035600742e186550e76056c3c589a10f0a019403f82b500721c8c06b89cb003a1cec39180d7011e1b6c05081ab0caa056c3c585c313421e14032814d00fe0ad432b86c50d8601d43c481390ef6028c3c689b10a32146c03b8569069a0d443c081a507721e0c2a1878680ef14142b3808907460e9c043820b093a01dc10040a383ba098c3b94075803a1cec39180d7011e1b6c0508275035619540ad878b0b8626843c28065029a01fc15a81590d8a1b0c1fd814b052e0ba42a78353058226c42b1851907460e9c282849d04aa021c2478074811f007439d815b0f1606ac32a86570b86053406089a511ea22a411987230f06023c1a68359072902860d5801d0b860b8405081350db5028600e873b02b61e2c0d58655029a170c17086570e46035c09c87890ef226843c2806500fe0ad401c82a706a6272c0dd827707fa24d44a5406586460c5c18e87870f061e041c483cd065100760a68211003a1e2c0af815502c21bf43a6877d004f037413281ab05c20a2c09c86430c160fc441c83c10802200c03282fa803b08443c3801d07860f4c3c187230056028418c803d054e009c0f440a1817a02d405787850db61c2c37e4027804e1de40dd81bf0419009e08682670ee607744a1878c803b02a40a680f500d200743c2802700c30e14206402784221e1c00e87850082053405480f5021a1c8c23486fd015e05743be82690376009a020c31f06321e043c182f31139009e3bc802b054e007e40a8519048e20b200ec14d015203d408682110f0e0a9c0d58323003a007c01384690dfa05440ae874d0efa09a40dd80c6804f02f408687230056018415381ab0142028c1c4802704d217c2013c783007a1f2410b878706461dcc0dd84f50a7a07242338444803b053405480f500c2010400e877d02a605743a686fd00fe268c42a81cd004d00761088787064602f40a680a901ea04343bc8723005601840338041054e06ac1348773037600ec27a88150a7a146400e86fd02a21d34063c6d1017a1c8c01584f70a0606ac36d89830d821e2200ec723018e007403f874d122207043b640c78142009c10b81c6815308443c3814d054e006c06e874d02a2054c37e877d056a02a41c283890f0a1e0c191803d04ca1de439180d5004213e40ea81c1041902a606e874d02a21bf439180d5003608443c3814d014602a4063878506460b4c1e1883c8423053415582af04221df43bc892f12160f3c3a6801b01aa09a40a887230ee606ec37e803b056a0b1405482d3859a10e2162c38507121e143c183170b810ad605580bd01460e143c2421185561df4157810f029a1e2c0af81550dfa1d3406e887106e6084444a88f5026e1f7415f895884231e0c1e1878b02be1bf40aa874d00fe05340d586db05c20a2c09681390d221e24108855d0f090abe15582650ef90aae0a981610e9a24bc3c542a781fe1c8a152c2e104ca034a0fcc1ab03f2045c186429d8a620f7402781ac85371324299400b906a13ec005809284e70a0c139415782ae163a01bc037016a00a44b9416f82de15ec495421580820f5a095c12b04290a562da819b08e90a46191831d0f0e0ef43c0428d81fa035c453428992921e7a137c0c70fe9098618c8832818b0d241fc4085818a021212ec29d0a91093607e8582848f03fc15a4245870a0eaa0ddc1bb0b39029e1c280a6848303443f7423b86c21be2118c0bd12f508be3c287830dfa1e04288874c845b112c1f5422786a21502112c10902021c9a0d3c1a7089609720f7c43103dd08564098290841f009418742098f461cfc1e387a6840b109c3cd41ef8a021e9a0f5c037095d071608c86290d5106ee0ed81e30ee506a60f180b10b81069e197890f0b4d06961798904833f07cc0e04157853623c2092c2c3003e0c2a070c10301c1034e144877b05b21df2067c64b0d2e18b420c868c8197097c217407580ee01d423d408b892e022a04fc4ed048902761fb83f2811b0ccc1b5408b892218f2042c803122d00d601a80cb019e0f341f083e3010a00fc06283870b5e09040f88251044a02741568845024e06ec1de82f4810b032c0678421079a0f3c0468035013e08bc1ba80850786131c06981350272022c23083d481a709444cf8487052a0ab2067c0cb011a00d404f822f010a0f841f180cf007e03142d7824103e2034c03f899d044a0ab409381bb04120c1c01340d3806a08bc067823b04a200d2067c3e307c200d41c7842907a20c24126408d806a027c11780cb06ea0f0c04683cf079a094411681a70b2e08140ab80ce811b00d404f822f01960dd404283c304a208b4113838f0b0e0f442cb8205011a033e22b81ee813f032c01a809f019610ac042857907a2033c0d281310351033e12380348197021401a81c5019e032c01f82e30fa6203c11884e5003a006c21b84030695032e01a8085038a033c11783cf07c60f84065813504a20ab410b828b025215d426381ea811704e401a8135045e0f341e783e1010a034c092808b089a1722065c22f02ae032c30e87430bae1cb2065c22f102e101c21b80cb0289033e1e783e3006a206c1f080cf018a067433940cf8dde05341e683cf07c600d440d83e1019e10d41ce811906aa083c47b873c819f0534203819f019e) (ReplayFast.packedGroup 6 0x1b8c3a64121812e1d6401d8105069a09d40ea80a9012e1d640a68121035a1b6c2988537106a159c06587810e0a1e14472893b0dfa06643c540cb807a00bc18a89728153025c3ac80af00a71bf4025c1970be100ce0198789069a1e0c01d814d0e7603ec029875901461d3406d80cb0f160f2c26e812107da003436d80bd00961e141ba80a88197053401d82750eb2028c3a680cb0dfa06742f840cb8e7602bc418873b01b600f40ea80e70a261c8c41a86b905fe2212051c73b007609d405186eb0f15028e3ac803b01f609d405186fd032217c2051c2d105361c8a029c03b0e7603ec3c1814d00a61bf4051874d02fa1e2c1e5837d01d6148c287894f0219028e02986fd0e7600cc3c4834d0f0600ec0a680db00f201c40c4877d0986147c417852b130209cc0d186da80e31bf403c803b0e7603ec0f4405380761cec07d80330f120d343c1814d030e06140bc878b0e9a0f2c06d80eb0a3e149c295854b00a61e1403886db0e0a1e0448a872280e31d3403980a280a705340a2897e80671e0c01e803b03aa053403886db005200cc3ac80970e7603ec06587850d7e0c5c40a80530a460b1c3a640cb807600cc3ac80970e7601c436d834d0f0605341ad8781062a0bc4029874d01b6130c426851e80a700ec04b873b01f607540a6817902fa1bf43c580ad05960df411f403380e21b6c1a687830076075408280b500a61e141ad80330f01014e05a80290f0600f418b83b70e9a014c3c185bf06ee05ba038c34d0f0600ec1b083650f0a1e0403880cb0eb101c63c182f10076053404b873b01f6051403886cf030e05e43c5860d0e9905163c185bf06ee061c3c540cb820a02f4038c1d5006500ee0a6877901961d64038820d0f0a02f40fd814503e61db4016806300d6019c26a8773007607540db420d80e201ac462877903e607ec0388705087e1e040a2878d00c601ac03384d50ee60dd41da834d041a1e0c17882f9124508363bc81fb00e207cc0358063029a032c3ac81450eda00b403384d50ee600ec0ea83830dfa02bc0dbc2a712e505163c68325064202263c287050f0101c63bc80cb0eb21b6c05a81f30eda00b4031806b00ce13543b9803b03f61e340ea814d041a1e1c0db83210f0201c41dc814480e301c40658759031a022439d41b7829a07543bc806300d6019c26a8773007607cc3b6802d01961d6436d80b500e206dc4b940178e76005c39141b78eb203e4132873a80e3032c3ac86db016a07cc3b6802d00c601ac03384d50ee606dc01d81fb0f1a07540a6877d00e21bf4105873b041a1e1c11982a7042108ce192832106361e143c0878307060bcc1e88948842302d43b9803b12e50836083832712e5082e0a686a284030f1c3a6816f83261e2a038c0b50ee601c4495850d0a76155a065c06300d6019c26a877303e605340658179025e05ec09886fd0db607441f240cb82ee025c39d806300d6019c26a8773029a1d34065813b027e1c8c36d878901ee01cc0b7878b07d204742968521111105be04b873b030e062437e877d015a05ba065c0970e7607cc3b6814d0ef6032c39141e989ba1e2a0bbc0970e76035c391416d8e460c4c19b833106561e1c3c0878302060bc41be83c50ab5028e3a6878b02da0fa408e40978e4600ac08584a108d21bf404b81810592234405580c904ca1e1436d87790202028c3a681330f1209a44c181bb0a060a4427b40a38216128404b8181059223443c286fd01921b6c03880a30a06260c4af8789077e1e02051c723012e09943bc81011329025e25086fd0efa1c8c048809702ee060c3c584e701461dec16a877904ce08e412985a281471d3403c80d9029a06c409d813f0db61e24056829f07d21e1408e852d0a5e145c28785051176196c4c0878706ea0d344e4409781221df4391810b0366234405580c90f0a1b6c03880970e9a03640b481e90ef604fc3c48353053e028c44c878b07ce16fc1e9826c83d305a414182d502361de429782670a1e24ac3b9409780e202443be810b01ba04cc09887890ef6260c16a84ff0ef220d41338773043a24ac04b86c7130a16fa0e6c21d0ee6099c2f840658e9a03643bd86db039a145c22084b90ef20aa41498064839b140c2968156838f065c06941c1803a240a0d2c13f0ef5068e09d877a834304cc3c4415f915a260a086c12f0db501fe03f80f9003a035c48188af016a144c36d851d026a16041e580d30f06064416140e7930e1c8a063c5650e4502a60d181a111de08cc11b88b081471afc0398353112e021a013c3810651001e3c3801d0f16001c39d83c7051a1c8a003c72301ba06ac04780070dfa009c05186db11ea225409a885110721f8a051c01d0f121e1c00386fd0782041c05a8679069a0d4c1518784800f0f043c3878b020e007405782d1120614c40048835000e02543c2837506fa0cc42d887830db60bcc33c834d10c9028639d83c70519023e091808f026a19743bd408f8f0e041c00e86db016a06b42988533106a20bc04780a30f16028437e894f13020dd41a683aa81471b6c0478787020e00743c480b5035a14cc41785310a3a20d40c789a1032a1cec37e877d00e2253c49c8375085a1e041e183c906521e0a050c5350ade062c39d8543078e1e0c073834d075d023e3c38107003a1e2405a81ad0a6620bc3c28323130620cc37e81930316)))) (q (q (q (ReplayFast.packedGroup 6 0x4c3ac80370e7603e401686fd029a009410080ea802b00dc39d802d0dfa005c0a6803f0f0a005408a872311f200dc39d872301ae1de400987590a3e147428a853111f61dec02180b50db604d4022c9310e99010e01b873b005a1bf4009875905ba25bc3be81910e9900fe01b873b0e46035c0098759017a053448140378e4600b437e81970efa004c3ac8037017a02d43c286db0e0a00fc16c877b02820f0201fc0130eb2005c0878074806f00dc009875901fe154201bc0130eb200b437e818b0e9a12dc299402d80261d64016874d006e063439d81950f1602bc06340378e4600dc2988835005a1d34105873b00261d640a680d3026a1b6c021846a806f004c3ac80ff005a1d34105873b031e0b443c5402d805a01e40098759029a1c8c07f80d9007e1cec01b8513082e14a43c5811b0336088a021c013039a1df201fc72300261d6401f84b70a3d00fe0098759029a009201dc50d0a2e24c201bc013006e1d62016c0130eb211cc2868517006d009607c88888027053404b873b0026143429088f90e45004e0a680970e7600ec3c5818702fa1d340c4877d007e004c3b980250f0e1bf410e807911fa026c05586cf06ea07b43c240258dfa08741e180fd079222243c185250a4614f428788fd009a1b3c0e48785088626a2009c043002e13cc0098217007e025c39d803b0f1605f43a680db030e1bf40a680250f0e03f41e4878306561e14367888111f9009601d878b0312061c00982cd007e0f0c0be874d0dfa01e404b873b01b6053419b832d0f0a1e0c25888e50862142c1f386988027010c01d878b03121df40c386fd02fa1d3400b80530f0e004c0e98443008a0cdc199832d00b1004e0298787008600fc1e180970e7600ec3c5817d0e9a036c0c386fd0072005c0a68025036a06e43b6802d039e080c3c184f300f20cdc19987850f022394178801280b31e0c3c2878105e208f2029c03b0f1605f43a680970e76036c0a680fd00a6148c0724053807e0f0c04b873b07921e0c029878d01fa00ec3c5817d0e9a036c0c481870dfa005c0a6850f00ce016419587850d9e07843b681b900d5016606d8189029a0164035c22101ca147c295843107ce111a033c6fd06ea0e0444286cf0f09016601281cf061d014e197822d0896083a022c01709e500fe01d878b029a025c39d817d0e9a036c01f80530f0d00fe01d878b02fa06243be81870dfa005c0a6811300ce00fc068806d0c2a1dcc11c821d0ba500fe0a6803b0f1605f40c38067002e00fc02284f2807f00ec3c581870f0a1b3c04b873b0dfa05343c18145062e081c391403b812e1cec00b814d00761e1c08980590dfa00fc0618015049e01b43c2878306660f2c3c089450aa6149c02dc5810e45016601d8787012e1cec00b805907961e0c022832d09e50166048805900761e1c0a6805b00cf0cdc199832d045d016e00b84f300b2025c39d874d01b60534022878306fa016c29180ec80b7143c2af894f11ca12b404486da80b31c8c0bc86fd00b21e141bd86cf00761e1c04b873b002e053407b80d7087a1e0c022832d12d21b6c440894e80b305ec3be81790dfa00ec3c38113012e1cec00b80d1066e093c30a806d0f061dcc11c83cb043a0d1c2e7403b80b21d340d7803a80b3025c39d83c7029a036c029c05b00a6147a01dc17b0efa05e437e80970e760f1c1ed8409002e1c8c06b80590f0a03440b6806d0c2a08543b98239043a173a00bc01704161cea00bc01702421d3200bc03b029a005c39d806700d6018e2eb8722802f00ec2e88016807700ec13a878700c61cec03880530a6501c604b8759029a02a420840638f0e014c01d80db029a147c26140538a2a22ec391404b86c20d943c282310f0100de498872280671dec391825b085d005e01d80a30e9a005c3ac80970e76036c01b851f0a5600cc36d804b030e062437e877d00f204ec139877a809705343c180a30e9a005c3ac803b012e1cec06d803700661b6c09e87890a3e14ac3c583e900e206143be813b023e0a0c3bd403380761e0c00b875901461d3404b873b01f600cc3c5805300961e22029c07309b900ce014803b0f06005c3ac80a30e9a025c39d80db006e148c287803303aa05340c386fd015a249c472824d06ea1e1449b87868097028c3a68073005200ec3c180170eb2025c39d80db006e148c28f852b01f6012c05686fd030a1df413981a4809700f40ea81a3102900de04b873b029a130a00bc14d00d6018c0ea803b0f0600cc051874d00a61b6c02580370dfa02d401e80170f1a07d43b681a3016a00a408288150a3224443914017807606ac13a81d5063617c40cb8016806f02d40148105006e032c3c24037862e00da065c03d075a0dd4442850d09ee12f40b7404b80a61b6c05a8029014600ec082874d00661e0c0ea806300d605343c4804b0dfa06dc3c283ad06ea221428688b503f21e32025c0530db6028c3a68073007604143c1804b0e76137416e878b033a1df2025c03b035609d40254053835600ec13a820b0e76014c01d810501461d343c1814d015e06dc3c2870501961e020dbc499106e2392065c03b020a07540a680ca814700ec3c181210e7603ec051873b029a04bc0bc817d0db61bf43c5837d0796129a0d1c31902df0c543c383b90f01048601d8275012e1b8a019c783007609d401980970242) (ReplayFast.packedGroup 6 0xc7c3cf82f30f39017e2c588aa80b70c8c484405980560f7441e856d0ae2001428a881504ee038a02bc15d043a151a02ac245014e0e141af808480a7008c483404b809611c2026c0bd06ee0002025c7ff0c65010e1258042808b042c468404384a2001a020c249000d00b60168338807f00b41c84037805a13aa018c02d006100d6016896c8067136c016c5f500aa015c12b85cb000d00961a283f102661f6200ec9b70f4d00561288639000d004e304860f0232189c0de8622800f001c3ac8097002a0074332873b0e9a05943be846f0ef2059c3c580130e46009436d813b12ea1dec3c185890a2614744d389570f0d009639180070eb2025c39d8015003a1d340b3878b0cca030c0098025027e25543c481b30f0e22ec034851900c214144ae8784804b1c8c0038759012e005400e86650e761d340b2877d08de1de43bd85890a26147407483c3000e1d6404b873b002a00743a681670f161994061801312ae06cc3c38069134e16cc3c1401d800e1d640d080070eb2025c39d8015003a1e2c0b886fd0e46035c0b9877d08de1de422c82350ee603ec0dd8217025e1b6c35e80df0a26146c28e84fb0ae603a40e483c30796103c221878307fe11241c1805e803b00943c4802d000e1d6404b873b002604bc39186db01ee037c28c8505003a1bf40af89810f0a0d342c888d0803b001c3ac80130e4600b400e8783012e1cec4ab87870632179a016c00702ee1d6200ec0070eb200940bb801c804b001c2cc401d800e1d640868789000e1d642be86fd0e46001c3ac80970e7603dc06f815f0a321e1428280d106560e044cc8980802b001c3ac80970e7600543c380fd02ee1c8c016878b00660f243c180350f1200dc3a6812f0afa1b6c012801c806f001c3ac80970e7600543c380fd02ee1c8c06f85130a5220d401983c90f060f0c016878b002600dc21983e7023a111c03787db0df900d60038759012e1cec00a878700660f243c1802d0f1604cc3a6803f006e00d4285403f800e1d6409e86db02661d3403980970e7600543c38033078600b43c5872302ee03f4009843307ce04744c480de806f0e240334035800e1d6409e86db027e1dec099874d0e4605dc00a87870a2a14ac07082990b1d00ce39180070eb200543c38097051a1cea016c723002a1e1c0038759012e0282012c0070eb2034404b873b07921fbc3c14015800e1d64089801311a200543c480070eb204f436d81330e9a1c8c09f877b004a1de425c85190a0a144c29481770d7e055a012c0070eb200543c4813d027e04cc04b873b00261c8c07b87e90156019200ec78502be1bf200ac0070eb2044c009801511a21e1200ac0070eb2025c39d80150ef200cc1cc80070eb2025c39d813102761d3436d80730d7e0d4c04385030a2e039a00ac0070eb2025c39d8013002a04ec4ab86db0e4605dc37e80f702bd005600980070eb2005430b8353003a1b6a00ac3fb000e1d6400980150292007606487e8802b0fec00387590226025c39d812f011a018a003c0070f0e0eec39180250026007400a874d000e1e1c0d5814b00ee1cec48f80350c4d009600a874d000e1e1c0098025112a04dc391802d0fba247c39d8037134201fc3c54037800e1e1c00a874d0026009409b8895005a1f7448f873b0e4600743c280bd128d00b600a874d00260094391813511ea01f400e802d0f0a02f448180d50ac204b2016c0150e9a004c01281370f1204d406089a5003a034c040836308c1009600387870dfa00b41ba80250f160dec0668784805b1c8c37e80af054e007428440098a6220d404a80091205009600a874d0e46001c3c3892f0e76035c37e80af0381005600982a7007e02f405a80af0f0a1b6c37e88950e0a0e0c3c08723111e1e0c1a68914800f1c8c0038025005a00540694025816a009436d402d803a00b41328036805b00540d582e0802b1c8c08c80150db602d400e802d006f251c39d402d802a1b6c05a8029000e004c153801d0b8e240c33c838d01b21d3409c878906a61e14020883312e60f0c13d83f50ef100560038025003a04d400a4025802602bc37e807b0569005601b874c800f004c00a83c30f160f1c39d83db0356009436d802d0e9a0fd43608006804b1e2c153801d002a0f0c1e28783004a06b429985150e460f6c0228137000d009600980bd015e1e1409286fc802b0f6c00e8015054e06ac00b80250e76010c3a681390549010e39180d9007e013c41e403f803a00de3378722805b1c8c06c801d0a7d009600e805a802f149c28e8569053900563c5801d00261e2400383f312b61d32009c14d00261d6401686fd006e1cec00a8787004a1b6c05a803f0f0a005c3a68193011e1e2c1e38043075e0d6c3c0831f1065010e00a8787006e1cec01686fd002e1d340c9878b078e004c3ac80250db602d40a682610f05005e01686fd007e1e140098759004a1b6c00b882f002a1e1c01b873b04260d341d787830792134a012c025007e1e12012c02d0dfa00941e180150f0e00dc39d83c70f160f243c189010f02005c29c83af06160d3417781fc804b00b437e888f004a149c2b480150f0e004c3ac80370e7603e40a680430e9a13843c287050f020c7c1ee4043804a149c2b48523002a1e1c0098759006e1cec07c8039011e012c02883dc804b00dc39d814d00b5005e28f80150f0e)) (q (ReplayFast.packedGroup 6 0x8c3bd80f1006607143d440298016015c3ae400f87a21e7c1e1800f029a043c010800b0eba00a40d687a50a620ee42ac84ad0f3900461e880110f3d003e005875d00061e9c009800f136d00a60a6802100161d7400187a7035a14c429b883509fa107c1f4874f031a062c3cd870105ee026418d821b0f5200cc3bd40258016000c3d38013019e26dc166857e804300841ba800301e6232c46081ee804702ec05a80af0ef61b7c380888f11de0d5c1b1891680430dd4005800300421e84011801d0025008e005875d00061e9c137874f02aa004a010c00b0eba000c3d3837b0e02004c007c16102aa1e6c3a7826509760b82005c00b0f461ca408180210f420c8c00783c307ba15b441780230e9e04bc02e81330dbe1c044c187a480471e8c39483c300b61e82010c04501e6003a00dc1d90eed003e00784d70e9e000c3d3801302d61284380400f89ae1d3c00580030f4e05fc0c087010f361ca406c87a3020601e40a680df0a2614a400786df015a1ca406c807900361434296858d0562046a00dc7a30e52040c4b0400b801603cc15c800b01e60084011874f0dbe01cc00583d10f3e0f0c00187a706ee006c3ce84ad0a0e257a00dc01b07721e92011c01b02661e9200dc6df07f6052400580f30036004a010c8d30f41006e394800b07a21e7c00187a700ba1c041be81750f36099413483930f1e1ddc00381bb020208640f58011862a0ef43ce400b8216000c26b800b01ea13340bf879b0e521c043a780d90036032400888cb0e9e07bc06289490f3e032403c814d0f4e0d0400789c90a5e1e84287897880371d3c06c870100f2232c0a687a70dbe06c4008840b03de04741a080c50a5e27244a4850f056e253a008c62f006d002e26b874f00061e9c00d8729002203bc00580c30b761f6c16680250b41002e36f80230e0205ac005894f06ea0df4144400b8dbe1c0405680210a1a142c005882f0f1e23c4449819f03a1004607782b8801f04741f4813d0f49002e28b80d50202037a001c0030306042c005878f001e242c39480d5020216943cf803d00221e8418b802b00520ae436f4029817213e2008c3cf1281003e00181830022003c36f80b90069003e0088029001e1e7a014c0030216060c4ba89850e02008c0598070801f00a43ce80030306002c3c7800f027a1d3c39487a30f4a04242e28035808a1e82014c0030306002c3c7800f002204f43a7872901b21e8c014877b1176146c2b4810b006a1e8405985550e021ea419a85f8806b060c02240298e52011c02781a9017e1c043d084f1070a1f6a008c7a300221b7c007874f0e520364005878f021200a43cf803d063213e40f181df0ef6070c3b74029801e1d3c06c80030192002c3c78109021625d4031846909f207540f384cf0f510046005878f0f460424007874f0006042c0c180110f3e0f4c031898500460354394889d0f42017c1a8879d00d600ac27c401180161e3c3d18109063200a401e8011102a1464007874f11561ca2008c00b0055003e005878f0006060c26b892f07860f4c112879f025e1b7c02e81330e0202b402287a50f461e841a980670a81002e133877704ca1e6c0088701001e1d3c0b48079043a000c0c180750126143429d805308d2012436f872901b200d43d4800b0a2622ec4b887a30ba21e7a03ac0b100db224c3bd40358e5200b40fd80350f421e8c059892480a7000c08581dd12861ea2024c21d02d211ac286853b03ae1fdc3b7400f80221c0423480030216135c497812f07a6099c3d187290dbe1e7c3bb81030632003c0ea827e801f02b416584f909f6003c2ab40118942000e008875d00f61e7c00181ff04ca1d3c3cd804900fa1c04029805781fe1ca2029c2fd043a0192024c75d0022000c0ff874f00da09943cd807b0f3e01d43d18107035a14c441a80490e0201e4495806480930e240cc88950285000e03d879f00221d7403a878f020a014c3d1806300fe0e240cc8901024a22543ce87a10dbe015c024800280ff01ec3cf80530f46018c3ae807508d2015a029c75d0f1e041403d879f002201d4087892f0e9e014c0d68531106a01f438082fd110a085c1ba83111292008c1b9842304a60a542d1879a80fb0cb40cc89070046242a029c92f0e9e0cb4008875d029a054448580530e0101ee3ae807d125e1d3c03d878f00fe05340a8815312161c043cd801b08fe0b9c003407f80fa24bc3a7872901b21d7403a890280f701f4497874f0e5203643ae807500f501f63d183190eba00f400880750e52015c0ff874f01b201ee481806d82a60166132879a80af1ca400f87a280571e3c0ef8056803f1d74015878f020e007c3c781db0eee09a4102405780da1dba008c011079e0f4c3cf875d00ea1e3c39487a306321d7408383c300b1004639483cf0f460f4c3cf83190eba041c1e1807500ae03cc132879b10660f740ae883d0ad61c04008855909a2225202bc3cf0f460f4c3cf83190eba0f0c03a8057029a20ca02bc75d079e1e8c0a586df020e050c13280dd00f61e6c133870100ae1dda03dc3ef0bca0a3c2b08481071601de320800680eb02f405a80af0f421b7c385870080c3018438040638646018c038c89d0f4101be13282e70f1d01b63c781db037e1dda035c03d08d224043cf40698f4a04cc3a7406786ea0de435e870080cb099c3bb40638632) (ReplayFast.packedGroup 5 0x1c02001c729066e000c3a78011001e00340d5814304760d841ba888f0e0202bc01d8884801b00343ae40118006051c006c00d11a5003e000873f02ce058c03087a6801b044c19b80010e7e1ca40a685d68007003400183c300021cfc394894d0ba9003600183c30e52000439f85d50eba000439f843b02b626843d34003800600340688630801b2684000873f0e5210ec47b40038f4e000439f80030f3e0f2c0064003935e1ca4000873f0eba056c4a380af000500363d3872900021cfc4d7875d02b61752005c2e3046a006c0034009817a02bc3d08701070a008a002c0270f39000e380838300450006006872900161d7400287a3020e008400187a700021c0400e800905a1000600187a700161d74394800d00221d3c000818b001e20e4012401182aa19ba007c425031612142d0400d800a002c3ae80bd016a02bc3d086df0e02223c1ae8010800b00042e6800d00161d741898333065a0cdc19d879d0f3e1e843d4802f007a02f4002805712e500160f381dd00090036000800b0eba000c3d3814d02aa247c3a7400580ca1e3a000c0050f3a00043d080030f4e002c3ae800f0f46041c05e8021078615041a787a5001a0c7c09b883302aa1d3a000c00f0f46002c3ae81070786000c3d380050f3a0c7c1ee856f0a6a00043cf801f075e0b44380401f801a003c002801186c20f02006c00b0eba003c3d18107078600143ce831f07ba15ac41a856d00021e7c01086df016a24fc3d282270f42003420383ae801b008400580030e0200744a7400580161d7400787a307860084002834d001a1e841ae85f2801b041c05e8540800b002c3ae800f0f46041c1e1800d0f420c8c1ee856d0ade145429a832300161d7405e810700061e9c39489b1093200140b08059003d0036000879f075e000c005801d01e6004a000c00b0eba003c3d181070786008418c83dd0ad615b42ac882f095a0c043ce800d00221e840148001023100a63ae834d06ba1b2c36f40018786003c3d183190042002c3ae810707ba15ac2ac830105de12b43ce83050ae200a400080b5015e1b7c44787008053117c48287a880230f0c010800f0f460c64005875d020e000c3d383dd0ad615641828443095a1e742b88567017a01341d281d508ba1f3c3d4400f80161d7402b800b0eba000c3d3800f0f4202f400883e107a21e7c08783c3005600a4003803302c201bc3cd4033821e0f441f0800f0f420f0c3cf801100161d7405e802b0052071c009402b8042002c3ae80030f4e1c0400e82f70a6e0b42014c00b0eba1e7c01085af0bf223840fb81f10f5218a43c780830edd003e087800b0eba000c014800f0176))) (q (q (ReplayFast.packedGroup 4 0x100c04e400f8016004c323863b00060aec43d8119011618f425f82790a8a0dfc402863f0486128c00c8636801b0a142dc82a108ee208c3e8400b859a00261288076800b09440204003855a1974000c0010e7e1ca407b80d700061e8c002800b0eba00243d3820911c6056c00b400b800a02ac00187a300021cfc005820907921e7c0078701030e22a44ba800c801f000c3d180010e7e002c1e4879f0412001405982410f41003600286df029202e405b87a100aa1dea002c0050017000439f849f0e51001600187a300021cfc39480d701ee00e41e1820907921e7c06f85190016249447f80050f41002e000873f0e52035c07b80df0a3615a400187a307921e7c10483c300a20f7c005875d11ee00343c784c503b6069c3bb400d829a075400687a903ca01b2006c11100021cfc39480d701ee00b419787a10b6600c438086df02c6057c034400b80021cfc39480d7120606ac00187a300021cfc1e4879f0412053421d814f02b20e243a7879b0016213a001c72900021cfc20280030f4e000439f800d0eba056c009400d92ae000c00084e90025000e00181d5023209f43fd878e8007003400187a100021cfc39480d701ee00e427c8313062e0c743cf879d079a240445e843b12061d72006c0030f4202f43ae80030f4202ac0598955030e) (ReplayFast.packedGroup 3 0x4c00580088023007400b86ae80131a4c00d812310ea0022006c0110d361bdc006840309c50036009801508061f74006401582320a0410f80130d5e007c00a400d8d5e1ac433186870cda0af420e800c80231a6c34980110042100c0954021859e006e35786630d62096433640118016008400d86770d7619a4357887b0b6e16a41d8863505660a1c08b801080371abc00d861304b2184200dc6af10f6106c2d585b909da16dc011801b102e045c12e867480471abc43d87cc80371abc335809f003500860948010803f012c00d4015825221d400a401d8d5e1244352401b801e1aba00cc8730231005e43d84d88023)) (q (ReplayFast.packedGroup 2 0x2001c005001a1fe400140078006092c021800b000e0afc43a87f9024e04a4098881d00261194008826b1372072c1158229123a10a44c2803f086d00461388229098d003600480430c6d001610b80048013002400586b0801300242dc84ed00210026004800d082a0aec00c40098012004c05280028013) (ReplayFast.packedGroup 0 0x480050c8a000c43d8001001d001643d8001800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16219 : (runProg 6 (evenMask 217) (s16219,get4 s16219 0) p16219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h78 h86 h91 h96 h106 h112 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s16219 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u53 Z1038 53),(R u106 Z2379 106),(R (R Z4714 u120 120) u126 126)⟩,⟨(R u65 Z213 65),Z1447,(R u117 Z2741 117),(R (R Z5718 u48 48) u112 112)⟩,⟨(R u4 Z560 4),Z1787,Z3373,(R (R Z7000 u64 64) u128 128)⟩,⟨Z737,Z2008,Z3776,(R (R Z7666 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z31 65),Z1151,Z2438,(R (R Z5029 u48 48) u112 112)⟩,⟨Z328,Z1507,(R u53 Z2820 53),(R (R Z5822 u48 48) u112 112)⟩,⟨(R Z623 u14 14),(R u4 Z1834 4),Z3425,(R (R (R Z7081 u64 64) u74 74) u128 128)⟩,⟨Z753,Z2046,Z3862,(R (R Z7758 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1181,(R Z2582 u58 58),(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120)⟩,⟨(R u68 Z361 68),(R u91 Z1591 91),(R u57 Z3010 57),Z6457⟩,⟨(R u78 Z698 78),(R u117 Z1905 117),Z3538,(R (R Z7264 u64 64) u128 128)⟩,⟨(R (R Z914 u90 90) u114 114),(R u106 (R (R Z2184 u74 74) u105 105) 106),Z4088,(R (R Z7841 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z168 68),(R Z1310 u58 58),Z2677,(R (R (R Z5366 u48 48) u90 90) u112 112)⟩,⟨(R Z464 u42 42),(R u32 Z1617 32),(R Z3235 u64 64),(R (R Z6862 u64 64) u128 128)⟩,⟨Z715,Z1965,Z3651,(R (R Z7467 u64 64) u128 128)⟩,⟨(R u4 Z986 4),(R u106 Z2270 106),Z4520,(R u4 Z986 4)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u117 Z1069 117),Z2401,(R (R (R Z4914 u48 48) u86 86) u112 112)⟩,⟨(R Z254 u14 14),Z1471,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z5735 u48 48) u112 112) u124 124)⟩,⟨(R u4 Z566 4),Z1808,Z3382,(R (R Z7026 u64 64) u128 128)⟩,⟨Z741,Z2021,Z3806,(R (R Z7684 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z36 1) 4),Z1161,Z2444,(R (R (R Z5039 u48 48) u112 112) u124 124)⟩,⟨Z333,(R u32 Z1515 32),(R u117 Z2844 117),(R (R (R Z5843 u48 48) u112 112) u120 120)⟩,⟨(R u78 Z635 78),(R u68 Z1848 68),Z3441,(R (R (R Z7136 u64 64) u74 74) u128 128)⟩,⟨Z757,Z2060,Z3873,(R (R Z7768 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z146 4),(R u32 Z1191 32),Z2635,(R (R Z5189 u86 86) u120 120)⟩,⟨(R u68 Z371 68),Z1595,(R (R Z3074 u58 58) u64 64),Z6716⟩,⟨(R u78 (R Z703 u74 74) 78),(R u117 Z1914 117),Z3591,(R (R Z7292 u64 64) u128 128)⟩,⟨(R Z942 u27 27),Z2198,(R Z4124 u86 86),(R Z942 u27 27)⟩⟩,⟨⟨(R u68 Z172 68),(R u91 Z1384 91),(R (R Z2716 u114 114) u124 124),(R (R Z5414 u90 90) u120 120)⟩,⟨(R Z517 u27 27),(R (R u32 Z1628 32) u64 64),(R (R Z3263 u123 123) u125 125),(R (R Z6883 u64 64) u128 128)⟩,⟨Z719,Z1971,Z3696,(R (R Z7487 u64 64) u128 128)⟩,⟨(R u68 Z999 68),Z2299,(R (R Z4594 u48 48) u112 112),(R u68 Z999 68)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1090,Z2415,(R (R Z4948 u90 90) u120 120)⟩,⟨Z281,(R (R Z1496 u89 89) u125 125),(R u53 Z2758 53),(R (R Z5789 u48 48) u112 112)⟩,⟨(R u68 Z589 68),Z1816,Z3390,(R (R Z7035 u64 64) u128 128)⟩,⟨Z745,Z2026,Z3828,(R (R Z7704 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),Z1165,(R Z2448 u112 112),(R (R Z5044 u114 114) u124 124)⟩,⟨(R u4 Z340 4),(R u32 Z1555 32),(R u117 Z2848 117),(R (R (R Z5849 u48 48) u112 112) u120 120)⟩,⟨(R u78 Z681 78),(R u68 Z1857 68),Z3469,(R (R (R Z7171 u64 64) u74 74) u128 128)⟩,⟨(R u78 Z786 78),(R (R Z2080 u112 112) u120 120),Z3877,(R (R Z7796 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z157 4),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z2663 u113 113) u123 123),(R (R Z5285 u48 48) u112 112)⟩,⟨(R u68 Z378 68),Z1599,(R u57 (R u53 Z3116 53) 57),Z6781⟩,⟨Z707,Z1937,Z3619,(R (R Z7369 u64 64) u128 128)⟩,⟨(R u91 Z961 91),Z2224,(R (R Z4226 u48 48) u112 112),(R u91 Z961 91)⟩⟩,⟨⟨(R u1 Z176 1),(R (R u91 Z1392 91) u123 123),(R u53 Z2724 53),(R (R (R Z5570 u48 48) u112 112) u126 126)⟩,⟨(R u91 Z535 91),(R u1 Z1663 1),Z3341,Z6934⟩,⟨Z723,Z1975,Z3729,(R (R Z7566 u64 64) u128 128)⟩,⟨(R u68 Z1008 68),(R (R Z2342 u105 105) u125 125),(R (R Z4654 u48 48) u112 112),(R u68 Z1008 68)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1135,Z2419,(R Z4999 u124 124)⟩,⟨Z306,(R u32 Z1501 32),(R u53 Z2807 53),(R (R Z5818 u48 48) u112 112)⟩,⟨Z615,(R u4 Z1827 4),Z3417,(R (R (R Z7052 u64 64) u74 74) u128 128)⟩,⟨Z749,Z2030,Z3858,(R (R Z7732 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1176,(R Z2452 u112 112),(R Z5072 u86 86)⟩,⟨(R u4 Z347 4),(R u32 Z1562 32),(R u57 Z2921 57),(R (R Z5855 u114 114) u126 126)⟩,⟨(R u78 Z688 78),(R u68 Z1863 68),Z3498,(R (R Z7201 u64 64) u128 128)⟩,⟨(R u65 Z840 65),(R u106 Z2173 106),Z3882,(R (R Z7822 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z164 68),(R u57 Z1242 57),Z2668,(R (R Z5297 u48 48) u112 112)⟩,⟨(R u1 Z392 1),(R u32 Z1609 32),(R (R Z3180 u58 58) u64 64),Z6823⟩,⟨Z711,Z1957,Z3642,(R (R Z7433 u64 64) u128 128)⟩,⟨(R u4 Z976 4),(R (R Z2241 u105 105) u123 123),(R (R Z4291 u90 90) u114 114),(R u4 Z976 4)⟩⟩,⟨⟨(R u1 Z186 1),(R u32 Z1407 32),(R u53 Z2732 53),(R (R Z5656 u48 48) u112 112)⟩,⟨(R u4 Z551 4),Z1735,Z3355,(R (R Z6970 u64 64) u128 128)⟩,⟨Z733,Z1984,Z3749,(R (R Z7642 u64 64) u128 128)⟩,⟨(R u68 Z1015 68),(R (R Z2347 u105 105) u125 125),(R (R Z4670 u48 48) u112 112),(R u68 Z1015 68)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u117 Z1062 117),(R u106 (R u78 Z2381 78) 106),(R Z4904 u86 86)⟩,⟨(R u65 Z214 65),Z1450,(R u117 Z2744 117),(R (R Z5725 u48 48) u112 112)⟩,⟨(R u4 Z561 4),Z1788,Z3375,(R (R Z7008 u64 64) u128 128)⟩,⟨Z738,Z2010,Z3780,(R (R Z7672 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z32 65),Z1153,Z2439,(R (R (R Z5036 u48 48) u112 112) u114 114)⟩,⟨Z329,Z1509,(R u53 Z2821 53),(R (R (R Z5838 u48 48) u112 112) u114 114)⟩,⟨(R u78 Z628 78),(R u4 Z1836 4),Z3427,(R (R (R Z7117 u64 64) u74 74) u128 128)⟩,⟨Z754,(R Z2052 u48 48),Z3864,(R (R Z7762 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1182,Z2613,(R (R (R (R Z5175 u48 48) u86 86) u112 112) u124 124)⟩,⟨(R u68 Z365 68),(R u91 Z1592 91),(R u57 Z3011 57),(R (R Z6489 u64 64) u128 128)⟩,⟨(R u78 (R Z699 u74 74) 78),(R u117 Z1909 117),Z3540,(R (R Z7282 u64 64) u128 128)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z2189,Z4092,(R (R Z7842 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z169 68),(R u91 Z1372 91),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120)⟩,⟨(R (R Z466 u14 14) u42 42),(R u32 Z1618 32),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z6873 u64 64) u128 128)⟩,⟨Z716,Z1966,Z3690,(R (R Z7473 u64 64) u128 128)⟩,⟨(R u4 Z987 4),(R u106 Z2272 106),Z4524,(R u4 Z987 4)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1084,Z2412,(R (R Z4919 u86 86) u126 126)⟩,⟨(R u78 Z263 78),Z1476,(R u53 Z2754 53),(R (R (R Z5736 u48 48) u112 112) u126 126)⟩,⟨(R u68 Z577 68),Z1813,Z3384,(R (R Z7030 u64 64) u128 128)⟩,⟨Z742,Z2023,Z3823,(R (R Z7686 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z37 1) 4),Z1162,Z2445,(R (R (R Z5040 u48 48) u112 112) u126 126)⟩,⟨Z334,Z1518,(R u117 Z2845 117),(R (R (R Z5844 u48 48) u112 112) u124 124)⟩,⟨Z641,(R u68 Z1851 68),Z3443,(R (R (R Z7157 u64 64) u74 74) u128 128)⟩,⟨Z758,(R (R Z2077 u112 112) u120 120),Z3874,(R (R Z7786 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z152 4),(R u32 Z1197 32),Z2649,(R (R Z5228 u48 48) u112 112)⟩,⟨(R u68 Z372 68),(R u91 Z1596 91),(R (R Z3075 u58 58) u64 64),Z6719⟩,⟨(R u78 (R Z704 u74 74) 78),(R u117 Z1917 117),Z3613,(R (R Z7306 u64 64) u128 128)⟩,⟨(R u91 Z948 91),Z2207,(R (R (R Z4164 u48 48) u86 86) u112 112),(R u91 Z948 91)⟩⟩,⟨⟨(R u68 Z173 68),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z2717 u120 120) u124 124),(R Z5528 u120 120)⟩,⟨(R Z518 u27 27),(R (R u32 Z1630 32) u64 64),Z3319,(R (R (R Z6900 u64 64) u74 74) u128 128)⟩,⟨Z720,Z1972,Z3725,(R (R Z7488 u64 64) u128 128)⟩,⟨(R u68 Z1002 68),Z2310,(R (R Z4596 u48 48) u112 112),(R u68 Z1002 68)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1093,Z2416,(R Z4975 u120 120)⟩,⟨Z302,(R (R Z1498 u89 89) u125 125),(R u53 Z2760 53),(R (R (R Z5798 u48 48) u112 112) u120 120)⟩,⟨(R u68 Z590 68),Z1818,Z3412,(R (R Z7036 u64 64) u128 128)⟩,⟨Z746,Z2027,Z3829,(R (R Z7722 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1169,(R Z2449 u112 112),(R Z5048 u124 124)⟩,⟨(R u4 Z341 4),(R u32 Z1556 32),Z2875,(R (R (R (R Z5850 u48 48) u112 112) u124 124) u126 126)⟩,⟨(R u78 Z682 78),(R u68 Z1859 68),Z3470,(R (R (R Z7172 u64 64) u74 74) u128 128)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z2081 u112 112) u120 120),Z3879,(R (R Z7807 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z158 4),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z2665 u113 113) u123 123),(R (R (R Z5294 u48 48) u112 112) u120 120)⟩,⟨(R u68 Z379 68),(R Z1603 u96 96),(R u57 (R u53 Z3122 53) 57),Z6787⟩,⟨Z708,Z1939,Z3633,(R (R Z7387 u64 64) u128 128)⟩,⟨Z966,Z2233,(R (R Z4228 u48 48) u112 112),Z966⟩⟩,⟨⟨(R u1 Z180 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u53 Z2725 53),(R (R Z5571 u48 48) u112 112)⟩,⟨(R u91 Z538 91),(R u65 Z1689 65),Z3351,Z6940⟩,⟨Z724,Z1976,Z3732,(R (R Z7577 u64 64) u128 128)⟩,⟨(R u68 Z1010 68),(R (R Z2344 u105 105) u125 125),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z1010 68)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1137,Z2420,(R Z5000 u126 126)⟩,⟨Z307,(R u32 Z1502 32),(R u53 Z2808 53),(R (R (R Z5819 u48 48) u112 112) u120 120)⟩,⟨(R Z620 u14 14),(R u4 Z1828 4),Z3420,(R Z7059 u74 74)⟩,⟨Z750,Z2033,Z3859,(R (R Z7740 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1177,(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112)⟩,⟨(R u4 Z351 4),(R u32 Z1563 32),(R u57 Z2922 57),(R (R Z5859 u114 114) u120 120)⟩,⟨(R u78 Z692 78),(R u68 Z1864 68),Z3501,(R (R Z7237 u64 64) u128 128)⟩,⟨(R (R Z859 u89 89) u113 113),(R u122 (R u106 Z2174 106) 122),Z3883,(R (R Z7829 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z165 68),Z1300,Z2671,(R Z5309 u120 120)⟩,⟨(R u1 Z398 1),(R u32 Z1611 32),(R Z3232 u64 64),(R (R Z6828 u64 64) u128 128)⟩,⟨Z712,Z1961,Z3644,(R (R Z7443 u64 64) u128 128)⟩,⟨(R u4 Z978 4),Z2242,(R (R Z4298 u90 90) u120 120),(R u4 Z978 4)⟩⟩,⟨⟨(R u65 Z202 65),Z1409,(R u53 Z2736 53),(R (R (R Z5690 u48 48) u112 112) u124 124)⟩,⟨(R u4 Z554 4),(R Z1761 u114 114),Z3357,Z6976⟩,⟨Z734,Z1986,Z3750,(R (R Z7651 u64 64) u128 128)⟩,⟨(R u68 Z1016 68),Z2348,(R (R Z4672 u48 48) u112 112),(R u68 Z1016 68)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z1064 117),(R u78 Z2383 78),(R Z4907 u86 86)⟩,⟨(R Z249 u14 14),Z1469,(R u117 Z2745 117),(R (R Z5733 u48 48) u112 112)⟩,⟨(R u4 Z563 4),Z1790,Z3376,(R (R Z7015 u64 64) u128 128)⟩,⟨Z739,Z2012,Z3789,(R (R Z7677 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z33 65),Z1158,Z2440,(R (R Z5037 u48 48) u112 112)⟩,⟨Z330,(R u32 Z1511 32),(R u53 Z2822 53),(R (R (R (R Z5839 u48 48) u112 112) u114 114) u120 120)⟩,⟨(R u78 Z629 78),(R u4 Z1837 4),Z3428,(R (R (R Z7127 u64 64) u74 74) u128 128)⟩,⟨Z755,(R Z2055 u48 48),Z3866,(R (R Z7765 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u32 Z1184 32),Z2623,(R (R (R (R Z5176 u48 48) u86 86) u112 112) u126 126)⟩,⟨(R u68 Z366 68),Z1593,Z3072,(R (R Z6491 u64 64) u128 128)⟩,⟨(R u78 (R Z700 u74 74) 78),(R u117 Z1911 117),Z3568,(R (R Z7289 u64 64) u128 128)⟩,⟨Z917,Z2194,(R (R Z4094 u48 48) u112 112),(R (R Z7851 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z170 68),(R u91 Z1373 91),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u124 124)⟩,⟨(R Z514 u27 27),(R u32 Z1620 32),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z6880 u64 64) u128 128)⟩,⟨Z717,Z1968,Z3691,(R (R Z7478 u64 64) u128 128)⟩,⟨(R u4 Z989 4),(R (R Z2293 u112 112) u124 124),(R (R Z4526 u48 48) u112 112),(R u4 Z989 4)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z1087,Z2413,(R Z4940 u90 90)⟩,⟨(R u78 Z269 78),Z1481,(R u53 Z2755 53),(R (R Z5737 u48 48) u112 112)⟩,⟨(R u68 Z580 68),Z1814,Z3385,(R (R Z7033 u64 64) u128 128)⟩,⟨Z743,Z2024,Z3826,(R (R Z7687 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),Z1163,Z2446,(R (R Z5041 u48 48) u112 112)⟩,⟨(R u4 Z335 4),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R u117 Z2846 117),(R (R (R (R Z5847 u48 48) u112 112) u120 120) u124 124)⟩,⟨Z651,(R u68 Z1853 68),Z3445,(R (R (R Z7162 u64 64) u74 74) u128 128)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z2078 u112 112),Z3875,(R (R Z7793 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z153 4),(R u32 Z1200 32),(R (R Z2660 u113 113) u123 123),(R (R Z5251 u48 48) u112 112)⟩,⟨(R u68 Z373 68),(R u91 Z1597 91),(R (R Z3078 u58 58) u64 64),(R Z6734 u74 74)⟩,⟨Z705,Z1924,Z3615,(R (R Z7342 u64 64) u128 128)⟩,⟨(R u91 Z954 91),Z2220,(R (R Z4174 u86 86) u120 120),(R u91 Z954 91)⟩⟩,⟨⟨(R u68 Z174 68),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z5568 u48 48) u112 112) u120 120)⟩,⟨(R Z519 u27 27),(R (R u32 Z1632 32) u64 64),Z3331,(R (R Z6916 u64 64) u128 128)⟩,⟨Z721,Z1973,Z3726,(R (R Z7511 u64 64) u128 128)⟩,⟨(R u68 Z1004 68),Z2316,(R (R Z4622 u48 48) u112 112),(R u68 Z1004 68)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1098,Z2417,(R Z4977 u126 126)⟩,⟨Z303,(R (R Z1499 u89 89) u125 125),(R u53 Z2761 53),(R (R (R Z5799 u48 48) u112 112) u124 124)⟩,⟨(R u68 Z592 68),(R u4 Z1822 4),Z3413,(R Z7038 u74 74)⟩,⟨Z747,Z2028,Z3830,(R (R Z7729 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1172,(R Z2450 u112 112),(R Z5053 u120 120)⟩,⟨(R u4 Z345 4),(R u32 Z1557 32),Z2878,(R (R (R Z5851 u48 48) u112 112) u124 124)⟩,⟨(R u78 Z686 78),(R u68 Z1860 68),Z3471,(R (R Z7187 u64 64) u128 128)⟩,⟨Z811,(R (R Z2082 u112 112) u120 120),Z3880,(R (R Z7814 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z160 68),(R (R Z1233 u96 96) u120 120),Z2666,(R (R (R Z5295 u48 48) u112 112) u124 124)⟩,⟨Z387,(R u32 Z1607 32),(R u57 (R u53 Z3123 53) 57),(R (R Z6792 u64 64) u128 128)⟩,⟨Z709,Z1942,Z3635,(R (R Z7397 u64 64) u128 128)⟩,⟨Z970,(R (R Z2236 u105 105) u123 123),(R Z4238 u120 120),Z970⟩⟩,⟨⟨(R u1 Z181 1),Z1394,(R u53 Z2728 53),(R (R Z5573 u114 114) u120 120)⟩,⟨Z541,(R (R Z1706 u105 105) u113 113),Z3352,(R (R Z6945 u64 64) u128 128)⟩,⟨Z725,Z1977,Z3733,(R (R Z7587 u64 64) u128 128)⟩,⟨(R u68 Z1012 68),(R Z2345 u125 125),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u68 Z1012 68)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1146,Z2421,(R (R Z5005 u48 48) u112 112)⟩,⟨Z323,(R u32 Z1504 32),(R u53 Z2809 53),(R (R (R Z5820 u48 48) u112 112) u124 124)⟩,⟨(R Z621 u14 14),(R u4 Z1831 4),Z3422,(R (R (R Z7067 u64 64) u74 74) u128 128)⟩,⟨Z751,Z2040,Z3860,(R (R Z7747 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1179,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5172 u48 48) u86 86) u112 112) u114 114)⟩,⟨(R u4 Z352 4),Z1569,(R u57 Z2927 57),(R (R (R Z5860 u114 114) u124 124) u126 126)⟩,⟨(R u78 Z693 78),(R u53 Z1885 53),Z3505,(R (R Z7247 u64 64) u128 128)⟩,⟨Z882,(R u122 (R u106 Z2176 106) 122),Z3884,(R (R Z7831 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z166 68),Z1302,Z2673,(R (R (R Z5333 u48 48) u90 90) u112 112)⟩,⟨(R u65 Z424 65),(R u32 Z1612 32),(R Z3233 u64 64),(R (R Z6838 u64 64) u128 128)⟩,⟨Z713,Z1963,Z3645,(R (R Z7452 u64 64) u128 128)⟩,⟨(R u4 Z980 4),(R (R Z2264 u42 42) u48 48),(R (R Z4303 u90 90) u124 124),(R u4 Z980 4)⟩⟩,⟨⟨(R u65 Z206 65),(R u32 Z1412 32),(R u117 Z2737 117),(R (R (R Z5691 u48 48) u112 112) u126 126)⟩,⟨(R u4 Z555 4),Z1765,Z3359,(R (R Z6981 u64 64) u128 128)⟩,⟨Z735,Z1995,Z3756,(R (R Z7659 u64 64) u128 128)⟩,⟨(R u53 Z1027 53),Z2356,(R (R Z4678 u114 114) u120 120),(R u53 Z1027 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u117 Z1067 117),(R u106 (R u78 Z2392 78) 106),(R Z4909 u86 86)⟩,⟨(R Z250 u14 14),Z1470,(R u117 Z2751 117),(R (R (R Z5734 u48 48) u112 112) u120 120)⟩,⟨(R u4 Z564 4),Z1802,Z3380,(R (R Z7021 u64 64) u128 128)⟩,⟨Z740,Z2018,Z3801,(R (R Z7681 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z34 65),Z1160,Z2443,(R (R (R Z5038 u48 48) u112 112) u120 120)⟩,⟨Z332,(R u32 Z1513 32),(R u117 Z2843 117),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124)⟩,⟨(R u78 Z631 78),(R u4 Z1838 4),Z3430,(R Z7132 u74 74)⟩,⟨Z756,(R Z2056 u48 48),Z3868,(R (R Z7767 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z144 4),Z1186,Z2634,(R (R (R Z5177 u48 48) u86 86) u112 112)⟩,⟨(R u68 Z367 68),Z1594,(R (R Z3073 u58 58) u64 64),(R (R Z6597 u64 64) u128 128)⟩,⟨(R u78 (R Z701 u74 74) 78),(R u117 Z1913 117),Z3589,(R (R Z7291 u64 64) u128 128)⟩,⟨(R Z938 u27 27),Z2196,(R (R Z4095 u48 48) u112 112),(R (R Z7852 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z171 68),(R u91 Z1375 91),(R (R Z2715 u114 114) u120 120),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u126 126)⟩,⟨Z515,(R u32 Z1623 32),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z6882 u64 64) u128 128)⟩,⟨Z718,Z1969,Z3692,(R (R Z7485 u64 64) u128 128)⟩,⟨(R u4 Z990 4),Z2295,Z4592,(R u4 Z990 4)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1088,Z2414,(R (R (R Z4945 u48 48) u90 90) u112 112)⟩,⟨(R Z277 u86 86),(R (R Z1495 u89 89) u125 125),(R u53 Z2757 53),Z5746⟩,⟨(R u68 Z581 68),Z1815,Z3386,Z7034⟩,⟨Z744,Z2025,Z3827,(R (R Z7696 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),Z1164,Z2447,(R Z5042 u114 114)⟩,⟨(R u4 Z339 4),Z1553,(R u117 Z2847 117),(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126)⟩,⟨(R u78 Z680 78),(R u68 Z1854 68),Z3446,(R (R (R Z7169 u64 64) u74 74) u128 128)⟩,⟨(R u78 Z785 78),(R Z2079 u120 120),Z3876,(R (R Z7795 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z154 4),(R (R Z1229 u86 86) u96 96),(R (R Z2661 u113 113) u123 123),(R (R Z5261 u48 48) u112 112)⟩,⟨(R u68 Z377 68),(R u91 Z1598 91),(R u57 (R u53 Z3110 53) 57),Z6767⟩,⟨Z706,Z1935,Z3617,(R (R Z7361 u64 64) u128 128)⟩,⟨(R u91 Z958 91),Z2222,Z4220,(R u91 Z958 91)⟩⟩,⟨⟨Z175,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u53 Z2721 53),(R (R (R Z5569 u48 48) u112 112) u124 124)⟩,⟨(R u91 Z531 91),Z1659,Z3339,(R (R Z6931 u64 64) u128 128)⟩,⟨Z722,Z1974,Z3727,(R (R Z7530 u64 64) u128 128)⟩,⟨(R u68 Z1006 68),Z2325,(R (R (R Z4650 u48 48) u112 112) u114 114),(R u68 Z1006 68)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,Z2418,(R (R Z4995 u48 48) u112 112)⟩,⟨Z304,Z1500,(R u53 Z2762 53),(R (R Z5801 u48 48) u112 112)⟩,⟨Z599,(R u4 Z1825 4),Z3415,(R Z7042 u74 74)⟩,⟨Z748,Z2029,Z3854,(R (R Z7731 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1175,(R Z2451 u112 112),(R (R (R Z5066 u48 48) u86 86) u112 112)⟩,⟨(R u4 Z346 4),(R u32 Z1561 32),(R Z2881 u64 64),(R (R (R Z5852 u48 48) u112 112) u126 126)⟩,⟨(R u78 Z687 78),(R u68 Z1862 68),Z3472,Z7191⟩,⟨(R u1 Z814 1),(R u57 Z2095 57),Z3881,(R (R Z7816 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z162 68),(R (R (R Z1234 u86 86) u96 96) u120 120),Z2667,(R (R (R Z5296 u48 48) u112 112) u126 126)⟩,⟨(R u1 Z389 1),(R u32 Z1608 32),(R (R Z3179 u58 58) u64 64),(R (R Z6805 u64 64) u128 128)⟩,⟨Z710,Z1954,Z3641,Z7428⟩,⟨(R u4 Z973 4),(R Z2240 u123 123),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u4 Z973 4)⟩⟩,⟨⟨(R u1 Z182 1),(R u32 Z1405 32),(R u53 Z2729 53),(R Z5583 u120 120)⟩,⟨(R u4 Z548 4),(R Z1734 u42 42),Z3353,(R (R Z6958 u64 64) u128 128)⟩,⟨Z732,Z1982,Z3735,(R (R Z7596 u64 64) u128 128)⟩,⟨(R u68 Z1013 68),(R (R Z2346 u105 105) u125 125),(R (R (R Z4666 u48 48) u112 112) u126 126),(R u68 Z1013 68)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1150,(R Z2423 u48 48),(R (R Z5022 u48 48) u112 112)⟩,⟨Z327,Z1505,(R u53 Z2817 53),(R (R (R Z5821 u48 48) u112 112) u126 126)⟩,⟨(R Z622 u14 14),(R u4 Z1833 4),Z3424,(R Z7071 u74 74)⟩,⟨Z752,Z2042,Z3861,(R (R Z7753 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1180,Z2576,(R (R (R Z5173 u48 48) u86 86) u112 112)⟩,⟨(R u4 Z353 4),(R u91 Z1590 91),(R u57 Z3000 57),(R (R Z5866 u124 124) u126 126)⟩,⟨(R u78 Z694 78),(R u117 Z1900 117),Z3531,(R (R Z7256 u64 64) u128 128)⟩,⟨(R (R Z913 u86 86) u114 114),(R u122 (R u106 Z2179 106) 122),Z4080,(R (R Z7839 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z167 68),Z1305,Z2675,(R (R (R Z5356 u48 48) u90 90) u112 112)⟩,⟨(R (R Z462 u14 14) u42 42),(R u32 Z1614 32),(R Z3234 u64 64),(R (R Z6847 u64 64) u128 128)⟩,⟨Z714,Z1964,Z3647,(R (R Z7460 u64 64) u128 128)⟩,⟨(R u4 Z984 4),(R (R Z2268 u42 42) u48 48),(R (R Z4486 u48 48) u112 112),(R u4 Z984 4)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z1446 u90 90) u96 96) u124 124),(R u117 Z2740 117),(R (R Z5692 u48 48) u112 112)⟩,⟨(R u4 Z557 4),Z1770,Z3372,(R (R Z6991 u64 64) u128 128)⟩,⟨Z736,Z2007,Z3757,Z7661⟩,⟨(R u53 Z1032 53),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R Z4686 u114 114) u126 126),(R u53 Z1032 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16219 ok16219)
