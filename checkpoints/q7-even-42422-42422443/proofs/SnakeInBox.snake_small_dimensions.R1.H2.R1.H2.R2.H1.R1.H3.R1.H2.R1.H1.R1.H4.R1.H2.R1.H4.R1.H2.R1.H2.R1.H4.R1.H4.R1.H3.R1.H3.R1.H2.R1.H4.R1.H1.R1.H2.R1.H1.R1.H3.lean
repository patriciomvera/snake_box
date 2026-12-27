import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 7969822192339821985828) (lf 90117)) (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 17114325167) (lf 8855401027962940342330) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 1130517868430622782) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 11476770955) (lf 3326247) (lf 8191327249606954909756) (lf 11476770955)) (node (lf 3959775267) (lf 963882481047224396) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 9371972927815693402198) (lf 5973286981) (lf 5973286981)) (node (lf 123709622460577) (lf 7969786150348663422988) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14161207443) (lf 3391835) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365777) (lf 9371927868729675431980) (lf 26941189365777) (lf 26941189365777)) (node (lf 13624729743) (lf 1022413881966198798) (lf 13624729743) (lf 13624729743)) (node (lf 1941675) (lf 7674584206371291693076) (lf 1941675) (lf 1941675))) (node (node (lf 120409073868947) (lf 810742499986800684) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 1116991671688134708) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 108862389379142) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 972867690203643940) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 3260675) (lf 8117396146029278461990) (lf 1597579)) (node (lf 125906229436579) (lf 16107217008) (lf 125906229436579) (lf 125906229436579)) (node (lf 12416589985) (lf 13690896460) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 1130524466037358662) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835723) (lf 3424567) (lf 8191345275000580702288) (lf 112711552835723)) (node (lf 33538124849165) (lf 1026940572411920474) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521035) (lf 8855464099248444571744) (lf 6107521035) (lf 6107521035)) (node (lf 6778560549) (lf 720658413281001486) (lf 6778560549) (lf 6778560549))) (node (node (lf 10256632912558071889926) (lf 3506533) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11879686289) (lf 981880382318624814) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 1022425976996937748) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693613) (lf 7969840197942238478356) (lf 7315693613) (lf 7315693613))) (node (node (lf 12684894349) (lf 1008905279020367879) (lf 12684894349) (lf 12684894349)) (node (lf 136901614280873) (lf 125356405981236) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653068439) (lf 1130494776941264932) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 972874287273410608) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 319495) (lf 3293453) (lf 8117414165925346115632) (lf 319495)) (node (lf 88859811120682653817520134) (lf 11544018988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 139651667968076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070879) (lf 6051171644292049518604) (lf 14967070879) (lf 14967070879))) (node (node (lf 11745222795) (lf 3547567) (lf 11745222795) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 16644292728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 136355548954736) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584145509) (lf 999887087736700942) (lf 7584145509) (lf 7584145509))) (node (node (lf 3825410069) (lf 3359091) (lf 3825410069) (lf 3825410069)) (node (lf 1482805) (lf 1144009971320127534) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1130517865746268182) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 6936723451720333836310) (lf 16175194343) (lf 16175194343))) (node (node (lf 122606352326799) (lf 981886982408585274) (lf 122606352326799) (lf 122606352326799)) (node (lf 105015911276715) (lf 13690830902) (lf 105015911276715) (lf 105015911276715)) (node (lf 103971162662587912732344344) (lf 1022435873809694758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 882809991307231294) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1384581) (lf 3227927) (lf 8117423177522647384120) (lf 1384581)) (node (lf 335909) (lf 12080889908) (lf 335909) (lf 335909)) (node (lf 12027736550504451858438) (lf 15301640276) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1585320401323098192) (lf 936836692819181580) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 14026940557) (lf 3211601) (lf 14026940557) (lf 14026940557)) (node (lf 97318524510351) (lf 11543167020) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 1022420478901846028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893027) (lf 720658413683654676) (lf 893027) (lf 893027))) (node (node (lf 1270046982567772170) (lf 3359103) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 99517816152213) (lf 136351119769646) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 124805576917028) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194289) (lf 8191345243114743496726) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805829785) (lf 688133) (lf 10805829785) (lf 10805829785)) (node (lf 12685107381) (lf 15301640246) (lf 12685107381) (lf 12685107381)) (node (lf 51133398212635) (lf 1022421581366280248) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130777) (lf 990906277968969808) (lf 16712130777) (lf 16712130777))))) (node (node (node (node (lf 548875) (lf 17114800369) (lf 8117414159328276348964) (lf 548875)) (node (lf 1351717) (lf 15033171975) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 9371954898024021098554) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224362949183415074970) (lf 1130524465500487742) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13624270987) (lf 3440943) (lf 8117450202418946539582) (lf 13624270987)) (node (lf 12550774955) (lf 123155906297940) (lf 12550774955) (lf 12550774955)) (node (lf 729161) (lf 9372062999808240975958) (lf 729161) (lf 729161)) (node (lf 1859683) (lf 7969822179145682452492) (lf 1859683) (lf 1859683))) (node (node (lf 1220629) (lf 3539291) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 126455380754476) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040648847) (lf 1022431474152505358) (lf 16040648847) (lf 16040648847)) (node (lf 1958059) (lf 6936768486617095995412) (lf 1958059) (lf 1958059))) (node (node (lf 10805797005) (lf 11543085061) (lf 10805797005) (lf 10805797005)) (node (lf 1515577) (lf 8265105214304626065460) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 124808529707088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 828753601639153702) (lf 2023635) (lf 2023635)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7969849215037097885734) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295642878112) (lf 119860458373196) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 69825364451415) (lf 1130522267685158992) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 1144034162723766362) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 126458870415456) (lf 13758980235) (lf 13758980235)) (node (lf 1062975421309026468) (lf 6493947546356924235790) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 87421443301523) (lf 3309929) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855234388183685070992) (lf 11677384750) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716473473078722576) (lf 1130524462681915412) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177901) (lf 8117504222524730900500) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832279693) (lf 12080685108) (lf 14832279693) (lf 14832279693)) (node (lf 1116994424494424216) (lf 126455917625396) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571222) (lf 1022420480512458788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 855785095008075832) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1368199) (lf 3244303) (lf 8117423173124600873008) (lf 1368199)) (node (lf 783718705347707014) (lf 837765198806204462) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840311491) (lf 1080981565829988436) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579551) (lf 6789068428839538032652) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1140973581) (lf 3342661) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 6862972516317008347180) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1022395190134030348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584145449) (lf 8117315068041846112270) (lf 7584145449) (lf 7584145449))) (node (node (lf 10805780631) (lf 3506547) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286613) (lf 9150548926545760272430) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107603027) (lf 1130524462816133142) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 7674638250666331865110) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014032031887) (lf 963882479503720524) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 126450682986550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930391) (lf 1022420481317765168) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 990896382364319806) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1646737) (lf 3162395) (lf 8117540271112959230008) (lf 1646737)) (node (lf 11342766245) (lf 117658348077110) (lf 11342766245) (lf 11342766245)) (node (lf 15503794375) (lf 1117024657037197396) (lf 15503794375) (lf 15503794375)) (node (lf 123710025179345) (lf 6493992581253686394892) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 131403519221903) (lf 9371783753541599313964) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1130517865075179532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007727) (lf 828750302298963988) (lf 1007727) (lf 1007727))) (node (node (lf 10671579283) (lf 3473791) (lf 10671579283) (lf 10671579283)) (node (lf 6936804533563976614036) (lf 12080037940) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 124806382223408) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 990879889287249946) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805829785) (lf 139646903238740) (lf 10805829785) (lf 10805829785)) (node (lf 1548461) (lf 16107044918) (lf 1548461) (lf 1548461)) (node (lf 104576584825608357357961290) (lf 1022438074040942648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16711884985) (lf 999920074293493852) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712081633) (lf 8117504231320823922724) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819308705) (lf 136351925076026) (lf 12819308705) (lf 12819308705)) (node (lf 53332555817037) (lf 1022431477776384068) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1155085) (lf 3178801) (lf 8117540274411494113342) (lf 1155085)) (node (lf 11745452171) (lf 981902377114878038) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 8855464095949909688410) (lf 14027399365) (lf 14027399365)) (node (lf 811043) (lf 8191201122429109239820) (lf 811043) (lf 811043))) (node (node (lf 10182981044251920580612) (lf 3375457) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124826914795094032) (lf 810743594062610478) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071971074081079438) (lf 124805308383252) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056363) (lf 7010591491709087449108) (lf 2056363) (lf 2056363))) (node (node (lf 12684845205) (lf 963865986829303854) (lf 12684845205) (lf 12684845205)) (node (lf 66524279136281) (lf 8265123228703135580212) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110881991) (lf 138003206111320) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 972868789715271718) (lf 2056371) (lf 2056371)))) (node (node (node (lf 565253) (lf 3227913) (lf 8117540261217354580006) (lf 565253)) (node (lf 8412526040113556504708) (lf 17046683653) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 1130525566220091472) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1215997189231337478) (lf 3506491) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 103915728511141) (lf 1117018062517633124) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 139653010145376) (lf 14698504387) (lf 14698504387)) (node (lf 7986798663) (lf 792721504877281294) (lf 7986798663) (lf 7986798663))) (node (node (lf 7895918115861830975622) (lf 3457387) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 8855274920576303972398) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 1022407285433204758) (lf 16174948557) (lf 16174948557)) (node (lf 1080994217999302828) (lf 792721505414152214) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 990879889287708812) (lf 119855827861558) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 33539064422427) (lf 139650057355316) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 1022435873675477028) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 999900283084193848) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 598033) (lf 3178773) (lf 8117540266714912718896) (lf 598033)) (node (lf 1035923583015338118) (lf 1080959578684653614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 1117012562409111636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690051161) (lf 7969669056758351577100) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 5435957261) (lf 3260743) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 810742496564248620) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 87970326274060) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584129097) (lf 8117396132835138928654) (lf 7584129097) (lf 7584129097))) (node (node (lf 12416393365) (lf 3408249) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337380) (lf 9371927869829187059758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586627) (lf 1022413882771505178) (lf 6107586627) (lf 6107586627)) (node (lf 17114718383) (lf 8117396137233185439766) (lf 17114718383) (lf 17114718383))) (node (node (lf 122606218043535) (lf 13691314252) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 1080981565829988406) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 1022424879364341808) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050661371723990) (lf 972885282389688388) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 7379454317793767374980) (lf 3195173) (lf 7969849227131725791292) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 1294390) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 17046683732) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 7305649320498383061004) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 105015105872015) (lf 963864884029325356) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415695) (lf 1130525561656688652) (lf 14027415695) (lf 14027415695)) (node (lf 811051) (lf 936836693356052500) (lf 811051) (lf 811051))) (node (node (lf 12550627475) (lf 10604290132) (lf 12550627475) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 8412553066105004310580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 138001058627640) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 8117423161029972967450) (lf 974931) (lf 974931))) (node (node (lf 1319057) (lf 1117010364392734806) (lf 1319057) (lf 1319057)) (node (lf 69823216705591) (lf 17046683702) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825607806998102042) (lf 1022425979681292348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007675) (lf 7010555471708161441828) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1204359) (lf 139654621692128) (lf 7010555472807673069606) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 15436128358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1548473) (lf 1008918473160163404) (lf 1548473) (lf 1548473)) (node (lf 15101305051) (lf 1022439174357893188) (lf 15101305051) (lf 15101305051))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 8117504248913009967172) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1117010365936238678) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 131956025983066) (lf 1663051) (lf 1663051)) (node (lf 1859747) (lf 8191327223218675843084) (lf 1859747) (lf 1859747))) (node (node (lf 12147957909) (lf 3514795) (lf 12147957909) (lf 12147957909)) (node (lf 11879702697) (lf 9371756733043346669614) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 1022413882368851988) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 8117396136133673811988) (lf 7584194661) (lf 7584194661))) (node (node (lf 14832607387) (lf 11678048302) (lf 14832607387) (lf 14832607387)) (node (lf 11511308765289616048152) (lf 9371954894725486215220) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415255) (lf 122056528912478) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 846773497706807344) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1613957) (lf 3178765) (lf 7010591507102250238000) (lf 1613957)) (node (lf 30239724199971) (lf 783720903766032428) (lf 30239724199971) (lf 30239724199971)) (node (lf 8338874188302428700867) (lf 126457528238156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070935) (lf 1022439175700070488) (lf 14967070935) (lf 14967070935))) (node (node (lf 10671497359) (lf 3277117) (lf 10671497359) (lf 10671497359)) (node (lf 103915460010125) (lf 15436333158) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 139653278580836) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720846502) (lf 891800696679612430) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 9371864819434403758126) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 1022421579084578838) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 972865490509299734) (lf 7584210991) (lf 7584210991))) (node (node (lf 990895282853150860) (lf 1105974) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 94905178124558541550600218) (lf 1080966172666970166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348761) (lf 1022421580158320678) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800679) (lf 936852087324147772) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1384583) (lf 3293461) (lf 7674692312553558081592) (lf 1384583)) (node (lf 3825541159) (lf 98966650142772) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 15033172052) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517712) (lf 828750301762093068) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11879456911) (lf 3440973) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943850287122169870) (lf 8486313016404165951532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1022408384273760268) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121098281) (lf 8117459183229922230286) (lf 8121098281) (lf 8121098281))) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740197) (lf 125356003328046) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 972862188551864346) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 7969849206241004863510) (lf 7584210993) (lf 7584210993))) (node (node (lf 8191210140627843104918) (lf 131948912214021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107381) (lf 14630469686) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454455960) (lf 972874283179769904) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131097) (lf 972886381901316166) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1812062219) (lf 3162407) (lf 8117450201319434911804) (lf 1812062219)) (node (lf 3154485291) (lf 1080966175754420282) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 8412724221582542372950) (lf 4899528773) (lf 4899528773)) (node (lf 15101305041) (lf 8117315066942334484492) (lf 15101305041) (lf 15101305041))) (node (node (lf 12013707411) (lf 3211609) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 9150548925446248644652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 124805308334094) (lf 16040845521) (lf 16040845521)) (node (lf 1958125) (lf 6493992585651732906004) (lf 1958125) (lf 1958125))) (node (node (lf 14698373275) (lf 1294341) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930791) (lf 8486421107193269551156) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 124807321747518) (lf 48934106587159) (lf 48934106587159)) (node (lf 111830139851395718072385586) (lf 828752502127525924) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87650737709102135901454371) (lf 14630821978) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325103) (lf 1026922976333430842) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 1022435875286089788) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 6936804524210208047140) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155655) (lf 115457101795695841518534718) (lf 8117396144929766834212) (lf 155655)) (node (lf 12013854883) (lf 1080987064797626464) (lf 12013854883) (lf 12013854883)) (node (lf 17114325151) (lf 117660227125306) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 972881979761164350) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 13624254603) (lf 3375405) (lf 8191345264005464424508) (lf 13624254603)) (node (lf 3959775243) (lf 1117004868378099788) (lf 3959775243) (lf 3959775243)) (node (lf 598085) (lf 126458199326806) (lf 598085) (lf 598085)) (node (lf 15101272225) (lf 8191147079233580695564) (lf 15101272225) (lf 15101272225))) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 123156845821996) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966939791) (lf 1022420479036063758) (lf 14966939791) (lf 14966939791)) (node (lf 1958115) (lf 8117306064141126238228) (lf 1958115) (lf 1958115))) (node (node (lf 120409073868939) (lf 963864884028997637) (lf 120409073868939) (lf 120409073868939)) (node (lf 93696104730989123407855654) (lf 12080283700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 124807858618438) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007219) (lf 990882088713158692) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 3293443) (lf 7010609516003201613862) (lf 1335443)) (node (lf 99517413531813) (lf 16107044871) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 8486466156383682871372) (lf 1515697) (lf 1515697)) (node (lf 53332690034775) (lf 1022439174492110918) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11611021453) (lf 3473719) (lf 11611021453) (lf 11611021453)) (node (lf 90673421238059478307651620) (lf 1080983767940464730) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 125359358771296) (lf 1679563) (lf 1679563)) (node (lf 107598678076771388835266596) (lf 7305586271203111387150) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10256777027746147745798) (lf 3424615) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16174686381) (lf 1008901980485500974) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192721) (lf 1022431474555158548) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315497005) (lf 8117414150532183326740) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832377997) (lf 1026919680147488820) (lf 14832377997) (lf 14832377997)) (node (lf 136901614280857) (lf 9371972909123995729972) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804116066455) (lf 792723701014855716) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 990888685782925360) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 581639) (lf 3326221) (lf 8191201142220318539824) (lf 581639)) (node (lf 96218610196643) (lf 1144008873956327468) (lf 96218610196643) (lf 96218610196643)) (node (lf 97926681115943860034904068) (lf 1008923970718318676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202699612319) (lf 6936615359831718608908) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 11745353871) (lf 3359043) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486540) (lf 1144050655398183032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 139654083887216) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121016421) (lf 6936714440123032567822) (lf 8121016421) (lf 8121016421))) (node (node (lf 5972893717) (lf 3391859) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286643) (lf 8043744282121173909550) (lf 33538930286643) (lf 33538930286643)) (node (lf 8855446076609772716176) (lf 972859989528608790) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114734831) (lf 7305658333195195957270) (lf 17114734831) (lf 17114734831))) (node (node (lf 87421577519247) (lf 12482723845) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911211163) (lf 1144026463994478646) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048106303450790821912) (lf 972868787232243750) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986667575) (lf 891817190561988670) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646725) (lf 3277079) (lf 7969876246530466807864) (lf 1646725)) (node (lf 3825606697) (lf 1144013272002838580) (lf 3825606697) (lf 3825606697)) (node (lf 12027736550504384708614) (lf 1080990361923141716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025212121) (lf 972865489838211084) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 14027071633) (lf 3244369) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155303) (lf 1144008871808253996) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 1022424876948422668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893003) (lf 8117243013746342936596) (lf 893003) (lf 893003))) (node (node (lf 1270064574753816586) (lf 3383707) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 103916265447589) (lf 9372062977818008420398) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 124805711134758) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177937) (lf 792721505682587674) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805829777) (lf 1089620) (lf 10805829777) (lf 10805829777)) (node (lf 12685107373) (lf 1117019159478976566) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 1022424879901212728) (lf 52232909905995) (lf 52232909905995)) (node (lf 16712130745) (lf 999913477223727184) (lf 16712130745) (lf 16712130745))))) (node (node (node (node (lf 286739) (lf 2089209) (lf 8191201135623248773156) (lf 286739)) (node (lf 55528894275619) (lf 15033491552) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019321196232862) (lf 125356808634426) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9224371956382669815962) (lf 999903577525436478) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 11476885643) (lf 3457327) (lf 8117459209618201296958) (lf 11476885643)) (node (lf 11611234443) (lf 136350046027860) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 139652339056726) (lf 13490512069) (lf 13490512069)) (node (lf 827491) (lf 8117396131735627300876) (lf 827491) (lf 827491))) (node (node (lf 46732801122323) (lf 3162463) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 131952938975276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040845455) (lf 1022435872199081998) (lf 16040845455) (lf 16040845455)) (node (lf 1859787) (lf 7010555462912068419604) (lf 1859787) (lf 1859787))) (node (node (lf 12684894363) (lf 11543814188) (lf 12684894363) (lf 12684894363)) (node (lf 31339772813337) (lf 8412679166894570913844) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215052822) (lf 138002669240400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 855775199403425830) (lf 2023603) (lf 2023603)))) (node (node (node (lf 106501) (lf 3383707) (lf 8117423167627042734118) (lf 106501)) (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 123158993305676) (lf 4765294659) (lf 4765294659)) (node (lf 1576329145255452758) (lf 1022438075651555408) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 1171471) (lf 3391803) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 15033679968) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663171) (lf 131956428636256) (lf 1663171) (lf 1663171)) (node (lf 1099004218327990436) (lf 7010456380421731205134) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 118208171548823) (lf 3359083) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 1144009971319881774) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 1130525562193559572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676941) (lf 8191327227616722354196) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832607381) (lf 12080701492) (lf 14832607381) (lf 14832607381)) (node (lf 1531963) (lf 9150666023434607001652) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 855774095798157348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 936849888300892216) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1630343) (lf 3260687) (lf 8191210149419573297200) (lf 1630343)) (node (lf 8486285992611741450374) (lf 918829992099020846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1117010363385823316) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 6936642381429482881036) (lf 17114587295) (lf 17114587295))) (node (node (lf 3288473615) (lf 3162439) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 95669054717996) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 1022398488668962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121016393) (lf 6936768483318561112078) (lf 8121016393) (lf 8121016393))) (node (node (lf 12416393367) (lf 3539315) (lf 12416393367) (lf 12416393367)) (node (lf 64325524332597) (lf 117659421818926) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704933443) (lf 1022439171270885398) (lf 5704933443) (lf 5704933443)) (node (lf 1958119) (lf 8117360108436166410262) (lf 1958119) (lf 1958119))) (node (node (lf 122606218076303) (lf 1008918475777507404) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150619963546) (lf 688182) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 855780692867924016) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 999903581619077182) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1384601) (lf 3244315) (lf 8191327247407931654200) (lf 1384601)) (node (lf 11879653543) (lf 125354929586230) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 16107044948) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321433) (lf 6789140486433576091660) (lf 15101321433) (lf 15101321433))) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 105015105904807) (lf 918828887621337132) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898083468) (lf 1022435872064864268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909387) (lf 846764700808478740) (lf 909387) (lf 909387))) (node (node (lf 10671579275) (lf 3506559) (lf 10671579275) (lf 10671579275)) (node (lf 9002857885867424759972) (lf 1144013269854765108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 138000521756720) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 6494001596149522546714) (lf 958563) (lf 958563))) (node (node (lf 15100813471) (lf 1026938371845161046) (lf 15100813471) (lf 15100813471)) (node (lf 12685058221) (lf 1144046255204073526) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 1130524465097834552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521802424) (lf 6936723459416915230756) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1138821) (lf 2040049) (lf 8191327236412815376420) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564857) (lf 9372062984415078187066) (lf 1564857) (lf 1564857)) (node (lf 51133398294605) (lf 1022435875822960708) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 42334217707533) (lf 3211569) (lf 8191327250706466537534) (lf 42334217707533)) (node (lf 12550758563) (lf 1008923974879150166) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 125358956118106) (lf 14564270277) (lf 14564270277)) (node (lf 1876195) (lf 7674701295563557027852) (lf 1876195) (lf 1876195))) (node (node (lf 10182981059645284720644) (lf 3408225) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11216124826914660876304) (lf 6862999539014284247086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071978771065159822) (lf 137999447916564) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1663147) (lf 7231952420594004721684) (lf 1663147) (lf 1663147))) (node (node (lf 14832328853) (lf 981880385338818606) (lf 14832328853) (lf 14832328853)) (node (lf 66524279119897) (lf 119858847760436) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653084887) (lf 120957017284700) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 990883188224786470) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1155205) (lf 3260681) (lf 8191327237512327004198) (lf 1155205)) (node (lf 8412526040113757855876) (lf 17046741118) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 125358016593996) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 990910671921840216) (lf 15101321431) (lf 15101321431))) (node (node (lf 1215997189164187654) (lf 3522875) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 97318390243469) (lf 15302115428) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 126459138850916) (lf 14698504331) (lf 14698504331)) (node (lf 6912794663) (lf 828750301896310798) (lf 6912794663) (lf 6912794663))) (node (node (lf 963853893275631750) (lf 3285391) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3959840787) (lf 9150422825756193669166) (lf 3959840787) (lf 3959840787)) (node (lf 14027432081) (lf 1022408384944848918) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 828750302433181718) (lf 1957999) (lf 1957999))) (node (node (lf 990895282853200020) (lf 442373) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638576115739) (lf 918836583665713206) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348821) (lf 1022438072698765348) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 855787294031331388) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 79791760605869320014184452) (lf 3195157) (lf 8191345257408394657840) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 1116988375703683118) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 14630469716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690051153) (lf 738678309214519308) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 5436219409) (lf 3293511) (lf 5436219409) (lf 5436219409)) (node (lf 91276186993368266130636814) (lf 7896017206044386557996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 124805308317708) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584129065) (lf 7010609502809062080526) (lf 7584129065) (lf 7584129065))) (node (node (lf 14563877013) (lf 3424633) (lf 14563877013) (lf 14563877013)) (node (lf 93091568025198314593337364) (lf 8486511175887282241582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586579) (lf 1022424877887946778) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 7010609507207108591638) (lf 1958063) (lf 1958063))) (node (node (lf 122608365592719) (lf 117656804573268) (lf 122608365592719) (lf 122608365592719)) (node (lf 33539064504365) (lf 1117010363385823286) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454570648) (lf 1022425978875985968) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 990899680899203140) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1006739467) (lf 3227941) (lf 8117423179721670639676) (lf 1006739467)) (node (lf 12416589993) (lf 139648580960310) (lf 12416589993) (lf 12416589993)) (node (lf 15503909063) (lf 8265123247394833252438) (lf 15503909063) (lf 15503909063)) (node (lf 123709890961617) (lf 7969732107153134878732) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5570256915) (lf 3408215) (lf 5570256915) (lf 5570256915)) (node (lf 7010555477762724118670) (lf 1116987273641623596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 1022398488803180558) (lf 14966988999) (lf 14966988999)) (node (lf 1007691) (lf 972865490375082004) (lf 1007691) (lf 1007691))) (node (node (lf 14698111123) (lf 117658348478550) (lf 14698111123) (lf 14698111123)) (node (lf 9002857885867424645268) (lf 102266661453876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 124807187529788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 8191345245313766752282) (lf 811091) (lf 811091))) (node (node (lf 1843361) (lf 14362386518) (lf 1843361) (lf 1843361)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350227) (lf 1022431477239513148) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089211) (lf 7969786163542802956324) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 8117360117232259432486) (lf 1335431)) (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (node (lf 12685025441) (lf 1026932871938080844) (lf 12685025441) (lf 12685025441)) (node (lf 14832853197) (lf 1022431477910601798) (lf 14832853197) (lf 14832853197))) (node (node (lf 9887797121270329483268) (lf 3424565) (lf 8191327254005001420868) (lf 9887797121270329483268)) (node (lf 33538393350181) (lf 14362591318) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 136354072559706) (lf 6107537483) (lf 6107537483)) (node (lf 1876069) (lf 8191345237617185357836) (lf 1876069) (lf 1876069))) (node (node (lf 810731505810817156) (lf 3375461) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702673) (lf 837765192095285294) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192781) (lf 1022418280415428628) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 7010609506107596963860) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805747853) (lf 98965106638900) (lf 10805747853) (lf 10805747853)) (node (lf 12416622761) (lf 8486529193584326639668) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 124809469231198) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 855780696961564720) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 3195149) (lf 7674674293757002055728) (lf 1105927)) (node (lf 56628540203047) (lf 94568603631660) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 1130525566756962392) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11745239183) (lf 3309885) (lf 11745239183) (lf 11745239183)) (node (lf 130303739076749) (lf 1144040759793533030) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 131956831289446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071983720075411622) (lf 936836692953399310) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1677910037) (lf 3457393) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 963865983540953134) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1022424877619511318) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 990879889018814486) (lf 8523735143) (lf 8523735143))) (node (node (lf 88521357615255) (lf 139646903238710) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178115550791936065562) (lf 1116994970222805046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287332425) (lf 1022424878693253158) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800663) (lf 972880884343177276) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1646727) (lf 3326229) (lf 7969840217733447778360) (lf 1646727)) (node (lf 335911) (lf 837768497341087796) (lf 335911) (lf 335911)) (node (lf 12027664485213765386246) (lf 1144037459110920276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1585320401457348696) (lf 846764700271607820) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 14026940559) (lf 3457357) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122137102) (lf 98967589650476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 1022413881831981068) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196221107966115880) (lf 8117504219226196017166) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 101716973740181) (lf 8855473078959908634670) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 1022438072027676698) (lf 14698569923) (lf 14698569923)) (node (lf 7583965233) (lf 8117423158830949711894) (lf 7583965233) (lf 7583965233))) (node (node (lf 8191210140627843104910) (lf 131948912214023) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107373) (lf 15033172022) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1022435874480783408) (lf 1794139) (lf 1794139)) (node (lf 8121131065) (lf 990900780410830918) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 5033385995) (lf 3227943) (lf 8191237177614407335996) (lf 5033385995)) (node (lf 3959791659) (lf 12483543098) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 123159664394326) (lf 5436416071) (lf 5436416071)) (node (lf 123709890896033) (lf 6936768482219049484300) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14161191059) (lf 3277145) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 117659287601196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 137999447867406) (lf 14966988943) (lf 14966988943)) (node (lf 1941731) (lf 6789140490831622602772) (lf 1941731) (lf 1941731))) (node (node (lf 102815008776339) (lf 1294469) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 112162266251316) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 138001461280830) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 846766900637040676) (lf 2023669) (lf 2023669))) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 12482936890) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 1022438074309378108) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529118) (lf 7010591500505180471332) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 155659) (lf 17114587327) (lf 7010609514903689986084) (lf 155659)) (node (lf 12013887651) (lf 15033171973) (lf 12013887651) (lf 12013887651)) (node (lf 105015911243935) (lf 119859250413626) (lf 105015911243935) (lf 105015911243935)) (node (lf 9224371956933029675162) (lf 990896378270679102) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 10403045515) (lf 3440941) (lf 7305793463174249873470) (lf 10403045515)) (node (lf 11745468587) (lf 13691502668) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 131955757547606) (lf 5973352521) (lf 5973352521)) (node (lf 15101206689) (lf 6936804511016068513804) (lf 15101206689) (lf 15101206689))) (node (node (lf 14161240211) (lf 3473755) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 125355869110316) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845511) (lf 1022424877082640398) (lf 16040845511) (lf 16040845511)) (node (lf 2056431) (lf 6936723450620822208532) (lf 2056431) (lf 2056431))) (node (node (lf 8043618172539877081226) (lf 1035922481355735084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730989123407855638) (lf 1144013269855010868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 138001998151750) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 999889287967916068) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7969840207837843128358) (lf 1597587)) (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 9150548943038434689100) (lf 1515681) (lf 1515681)) (node (lf 69825498701915) (lf 972891875365814352) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13758505101) (lf 3277113) (lf 13758505101) (lf 13758505101)) (node (lf 90673421184014633310388236) (lf 1117012564959494234) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980291) (lf 9371972933313251541088) (lf 13758980291) (lf 13758980291)) (node (lf 1099008066820260036) (lf 8117243010447808053262) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 84023517546404981246148614) (lf 3457383) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16174686377) (lf 1080959575597170734) (lf 16174686377) (lf 16174686377)) (node (lf 12396644407632368042000) (lf 1022435872601735188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177957) (lf 7969849205141493235732) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832607393) (lf 1035926879402246196) (lf 14832607393) (lf 14832607393)) (node (lf 16711622825) (lf 8855473082258443518004) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 1022413883442593828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 999895885037682736) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1171591) (lf 3162383) (lf 7674701315354766327856) (lf 1171591)) (node (lf 127005338443943) (lf 810743601041932334) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342723) (lf 1026938369496236116) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587351) (lf 720657313635139596) (lf 17114587351) (lf 17114587351))) (node (node (lf 6420178585566483398790) (lf 3457347) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 17046945918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 139654620758136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121098343) (lf 8117306060842591354894) (lf 8121098343) (lf 8121098343))) (node (node (lf 5973155865) (lf 3424627) (lf 5973155865) (lf 5973155865)) (node (lf 33538661834773) (lf 8265105211006091182126) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 1022435872735952918) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 7674593214670058078230) (lf 1974511) (lf 1974511))) (node (node (lf 105014032031895) (lf 12483338298) (lf 105014032031895) (lf 105014032031895)) (node (lf 102816351084699) (lf 123151745450038) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048137830297584074776) (lf 1022438072832983078) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 936853186835775550) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1253521) (lf 3293463) (lf 8117450199120411656248) (lf 1253521)) (node (lf 401449) (lf 102265185058870) (lf 401449) (lf 401449)) (node (lf 13490512067) (lf 1117019159478976596) (lf 13490512067) (lf 13490512067)) (node (lf 15101321437) (lf 990879888347725836) (lf 15101321437) (lf 15101321437))) (node (node (lf 14027202705) (lf 3342673) (lf 14027202705) (lf 14027202705)) (node (lf 97318524477583) (lf 8855274919476792344620) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1022425976460066828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 738678309751390228) (lf 892971) (lf 892971))) (node (node (lf 1270064576834265106) (lf 3408255) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101716973625493) (lf 139649654702126) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 137999850668070) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175177905) (lf 936836693758705690) (lf 16175177905) (lf 16175177905))) (node (node (lf 1319071) (lf 688135) (lf 1319071) (lf 1319071)) (node (lf 12685058221) (lf 15435874358) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1130517868027969592) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712114393) (lf 990910676015480920) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 548883) (lf 2089201) (lf 7969849213937586257956) (lf 548883)) (node (lf 55528894308389) (lf 1080989263955099748) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819341473) (lf 126456320278586) (lf 12819341473) (lf 12819341473)) (node (lf 1810525) (lf 1130525565012131902) (lf 1810525) (lf 1810525))) (node (node (lf 13624369291) (lf 3506479) (lf 8117504245614475083838) (lf 13624369291)) (node (lf 11745452195) (lf 1294420) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 8412724223781565628506) (lf 14027399367) (lf 14027399367)) (node (lf 843875) (lf 7010609501709550452748) (lf 843875) (lf 843875))) (node (node (lf 46732801155093) (lf 3244383) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 136350985551916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071978771065159878) (lf 1022438071222370318) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859755) (lf 8117360107336654782484) (lf 1859755) (lf 1859755))) (node (node (lf 14832378011) (lf 11543085063) (lf 14832378011) (lf 14832378011)) (node (lf 66524279136309) (lf 117659824472116) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110882003) (lf 118757994029144) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 891803996422455334) (lf 2056419) (lf 2056419)))) (node (node (node (lf 172037) (lf 3178761) (lf 7969930279830390702118) (lf 172037)) (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97322144410151951708749891) (lf 8486529206778466173004) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025195735) (lf 1130524466708447312) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1215980696489771014) (lf 3440955) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 97318390292621) (lf 1144037461258649696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794251) (lf 136354475212896) (lf 1794251) (lf 1794251)) (node (lf 9003074083391570215076) (lf 738678309348737038) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 118208171532435) (lf 3391851) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 837765193840148526) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 124805308399638) (lf 14027432137) (lf 14027432137)) (node (lf 15906676909) (lf 7010456384819777716246) (lf 15906676909) (lf 15906676909))) (node (node (lf 14832607373) (lf 1144013270325116980) (lf 14832607373) (lf 14832607373)) (node (lf 34638710399003) (lf 131953475846196) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 1022424878559035428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 972878685319921720) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 204817) (lf 3293455) (lf 7969876242132420296752) (lf 204817)) (node (lf 1035920284480454790) (lf 95668115505198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 918844288368394372) (lf 14362001492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9371954918371161194654) (lf 720658413146783756) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5435957263) (lf 3211591) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 9371729710346070769708) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 1022399588180606988) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121016361) (lf 7674638246268285353998) (lf 8121016361) (lf 8121016361))) (node (node (lf 14563877015) (lf 3252619) (lf 14563877015) (lf 14563877015)) (node (lf 31339638464533) (lf 9371909855430677545006) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 124805308432410) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 6936804516513626652694) (lf 16040911023) (lf 16040911023))) (node (node (lf 122608365592731) (lf 13690830853) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224218816401005428890) (lf 139646433132598) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 1130507971886301232) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 891820489096872004) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646745) (lf 3277083) (lf 8191345261806441168952) (lf 1646745)) (node (lf 12416524455) (lf 126454441230390) (lf 12416524455) (lf 12416524455)) (node (lf 14430036163) (lf 16643981396) (lf 14430036163) (lf 14430036163)) (node (lf 123710025179297) (lf 6936714439023520940044) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 7896125292435443646508) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415751) (lf 1022438071088152588) (lf 14027415751) (lf 14027415751)) (node (lf 909355) (lf 855771900063236116) (lf 909355) (lf 909355))) (node (node (lf 12550660251) (lf 3539327) (lf 12550660251) (lf 12550660251)) (node (lf 9002857885867424759956) (lf 7896044232040197341236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 101165807984696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 7010510430214329516058) (lf 958547) (lf 958547))) (node (node (lf 1319065) (lf 1035945570965700694) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 16643981366) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1130525564609478712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040507) (lf 6789194542823244169252) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 2040033) (lf 6789194543922755797030) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1080990363466727526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564849) (lf 139650460008506) (lf 1564849) (lf 1564849)) (node (lf 53332555767885) (lf 1022438074846249028) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 9887652990688889487364) (lf 3244337) (lf 8191345265104976052286) (lf 9887652990688889487364)) (node (lf 12550758539) (lf 1026938373388664918) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 9371972930014716657754) (lf 14564335817) (lf 14564335817)) (node (lf 1892579) (lf 7674728317161321299980) (lf 1892579) (lf 1892579))) (node (node (lf 10268876947) (lf 3440993) (lf 10268876947) (lf 10268876947)) (node (lf 11879702701) (lf 7896017207143898185774) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065127054) (lf 1022407285298987028) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224444023323630321834) (lf 7674674278363839266836) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12684845197) (lf 11677319173) (lf 12684845197) (lf 12684845197)) (node (lf 11511025036863824265240) (lf 9371927873127721943092) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110881943) (lf 124809335013468) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 999890387479543846) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1220741) (lf 3293449) (lf 8191345251910836518950) (lf 1220741)) (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 8855473095452583051340) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 1022438076188426328) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 96216999387275) (lf 3178813) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577765) (lf 1144039660281905252) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 131956697071716) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 846764700405825550) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 963857191877664902) (lf 3375473) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550840499) (lf 102266258800686) (lf 12550840499) (lf 12550840499)) (node (lf 16174948553) (lf 1022413882503069718) (lf 16174948553) (lf 16174948553)) (node (lf 7584211047) (lf 855771900197453846) (lf 7584211047) (lf 7584211047))) (node (node (lf 990895282853200012) (lf 1089590) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 94905178124558541550665770) (lf 981886979388424246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 1022413883576811558) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 882808891795603516) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1187975) (lf 3227925) (lf 7010609525898806263864) (lf 1187975)) (node (lf 2751782949) (lf 11678236718) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 1026943867054456916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690018385) (lf 747685508469276684) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731956877) (lf 3342663) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169894) (lf 8043591158634331406380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 137999447851020) (lf 130306960662733) (lf 130306960662733)) (node (lf 8120999977) (lf 8117423154432903200782) (lf 8120999977) (lf 8120999977))) (node (node (lf 14563942553) (lf 3449251) (lf 14563942553) (lf 14563942553)) (node (lf 93091568007182266614972436) (lf 123156980039726) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 1022431474957811738) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7969840199041750106134) (lf 1974385) (lf 1974385))) (node (node (lf 7010483411371519295630) (lf 123154362794068) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1423171021246464044) (lf 14362001462) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1117012018962432152) (lf 1022431476434206768) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147481) (lf 999906880153960516) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1812045835) (lf 3260709) (lf 8191210156016643063868) (lf 1812045835)) (node (lf 828759099802173604) (lf 963872585442574394) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466154191170060422) (lf 8412697199984778100822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101305049) (lf 8191093036038052151308) (lf 15101305049) (lf 15101305049))) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 11543412780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1022399588314824718) (lf 16040730823) (lf 16040730823)) (node (lf 614443) (lf 990879888884596756) (lf 614443) (lf 614443))) (node (node (lf 12550627467) (lf 119857371734106) (lf 12550627467) (lf 12550627467)) (node (lf 34638441930803) (lf 9371783757939645825076) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400518164) (lf 138001327063100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811059) (lf 747687708834709540) (lf 811059) (lf 811059))) (node (node (lf 1335331) (lf 14362402902) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 9371864826031473524794) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610379350219) (lf 1130517868296405052) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056411) (lf 8117360116132747804708) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 6936804525309719674918) (lf 1204363)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548465) (lf 1035940071327039564) (lf 1548465) (lf 1548465)) (node (lf 15101305037) (lf 1022435875957178438) (lf 15101305037) (lf 15101305037))) (node (node (lf 11610988683) (lf 3473717) (lf 8191327255104513048646) (lf 11610988683)) (node (lf 26941055082509) (lf 1144031963700510806) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 139652607492186) (lf 5167996939) (lf 5167996939)) (node (lf 7315693605) (lf 720657313769357326) (lf 7315693605) (lf 7315693605))) (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 918829986595913774) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395921) (lf 1022420479438716948) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194605) (lf 7231970434992514236436) (lf 7584194605) (lf 7584194605))) (node (node (lf 12684894357) (lf 98965106884660) (lf 12684894357) (lf 12684894357)) (node (lf 12416622745) (lf 8855464075059188760628) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 138003608764510) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131109) (lf 882802294725836848) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 122887) (lf 3244301) (lf 8117396151526836600880) (lf 122887)) (node (lf 88858040197222780681601030) (lf 918828892587393068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 131955086458956) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 1130525567025397852) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 96217938911371) (lf 3309887) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 16107421808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140421) (lf 136354877866086) (lf 51132727140421) (lf 51132727140421)) (node (lf 1108012517094375590) (lf 972865489972428814) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3825410071) (lf 3482023) (lf 3825410071) (lf 3825410071)) (node (lf 12550824083) (lf 1116988373153251374) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 1022425977131155478) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 999887088273571862) (lf 7449927727) (lf 7449927727))) (node (node (lf 88521357615247) (lf 963872580610506757) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124557991190806554) (lf 12482723894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769429) (lf 1022425978204897318) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800631) (lf 990895282852692028) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1187973) (lf 3162391) (lf 8117414170323392626744) (lf 1187973)) (node (lf 3288670245) (lf 98966650388532) (lf 3288670245) (lf 3288670245)) (node (lf 12027736542807803314182) (lf 1035953265466703956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1585320401457348688) (lf 855771899526365196) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10805715085) (lf 3490125) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 837764092583657516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 828739303894351884) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282196226605658472488) (lf 8117540248023215046670) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995749) (lf 126455514972206) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 1130525562596212762) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 8117504223624242528278) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140627843072142) (lf 136347495596039) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548475) (lf 1144037459110920246) (lf 1548475) (lf 1548475)) (node (lf 52233044189211) (lf 1022438073504071728) (lf 52233044189211) (lf 52233044189211)) (node (lf 8120901689) (lf 999907979665588294) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 9597722763) (lf 3260711) (lf 8117504244514963456060) (lf 9597722763)) (node (lf 3020251147) (lf 1144016570537721914) (lf 3020251147) (lf 3020251147)) (node (lf 5973286983) (lf 8486529212276024311894) (lf 5973286983) (lf 5973286983)) (node (lf 15101304993) (lf 7010555458514021908492) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403111059) (lf 3342681) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959233624260750) (lf 9371909854331165917228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1022407284896333838) (lf 16040730767) (lf 16040730767)) (node (lf 2056429) (lf 7010501419716539875348) (lf 2056429) (lf 2056429))) (node (node (lf 102815008776331) (lf 1294471) (lf 102815008776331) (lf 102815008776331)) (node (lf 65425170178103) (lf 1008905279020630068) (lf 65425170178103) (lf 65425170178103)) (node (lf 65427317923927) (lf 107762877751364) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056437) (lf 855774099891798052) (lf 2056437) (lf 2056437))) (node (node (lf 11476967587) (lf 1144034161046044762) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 1144016568389894202) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 1130525564877914172) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902529086) (lf 7231952429390097743908) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 286731) (lf 9408965512754617893054) (lf 7674692301558441803812) (lf 286731)) (node (lf 8338730055520019054755) (lf 15033475168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 123157785346106) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956933029609626) (lf 1022438074443595838) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 11476787339) (lf 3457325) (lf 7969876249829001691198) (lf 11476787339)) (node (lf 11611234467) (lf 117658348077140) (lf 11611234467) (lf 11611234467)) (node (lf 663625) (lf 136353804124246) (lf 663625) (lf 663625)) (node (lf 8302034753247350751392) (lf 7231952416195958210572) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 8855473077860397006892) (lf 62125695688721) (lf 62125695688721)) (node (lf 14966907023) (lf 1022425976594284558) (lf 14966907023) (lf 14966907023)) (node (lf 1958091) (lf 6789194534027151147028) (lf 1958091) (lf 1958091))) (node (node (lf 10805797013) (lf 1080958476085460999) (lf 10805797013) (lf 10805797013)) (node (lf 93696104730988573316399126) (lf 8043744285419708792884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 114359947518032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 792724804620124198) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597603) (lf 3514795) (lf 7674701309857208188966) (lf 1597603)) (node (lf 125906229469349) (lf 16643981317) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 117661435084876) (lf 1450145) (lf 1450145)) (node (lf 69825498701911) (lf 1022435876628267088) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13758734477) (lf 3309881) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651596) (lf 14631026778) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 8855473106447699329120) (lf 14698520779) (lf 14698520779)) (node (lf 1099008066820260004) (lf 6125012664882062114830) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10256777044238889312262) (lf 3178857) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16174686353) (lf 1116988373153005614) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226405969936) (lf 1022438071625023508) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177933) (lf 8117423157731438084116) (lf 16175177933) (lf 16175177933))) (node (node (lf 12684796045) (lf 12080021509) (lf 12684796045) (lf 12684796045)) (node (lf 16711622809) (lf 9150620987438333214772) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 1022418281489170468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852433461) (lf 846777895753318456) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1237127) (lf 3211535) (lf 7969849220534656024624) (lf 1237127)) (node (lf 127005338427555) (lf 95668115259438) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907571876035) (lf 1035945568885194836) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038111) (lf 6493920523659648335884) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 783720896786710572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 138003205611608) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584145481) (lf 6936723447322287325198) (lf 7584145481) (lf 7584145481))) (node (node (lf 10268893333) (lf 3473779) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286629) (lf 8855401021365870575662) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1022438071759241238) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 8117315072439892623382) (lf 16175194287) (lf 16175194287))) (node (node (lf 122606218076311) (lf 12483354682) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227824150620029098) (lf 125351037141046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297449857048) (lf 1022418282294476848) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130791) (lf 972881983854805054) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1384593) (lf 3326231) (lf 8117504242315940200504) (lf 1384593)) (node (lf 466985) (lf 112160789856310) (lf 466985) (lf 466985)) (node (lf 14430052551) (lf 15435874388) (lf 14430052551) (lf 14430052551)) (node (lf 123710025212065) (lf 999887087602483212) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7674638256168252850316) (lf 3375445) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015240155279) (lf 102266124582956) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 1022431474018287628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909411) (lf 792721505279934484) (lf 909411) (lf 909411))) (node (node (lf 1270064576834265098) (lf 3441023) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 134702591025301) (lf 981883680853508148) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076821) (lf 96767761473584) (lf 51133264076821) (lf 51133264076821)) (node (lf 16174948529) (lf 972865490777735194) (lf 16174948529) (lf 16174948529))) (node (node (lf 15100813471) (lf 1106004) (lf 15100813471) (lf 15100813471)) (node (lf 1548469) (lf 1144040757645852726) (lf 1548469) (lf 1548469)) (node (lf 50033349713947) (lf 972878681226281016) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114361) (lf 999917875270238296) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 548899) (lf 2089185) (lf 8117423166527531106340) (lf 548899)) (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564861) (lf 131953878499386) (lf 1564861) (lf 1564861)) (node (lf 53332555817045) (lf 1022425980218163268) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 7453250302387237781643) (lf 3522863) (lf 8191291221909447508030) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 139648580960340) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 123159932829786) (lf 14564270279) (lf 14564270279)) (node (lf 811075) (lf 7969840193544191967244) (lf 811075) (lf 811075))) (node (node (lf 10182836929063844724740) (lf 3318163) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11216124826914795126800) (lf 139649520484396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 999913480043151502) (lf 1022399588717477908) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056395) (lf 6936804515414115024916) (lf 2056395) (lf 2056395))) (node (node (lf 10403094669) (lf 11543830572) (lf 10403094669) (lf 10403094669)) (node (lf 66524279136297) (lf 9371909858729212428340) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441748119) (lf 124809066578008) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 936839992696242214) (lf 2056403) (lf 2056403)))) (node (node (node (lf 303109) (lf 3211529) (lf 8117504232420335550502) (lf 303109)) (node (lf 8412526037914533249156) (lf 1144050653720461432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 8855464088253328293964) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 1022439175163199568) (lf 15101321435) (lf 15101321435))) (node (node (lf 9961448974183116652550) (lf 3473723) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 95119232770189) (lf 1035953269224816740) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 9372063005305799114848) (lf 1663115) (lf 1663115)) (node (lf 1892455) (lf 747685508603494414) (lf 1892455) (lf 1892455))) (node (node (lf 711652314142883974) (lf 3441003) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 8264979110216524578862) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 137999447932950) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 747685509140365334) (lf 15906480301) (lf 15906480301))) (node (node (lf 846764701211852940) (lf 117656804573238) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064487963) (lf 136351522422836) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798001593970114710) (lf 1022425978070679588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 990893083829436472) (lf 2023543) (lf 2023543)))) (node (node (node (lf 335889) (lf 3326223) (lf 8117504237917893689392) (lf 335889)) (node (lf 1035923583082487942) (lf 1035923582410866734) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412634141899923931268) (lf 1144031961552699476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3227975) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994319) (lf 7527082324569524437036) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 1022401787203895308) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121098341) (lf 8117360104038119899150) (lf 8121098341) (lf 8121098341))) (node (node (lf 10805780629) (lf 3375481) (lf 10805780629) (lf 10805780629)) (node (lf 33538661720085) (lf 119858445107246) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151123) (lf 137999447965722) (lf 5839151123) (lf 5839151123)) (node (lf 2089199) (lf 7674674279463350894614) (lf 2089199) (lf 2089199))) (node (node (lf 105014031999119) (lf 13691297868) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 1035945568885194806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 882802290632196144) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 936856485370658884) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1646761) (lf 3391779) (lf 7231979464182001549372) (lf 1646761)) (node (lf 11879653541) (lf 131951999451190) (lf 11879653541) (lf 11879653541)) (node (lf 15503777987) (lf 1144050653250650196) (lf 15503777987) (lf 15503777987)) (node (lf 15101321425) (lf 7231862344203410636812) (lf 15101321425) (lf 15101321425))) (node (node (lf 3422724115) (lf 3490133) (lf 3422724115) (lf 3422724115)) (node (lf 105015105904783) (lf 112161729380396) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966989003) (lf 1022439170599796748) (lf 14966989003) (lf 14966989003)) (node (lf 811083) (lf 882793497827508244) (lf 811083) (lf 811083))) (node (node (lf 14698143899) (lf 98966650789940) (lf 14698143899) (lf 14698143899)) (node (lf 9002839869819446395028) (lf 8043618184630142189620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 124806919094328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 7010555466210603302938) (lf 974947) (lf 974947))) (node (node (lf 15100813465) (lf 1035945571099918422) (lf 15100813465) (lf 15100813465)) (node (lf 34638576148527) (lf 1144050653250650166) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584816600607743361050) (lf 1022424880169648188) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 6936768495413189017636) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1138823) (lf 1974497) (lf 6936768496512700645414) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 15435874309) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564833) (lf 963882476215369804) (lf 1564833) (lf 1564833)) (node (lf 123709890977997) (lf 1130524465903140932) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 9887797105876965343236) (lf 3309873) (lf 7969930296323065118788) (lf 9887797105876965343236)) (node (lf 6862972516324592599178) (lf 1080981568917209174) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972891882211819716) (lf 126458467762266) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1859779) (lf 8117459182130410602508) (lf 1859779) (lf 1859779))) (node (node (lf 12147925139) (lf 3490145) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849709) (lf 98967723868206) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978770662473870) (lf 1022408384810631188) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 7969822183543728963604) (lf 1941613) (lf 1941613))) (node (node (lf 14832328845) (lf 11678031918) (lf 14832328845) (lf 14832328845)) (node (lf 11511308765289750265880) (lf 123157382692916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441649815) (lf 138003474546780) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 828759099197292592) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1351813) (lf 3326217) (lf 6936804530807277813808) (lf 1351813)) (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 1130524467245318232) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938927759) (lf 3244349) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 1117019162029260902) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140427) (lf 136354743648356) (lf 51132727140427) (lf 51132727140427)) (node (lf 1108016365720846534) (lf 855771899660582926) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 963857191810515078) (lf 3408241) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170915) (lf 112161863598126) (lf 12148170915) (lf 12148170915)) (node (lf 16175079633) (lf 1022420479572934678) (lf 16175079633) (lf 16175079633)) (node (lf 8523751535) (lf 936836693490270230) (lf 8523751535) (lf 8523751535))) (node (node (lf 990895282450497676) (lf 442375) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 94905178124558541550665754) (lf 1008908577555300406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 1022418281623388198) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 891816091050360892) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1253511) (lf 3277077) (lf 7231970454783723536440) (lf 1253511)) (node (lf 3288670247) (lf 1144009973467955246) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1035951066443415636) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 792721504743063564) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10805715087) (lf 3375437) (lf 10805715087) (lf 10805715087)) (node (lf 91277957880799342247591950) (lf 8412526040109193527340) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301325) (lf 1022407284762116108) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121098313) (lf 8117450176030667472910) (lf 8121098313) (lf 8121098313))) (node (node (lf 14564139161) (lf 3473785) (lf 14564139161) (lf 14564139161)) (node (lf 93091568025196665124454420) (lf 9371954891426951331886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1130517866014703642) (lf 14430134467) (lf 14430134467)) (node (lf 7584211025) (lf 7674701301061115166742) (lf 7584211025) (lf 7584211025))) (node (node (lf 8191075032088930599054) (lf 125353386082388) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 173726931255340) (lf 1144031961552699446) (lf 173726931255340) (lf 173726931255340)) (node (lf 9150593986187843141784) (lf 1130517867491098672) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147449) (lf 936857584882286662) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 2885787659) (lf 3309861) (lf 7969876248729490063420) (lf 2885787659)) (node (lf 1400875) (lf 1008908581716361274) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 119861129461846) (lf 1646665) (lf 1646665)) (node (lf 123709890961569) (lf 7969741114352389636108) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403094675) (lf 3178841) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 8043744281021662281772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 87970460491790) (lf 14027382927) (lf 14027382927)) (node (lf 109412288176133264657432618) (lf 999887088139354132) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14698111115) (lf 131951999639664) (lf 14698111115) (lf 14698111115)) (node (lf 31339772796951) (lf 8412634130898297126964) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 104464342868030) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 792723705108496420) (lf 679987) (lf 679987))) (node (node (lf 2617548835) (lf 1144031962022789206) (lf 2617548835) (lf 2617548835)) (node (lf 1432213954964668462) (lf 1008908577555513402) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 122610379350171) (lf 972880880249536572) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056379) (lf 8191147092427720228900) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335435) (lf 3227907) (lf 7674674288259443916838) (lf 1335435)) (node (lf 125905692565667) (lf 16107044869) (lf 125905692565667) (lf 125905692565667)) (node (lf 1548449) (lf 1117004865827668044) (lf 1548449) (lf 1548449)) (node (lf 123160135155916) (lf 1022438074980466758) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 13758472331) (lf 3408183) (lf 8117540284307098763344) (lf 13758472331)) (node (lf 33538393350157) (lf 1008926173902405722) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521091) (lf 8486529217773582450784) (lf 6107521091) (lf 6107521091)) (node (lf 7852564549) (lf 8117234003248553295886) (lf 7852564549) (lf 7852564549))) (node (node (lf 47832447000599) (lf 3457381) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686313) (lf 95663149203502) (lf 11879686313) (lf 11879686313)) (node (lf 62127843418129) (lf 1022424877485293588) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693645) (lf 7674692292762348781588) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832378005) (lf 963869282075574277) (lf 14832378005) (lf 14832378005)) (node (lf 16711622837) (lf 9150611980239078457396) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 1022408385884373028) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 936845490254381104) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 188423) (lf 3260685) (lf 7010609521500759752752) (lf 188423)) (node (lf 88859811084653856798556166) (lf 94568603877420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 136353133035596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 720654015100207116) (lf 17114587355) (lf 17114587355))) (node (node (lf 10671480971) (lf 3350935) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486564) (lf 1144046257351671920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 139653412798566) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 990879888481943566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5972893719) (lf 3506545) (lf 5972893719) (lf 5972893719)) (node (lf 837768498751226002) (lf 11677630510) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085556881) (lf 1022431474689376278) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 6936714444521079078934) (lf 8523735087) (lf 8523735087))) (node (node (lf 88521357582479) (lf 963872583899070522) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399648923) (lf 1144016568389681206) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865689) (lf 972868785621631014) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 999902482107449404) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1253509) (lf 3211543) (lf 7674701319752812838968) (lf 1253509)) (node (lf 3825541157) (lf 1080962877219536948) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 1117018059967332436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457315920) (lf 891800696545394700) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11879456909) (lf 3178833) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510375) (lf 1035922479140749356) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 1022418279878557708) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196226605524254760) (lf 8191345238716696985614) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 50031738707979) (lf 3416479) (lf 50031738707979) (lf 50031738707979)) (node (lf 103915996995733) (lf 131953073193006) (lf 103915996995733) (lf 103915996995733)) (node (lf 981902380672499858) (lf 90170691706916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194321) (lf 8191327228716233981974) (lf 16175194321) (lf 16175194321))) (node (node (lf 8191210140077751713934) (lf 136348502523988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665325) (lf 1035953265466703926) (lf 103916399665325) (lf 103916399665325)) (node (lf 51133398278171) (lf 1022420481854636088) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466033208) (lf 972891879459455056) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 10403029131) (lf 3309863) (lf 8117540273311982485564) (lf 10403029131)) (node (lf 3959808043) (lf 112160789921868) (lf 3959808043) (lf 3959808043)) (node (lf 598087) (lf 125358687682646) (lf 598087) (lf 598087)) (node (lf 15101272273) (lf 7231916387398939181068) (lf 15101272273) (lf 15101272273))) (node (node (lf 12013723795) (lf 3359067) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 14966939847) (lf 1022408384407977998) (lf 14966939847) (lf 14966939847)) (node (lf 1941707) (lf 7231862348601457147924) (lf 1941707) (lf 1941707))) (node (node (lf 120409073901723) (lf 810742499852582956) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 1026919677798547508) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 124807724400708) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 936838893184614436) (lf 2007267) (lf 2007267))) (node (node (lf 12013838499) (lf 1026943869269082208) (lf 12013838499) (lf 12013838499)) (node (lf 12819226783) (lf 8412679170193105797178) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 1022424880303865918) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902398014) (lf 7674674287159932289060) (lf 14093884496544902398014) (lf 14093884496544902398014)))))))
set_option maxRecDepth 524288 in
private def p36742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4856385808f22a9484e00e855ea42306e40d9807f0151483e022804905ed48363f787f11809482e390820f0545482655592078c4a2a9a902c7ef0fda3272901c7c90e8a465e34a9196a4031a64386822f058147fe345868d196547f63dc87bb190547ee39f873b16b947e67e986a11f0547de25780bf011d47d62478493087147963a284a30a25006e02c801b045d23061cf8368916722cc46091e4a3e70c8c16351f1828244a27f5c32305120b0279fcff91e7e0dfc7f551ef913a221e49e8886a16f09fc85b51ed8a9a18a42f5506f8d4241ba8f5c6290ff547662b491d8a3d30cfc3cc51e78fe209fc1f783b4a3cb25b48b251e3806a00dc19a83e106e1247e48f893d1139475e44588aea1cf439c3bc409b80a6475c04d51e18e821ae247fc8ff12c6244432c46a58d261ea435251df927a247a418c94d1062014a8dad1b500a546de02991b704210b8e171824aa3bb16442cb81dca3b723dc42ec95b10b9250e4af89430ef120ce4198052a3b3476408890fb91f2214e4ae8852907720ec87d8312a3b312042e351d7a37e20ba426c897121e21328eac0eb0245474e8e991d51856184c62c51d58c1e184461051d3991e30a430a8c52a3a3053409751cf9962323c3148c7aa39b0fd459a51bb977a46ec5f851cb8f721f045f851c9865e0cc45b451c792ce22864aa88a0a38b187c0dc51c38f4a25164aa89450ef121164ad8844a3830fbc5f848e191c246fe4ae883aa37b0fc48ddc3f3165131d63128c74a373239c2b751b790e220ba419c833022224cc42b51b5906225344714873929a21ca8d9c0db00e146c60ab8070a35f0c9c1928070a35b0c5c8d5c74705f146a612e8210a34f462c30487150aba156c14591a5850e00a286ac16d21a9468e0c581991f91468619e833b22b1467e45988c1121146763f883f1122d23d64aa88f4a33703940385199918222ca492c93d124944e63f883f12271465e23986b6a32b153431185e8a327455438a519187ba05e48bf518f87ba45fa8c6c7b90e761fea8c5c70b0f2618228c4c4ad0e29461e3a98714a30b14c428850a989461382852c7f7214a0f34854833b067a4572434c95b10d1449e8938052a14b1fdc3898293052a4292453c90f114d460e2a68588a3031cdc3fd493192621bda8adc7f70f2e0cec19e915b0c1545fe3fb828f07f20f2a8bec0c30a2545ee2978686a2d345a447a51778e5e45da8bcc28907c645de05382c2a2eb258c47f48018fda200248bc7bd0ffd209e4138916a2e703f409b51718e6e1ef43fd516f8b6616222e9c2ff0851173e2e7806d0ba545b63fb8409100d16b63fb817f22a5169e2d687890b4d1ff639f87ed0f7a0fd43fe516b8e8a1c528b4c95512cd459e25784ab005145963f687b90e761ff235ac68d0d69458e34a874b08e61f3c35f516184d21a9a8afc6950d32092a495d0ad0ff520ae415892b0ded241e41389069203257c480515d8966456e2588028a2b312a42528028a2af1fec412c8251201248e4918966a2ab1a5c34c8028a2a7155431e860a91b724f446d515192c224d28a7c72f221545362a486130bd1452e39b91498fda1ff28a3c72b0e2945161018250a287030c147840505f1223e349872d221520a6414888e92472554491514184fe0b5289fc27906060b52496c92d0ded44c6401913105a944f619182bea277029c162513986620ed289bc27f06620ef289ac5470b0d1fee3f687fa911724f444551338fda09fc1f982dd100644c6445893d12d144be124874d049944b607a811aa2570124124874d21d944a61cb8053114a449e499883286e700dc13481fb045d0da61b4878306e54496024826b05c609220b3c5550c0905960b3800502c903e607d80f90f31448e19a83c6a2431e2c3cb85a4a23f16342c98798a23b09941338f96a23704142ff855e88fb11f42428fd6a23300d40a88070a22f07ec116511588fe3f0a889c26b04d20afa7e6c47f09063f32175c2eb078644461008296a21f121c2418fcea21b122c24684e0a2171fdc1448714a2131d2c883c4a30e293dd612d82611ee943de02490f6a20b01241368070a207098c1ca5101831e065477550ff8c021c5287ec4a70e2943ee4ae8892a1f301a4033805521ef09340138474a1eb1a543f987cb0f3143ce0c3818b06e143c60cd81a106e143be20984231f3521c64ae8870a1db09a402481fb049943ae024826b049d232e4ad88ca8a7714ec03850e9874a0e9c03850e7928a255445650e587f6435a871c0650ba143862a385b30b0d437e3a985169153258c45450dd8fda0cc43de83bd21721ff286dd0c10cb120964128964a147428c30550d988da00a286bc7f721ab0a241ed83caa1a7030c17c43b98fda0fcc39f827f100242e41dc50b58d161e9439090b4a19b1fd430d90cca1a30cd41b850cf91fe152421e882b11ce15b2866c16f0c8212b430350cb8d261a92864c861129a2122863c7f5094e1822862c0c303b5430e1cf836ca183258448850bf889200a285ec7f50aaa18e42568602a1771fd42aa8639095a182a85cc9651157257c45550b7865e0ed285ac20f0d4542ce1c687dea1631fb43ff8965104a240424d8723215e1dcc2f450af8fda1cfc13c87fd215b1bdc4b2892d92be24b2855c33b049925864b18960a15318243cb83cca14f18542b650a58c12428e2ad855d0051) (ReplayFast.packedGroup 6 0x1ea493852bf8dde17a295ec07d00514a3e3a8928ea5771f1c35f4b5b8e7e2d6a955c3f9255516262da8588a57316d42b652b7828e04ba95ac2290d4d4ace3e786b8a5630cd41e452af852a0f2a956c27910554aae147926ca553029c3978285062a0b0a953c13722e603fc1e452a590622122951c06f00d61762950c11900e145be2a3916ea1871eac861529f8e260b0a94ec14d0269464e136824e8787060c0c083c323254a6e37387faa5331d3c403529780ca150a94ac33506d94a4e2568602a46b0f8c91a5291882a201a947c401100d4a36429882ca51708a4944c72d0d594a1e03285d8a50b05e48525283894e499a940c17924ed49fe13d832f077549f63dd85b30ffe49ee860865aa4f30a241e35277894e186c30451b5866a1e62293d1b50a4d49d6144926ca4e7087415f514d894e4532938c7c7249d49be239850ca4db0f64891526b88661132934c3f92459499e39780a709cd49963d38944a4c70bc435f526192c217a437587faa4bf115c2c3525d8f46151c2b688e711e2496e2c384570d6d496648385eaa4af05e41e6524f8d6e1af437c874d22c345849278248a4ab1d3435b525383fe08aa928c17907ba4292927c1fb0d4d493638f85b30f46151c30a924b887a15b426288db11d949263ce854d0b6a44da923c9010bd1491621f88bf00a5490e0448510a4831cac22590caa47f250c4b2523d851e0bf291dc907118544de21e9136a47302140625237829604ba91ac289079948ce1f083cca4630be417d828d049948be44b882ea45b0a3c1e3522b8d663e42914c82f112e0c4289bc613226e24ca913c22906d548964b289011265429e21e85b30a8e1e8c853520190ba20828f9c31b063201c28f6c611093625228eac611232946a62b691a791de248289fc4ad227d465624d85e8a29b185c301513f8c32180a89dc26f04650c86190831f00e144de2b688eb120544ce07e812e862720bc44b8312a26309fc1de511b8d26432c354877d0f5a09bc38a82ab0455440647a85868a1f1c1c28750ef885e11d286ec9070bd124ce24d8932813700ac04d50b78fea469a851c7ed2261022602280889fd71a4c90049638fea428a4afc73f226525761f890dc92b71fc485b4955807e47524a9c72923e525363948fea85c70124171494b8fda47b24a4c7ef2329251e01791a892831ce489f493d8e5e44ea49dc3ef226d245e3f6891692671fbc8a6493183124402497c58d2235246621290ee821f00b40874217805e085a109c02f042508560178214842300bc108443f806210fa220c031088102660158098812b00ac04a40978056025a092c03f0249048e01f8122824f00fc0934121807e0482057c03d015d02b601e80ac816700f405940b1807a02c211fc041047d09060208240847b010411e4113805a044a221c031088508660178218822300b4088445d8086117222fc04308bd116e021845a88c7010c2314461808611823ffc7ed0ffd07e64af81f891d3257c474483792c620da41ac963106923c64b188f0802324cc008487d926621f243ac93310e920fe499883e909724cc42548d19266234240fc94d103d21ee4a6887a90c325344304855929a2152467c94d119d23be48c88ee91bb246446e4929927a24c2216c93d0859247649e893a921f25544a9489b92aa226a475c95511d523264aa891c917f22fc46448fd917e23f2472c8bf11c9235645f88d49217243c49448bd921e22f245dc90f1175225e487889690ff243c43f4877921e21da40ec95d1039231e4ae88c69037256c40d48c592b6242a43cc95b10f11de64a58778918725243bc486f928e1de241bc9410ef11bde49786f6885b23142164835918610b20fcc86f03f1014e41b8052905f20d4029482d905e014a410c82d00a5004641080109047208c008481f903e004240ec81d0021488e21e871f0f46132404882c52443082435143b58fe20ed21dec7f107790ede3f883b687771fc41dd48038fda200a2f6c7ef0bd917c63f785f08bd31fbc2f445eb8fde17aa2f7c7ef0bdd1a8e34586a2a3eb1a5c8fa51d1808e47428f0c69523c1479629891e4a2f31cbc8bc50d58fee43528d6c285235945160249144a25709a4895512f809244ba8b0c69322c144b601a912ca2871d4c8a15173808e45ca8a9c7f522a5059e3fa8166a2471fdc891511784d2445a175c08b05d50926024824884970124125424d80920932128c04904a111d60258474900f1fcc403424f8092093a116c037045942ae02490aa8c0f1fd430346058fea18121e7c7f7079d182e3fa860a8c071fd430146098fea1822103c699040d10e634b84388d7f1a5435f4131808e04c2099c047026504de0238136826b011c09a40c5808a0312054c0330151046e01a811a825f011c09746a78d261a9a355c6930d551af634a86bc8d771a5435d46b98d2a1ae235bc6950d6d08ae01b822a846700dc119422f806e08ba118c0370461113e01c844e889b00e422644538072114a228c03908a1115601c8454878f1fdc1e343c98fee0f221e5c7f707950f363fb83cc8d531a4c35446ad8d261ab200dc0370035462e3fa918aa2bf01248af481b90360042044c0c5010e022438a521f80a6043c429882ea43b11d434b84350f31486e3cc810724294866386829505261e6490bc5570ab200a290ac70d242947660a1803123b1)) (q (ReplayFast.packedGroup 6 0xe62a1cc075012950de3498699263950d60a985d89757034c0658d08974f2eac5d35433869e2dfaa18d4311a3a0d1c68a543186920d346d4542f8cf24d5aa16c26104b6367aa15c487090638428dbc1f7236d4cde4299336a853136c229542786ca329a67fc041007a33faa03c75b280d36d6132825b1b6950262479408a84b363c6cd86551b11508e69085811a1d508607691d8a83f236c2634c699c561d6c6ee4c1d8d261a546348c5f0d82319260dcc1f183a1b0c60d541d8246476c2e04bab8d822eaa71cc845015d329e34986991c7132866f487dd1c69327e6508c9f0d9e329a650c6c30d8a3282a0dc8a9113150663508d7ea82f010c01f8d3ca82b1a4c34a8c470d863112a09c7870f2616ac27985a8a82315ac5bf540f8172144aa01cd952806363aa06c6f50bdd502e6bf85691b1d17ae311854d0bd53fae349869708a1242e02e806701c203947f5482f921620baa04c6950d2e164423a5407859a0c32a02c37f1a59500e32b8d88a7f300d49fc540189221142221c053117e110a4adc49101c2134c2a148b387e622cc4ad53ff9b4e1a846f153fd849a0bd29abc0e126ad48be917830aa7f70dcc17a520fa41e455271cc271045d388e6b78d61069a34426a5ce231c7216046a553f981ee01fc8aa53f782ee05cc01453f58e6e1ec48a452b58f5a4ad29f9c6f90e020be29f8c203067d4fbe1b993df27db1cb486553eb829a165c09953e9891e17529f3c42f08a14f962568512a7c709b412653e181ea051c099512d828e44b29efc1fb0455405e1689016a627153498953dd86e61ae29edc33b05260f1a9ecc72b08921ab29ebc72f05894f560c192aea0871f1c35b4e919d22402c14e9042a7a71f8c3f38798a7a31c9c29e844509c94f3e3b38428a14b05e430d90a4a79b035c91c53cb808e01140ef53c782fe456c9e353c9a78a0f3230bc4a70c2e181a9e3c17f278a0f3a8adc79722b54f163898293052a258a9e1c7bd22914f06251853124dd4efe2538602a77b09c411953bb804608ba425c84b10d94ee64a787dea76f1d3c325916ca76b0cb43e18836a767008c12453b18c76201a9d7c14b0269456e30584b322b54eb623987cf0b4947ae3dd91eaa75717fc85253a98e5a0b0a2d6c5ad02fe1c4c1e753a782fe0f22884c69522114e968cc896d22914e8e25391528c5b18b40b34893819e0c2c04a91bf11254e868a486ed0769158644d890f128a0d4c2b087dea73f1f3c35b539d87da0ed29cdc92910dd4e669829148a72f477c482539591ba24829c9c32d106d4e4621d84c4a71f09ec1da538d8f160daa9c5c2290e5a0afa9c4c339022e0db29c3c72b21954e1616382c3043a0a2c014538383ca06d29c0c7890fd545468a887faa44310ec910537f82f24df62aa9276a56b1cb495a52198fee48629bdcb0315ea183c57f53798a86036c28b4101826603fe08080ff0f31213e22d88d5109d13ae9b2882089c71be438384e489bf13ac37f84e2899b137c2668714a6ef0cec14983cca6eb043c9b9c39526e3229c42c535188f210ac0889351087d4dbe359823ea6db087c9b5c72d0d4d4da60a5826d07514d9e359823f08c22354440510788a211343959106a6cb217409053638056034441053618e021c4c273486786ca046a28ac8d510cd143e2878514912f1d24403430d905e225c186535f887e22fc421535d80d6175a9adc0e50a854d6603285d6a6af135c2a153558242002c11e53538c364a0a57cc6f90e0e139a579caf30b7a16dc5784af395e616cc57c5351917e216a9a7c47f10614d3608c85d0a6971bfc38982bea6930e6c21453478996136438a53458946139a9a1c67f0a854d0619b83a8a637035498d410382061e6299fc0eb02214cf60759330a67707fc117533984d2092299bc10f000a025299ac67f0bb14cce2bb85d0a6632554997c85f265b214c088532b8bba4c8a88ad115090e3f12994c87710b144560288477222a120c27b8fc11d6e10bc22684b509a639743bac0730ee94c9e8df8846a5ef043c97b8122a64b01cc0574775815a1dd4423532381e2058c091886110d51dd68df80968edf1dbc3ba9321a29242e41da531f895a19043055309a42e4c242d2812d21b14c76137822ea63701f405453198946187493353178aaa16a25a1c62516852e063d187a50f3a2e0298ac54d0a8e314a989c7b50b6e188c2c353118c4e18a464650e7a1ce256a6fecdfd0caa37d2987c0cb1f3d4c3603c80aca61703347584eff805a00c40178efe9b8338743598dc08dbf20bc48586dea613485c2d4530784fe0b62877c48b21dd4c164878966990307dc1084c79856608b263acc8118ea31e2981d0cb248243ba980c80125ff430432e52fd85120f2a97dc5470add4be608792f790a6217a97ac73f10054bce413865aa5e31c7c96952ef886a157a976c49b09914ba689392e8a5d71ec43ff52e991f6170a470c0d10a56238404c52e781fa04c2972c7710dd617a2851c73f21454b8e3a591978f9e465a970c32d12894b7e37a83bca5bb0f6c93c52db87ae22ec41152d9850a0be296bc20f06a14b562a485ea8ea31d442038806a5a710f435152d187c24ac290cc3352432448a967c47319754b368b38714a44f1eb491352cb91d22592964c037006a0da2963d21907994b1629784a324df1d2c93752c38e564b063d690caa4e3) (q (ReplayFast.packedGroup 6 0x122c217872b0899552e3da85b50fbd55260a9811aaa8f012c2388028aa8b1b0465f55438ea60bd2921c7090e1a1c4c9215513aa26180aaa0d0691e3215a4832553f808e01140ee4437886e157aa9ed12123a216baa9dc22b0d4d54e60b683c8aa6f137c273803922b154d63f78549128554ce9e2915b079d54c631b90c4a17f088485f552f8f621eec625517d8ea645f2923d1eb0a9a18a49238964aa5b09fc198823b07060b5444588a2a71b1dec9c65273850e49caa95c74d0d714f260bf93c8aa5303d40985527814e079c0da515d8f2e0ce48ae860aaa4b18c4a91c6192a43547c9fb86050c0e15742598028aa3f156c2588602aa3b129c053951b8e5e13a2a8cc0292a2f012ca7c5515843a081aa89c7930e2954460b6853f866a48d229dc53f0a755436a8687970c05543e1b4934b057a063c304550d8c0e180c3c0855b06d608749fb550b84f2482aa84c747050a0c5c39482f506e60afaa83c2850e521c5298cc52f2631541630c9284a63b1cbc9eb931d05854e3e19783d3271d31763678c5caa071ea49c353098c8e4c22963c7f7258d0f0e3fb83c2a15b1fb4856408d8e1e0232a58c48b2961170e0a185c286cf11e41b3435b82a20d6aa21c6fb28854dd60a09374a6cf11fc9b3527d8c4e49f290ec04b24394e963de93a4a9ef0faca7b53ab8be64eaa981c72b26051dbe373876ea26f1e8c89b54fb866253eaa7cc74929f14f0e39b93c2a8cb0504a325463819e518aa34c13f28d102660668098a88b0954a22536f84b64dba41ac68f106907e634881f8885b1a3c21640a1895202821acc27106b151ee0a3947aa8e319a4a3845098f9a1422640c25519014f4625293d092171bec48554318df650c2433c15110cd5406064932498f309bc63c530f819a4c3a985c0d326154aa61f492a892ab04ec4aa42e384d60b8a49dc7f1127524be219892e9c73032c1888e3911211d4606a8750a7cf122c9f354ff89263faa44bc7cb112d4a2e3d6928aa25707ec8955117806e445aa7ec75301860bf29d2c3f1274a44e2a7dc27b07e20ed2a7cc7cb0d6d42b634690ad22c90236081808d0309531619c94c4a34b45648d08171079943ee0a190faa16f029c34984a7216e13a438a817302ee11248d241e183c6078403854f78f5a08a449e93d905160a1c0148339022e0dc2a7ac4a70c36181aa79d48f0d6d467e8cf83baa9e317b44128802a9df05b48bf51b184e646c2a76c74d0d7553ae137822a913f250c44f8382a9d31134a518450a9cf12542ea54e58ea648e235ec7cf0d79538e01f813f1061538611592c10459537e3d486a6a9bb191c2d354db8ea61442a6cc7290ed1535e06c9238a9ab1c243898516a9a70ffc17954d189ee075aa67c6f90e120afaa66c7c90b5d532e046808b0e2953260718542a98f1a0c2ec54c5866e00a299cc1fb2671530e3a284a30e4e1c52a60c181005146d63fb91b4a21748d488594bf82ea05c48aa54bd81b202229acc84510ba02b4002812085f701a49ac42f385f61c2417954bb8e720b62a5cc33507b2430aa5bd1812183430432f40a181420a2c04754b584fe2572997c0eb265d4cfe09d933ea967449c47d85c4a96310bc88354af8e4a1a9aa56c6a1188952ae3618398a953212498654a7810611d2081c1050205529603980c9012d528e39586a6855f0abc38a54a1891e01c2472c8e50a49527e25a8096a54b4a94986549d8fca1f8407f549b80ea522233bc48f02aa164433685d0858f19dc0aa85d8857b0af438082c6a93319cc2ec4125824a145422f532d90c6234422d45c38b864cb447c5497882640faa4ac4e123a5524e215845aa92308ac9f6822ea91f10bc245844ca91b124c2e8548b90d2058aa44c0d1097e025aa43c075012d52163e686452531520e23d845aa90304f41338121072e511e4538864a65f04ec99794468eeb03243ba52e78dfe145a0ddc1bb25cd51fe03980c9015951f6215858508b551ee07a81cf02614d3e021934ea8f3005400c8070a8ef07fc19f40138026005c0385337a37e4cda9b8d371022551d6261809686cf010c215924486b30d64117435b82360d6c1b38798a8e743bc041c74b0d71020604080830e2951c624a814d0b2a17429efc26927bd20ce0168832a8df072491c546d89aa1d8c463409980e612fc04c534389e213f438a48c7892a4d0a21fc4790856116c21f88c7119950fe28784a30a1a2be43a8c753287d142632287508a0310cc22942e98a02142438a42e185c20ba438a546b838e4b9aa34c5810245519e07084cb010602a2a32c0ed069a043aa31c29d0131092e013846f0495318e12c8c62872b229c1ca546190fe0902a2fc451004a046aa2ec02700461144036811aa1f7044487d85c0a8b703f48e850e380d2438aa2cc4ad0c11515e125801f0189085612a81f70429515609d933c9a431fa42e74d179a2e1acc6905453810a4552a18c70d28a5346ea188da71bbe0d3c68d5453858a50dc16154518eb63622a27cd110286363a62ec6c518b951360cb81a31a99512e1a48141021d512609d944781d60482631c379072930ee24a85d8983b1a546318c1d087a30ec61bc6c1186d318e36786c3186a10f46314b9d8d261a545cd8b9f0d8a2e72a22c34f1901510e38686950d32444e889824ca8830354a1fc07d018950f601b8033058950ee89387dd114a) (ReplayFast.packedGroup 6 0x18a49e08c7aac4f474cb5d962704f62c0ab5dcd770a9254d44a28965115a46742ee83bcad731834b1291d2ad6f1f4c55581e5290a31ec2e785b51f8d5ad63678ca2ad670cc460356b18a8e16d47018944ad5f42e41de53ad8f9e11cc9d6945b0b5d16b60bf863d22b616b2b56c7b12301252e4a596ab904a47aab54c73723d559263f787fb12ce59244b255fd8a8e57f2aefc8eb0f3e577c2ba56a7a25a0762afdc83711ce57eaa0dc32f04f6083c1dd941b06ad1ed63da91b8ad4b16d42a3879f11d6577c2b8532187e61cfc13f9320a3731e7c2a385b5106e46e2b51c15b27055a864a289030bd15a7e061875322fa1c4c17c569d8fda1a3439d939aad37191c0ec569986063762b4bc96511564e3ab4ac16f2d2719048625691863a0bca880d10112cd5a3e85e818d21755a3610482a4ad171c2416153bf8c364efab44c8eb0add5a1e0b796688b7f112421c43938f3e16fc1c987dead0b05dc259860aad071ca416156818e1245dab3fc60d217954e61ee95388d6b1cec35a567d87ba0f240b68a9e952718a4549522189d248844a9567b87e6590a92dc7b50b6a151c47a925aacf344b40d756778c365472b3ac719125159ce0c281aeace309ac194566f86e60bda383d3b102de1c1ab36c4910ed159ae38f96548e0f1c1cb305669895a190430341678c7a059ab33c039006a418ab32c35d0f31598e30181990c1559862aa863b0c15597e3898608acbb05e485d565b806e00d41b856598c7e4a629d8c7cd2761595e0ad90baacab0e2421e879f119223ac96982090fba0da40848574aa53051ca9456538e7642b2b28d2250ffd56363c58806a447236c8ef868b0e3e56349115157a2ae24ca924c629249153cea7990caac9f030c179564d920e24cab25c23b0d6959264a292bf92024afab23c7452c8b14c43b4563d8fda58f2b21c73f229157068c595c10c11590606181dcac7f248c35a53a1915a4e82b1ec76f0ef225148cc93a192ce4e82ac9d1652b2625923b7c6f10edd541e3a39506ac77124c2ec5639814e06d2b1bc727007200ccb15563582f24b42b19cb9725c22f6a8b6c7cd0c9245b2b18c6432c5f05bca7a55c18ab61574ae08714ac5b1c9c2989344ac5714c4b14c4a309c9589e13b827f22ee0c5c5aa56258a62588e2519266a2170fac19a8289221624f410e91a4ac43124422a52f981d604ec97c5201a402048ab0fc64b25315876aa386b6ac37562c27453938f6e4e4ab0cc7490d6d585e2498454ac2b146428755adab5a048ab09c621112d584632588969213152448446ad807200dc35652c78d264b1ab07c4092bed4b1e8da8335258e1a9c0ba8221242d583608c81aeac170af40d48368a26f152489b560980aa00a2b03c55d24ed581625384e6ac07054408d560183b644b4affd31b035d57f62da95fbabbe15b2afcc78f0f26530aafbc16d25a157d6a4790caabe71c2c3cc515d866e4572af8c16f2bdf1864ae1555b8c6e556aaf6d4c50f31566e2a3959aabd712b430355e9903620e2af3c7c9262d5796123952aa7031e049c05233866a48caaf1c487106157863a98512abbf10ec865555b8a5e556aaeec041007a0b6aadec43d2b7956eeadd8572abb71e0c3c587eaabb31a1c0d985b12b6d575e39594deabab012402586beaba708f443e88628ac31edc1968560aba305e429f55cf84762502ae6d0ef0a1918b630c81790c594be697c8120ab9703b408755c9805a00c42b955c78e561aa2462c62b118a237aacdc68d2b3557160ad95c3895a18bc30351e9804a009c8f455c185220a3401455bf895a45f28d3d1a70d4556f62b992ed2b77042404881aea5434a841b455b9a0a21a0c7d155b7821215baadac7ad248156ce05295b1816e039aad7c0a726c245daad6c01110c54e569ca92ec918715b447788c2ab5705bc3188604ab5315543cc52ed8c264bb2ad3c4492195544e3a984ad0c5e54841469512aa971e7caa552b98a8e4ae2ac9c79f2b2546263a99188ab4b114426f55a38ea61432ad0c63102de185a8cfd19f2a81567e21d8572ab3b07640ed912d263606c2484c9092a81566e3df8944ab3304742d755979116561416a55958d8a32caa1ec61d014e07bca1e55938d1a1ecca9a55278c3a549aac8c8771045545619b9514ab1f1d243e586b8ab1b09dc494557981ee046a484c7f1120624244a291990de20ef22b0c79f0ac155de249844caa83184cab041ef87d607bc08c9576a0c7418cabc9540a87b1cbc3848af927ae50f4111853aaa2b0a1ca8a558b8dfe1c4c1625589a5c63032ac3c03700660af2ac2c2350d7116263da8588aaab5314aaa5583804a061287ec72721f95576309955ca5c31edc9705581a91e1aa28f0c7cf23c155fe06f80a8aafb16d4645557b843a0b12831d5410ace15ac83155799e26159478b55778c3a029c0dc5575851e0f2a9e2d3c522b60f3285fc7ad217d406611d9018aae73304ab8ccb50d8632eaab7c6cf197955b62b58f24aad72ae4538823b14a955a634687c10476227aab3c91d0eb955763d1843d2aba55862a49560aacb1f242d45563a3be236c9115561893617baaafc837123555769cb86a2aab7128c8be55598df21c1c270555789261142aaac22106d5554e3e386b8aaa306e406f9210a17f1cac86590bf0d4d10c6218844c91cb2394029554f8f5249c4aa6c6a70d56)))) (q (q (ReplayFast.packedGroup 6 0x29844d489ab17422b6c0b795250e5a181410f87810d4d548e30c87b7171a27cc4fa8a9b18fe2bec1c6952302de0e0c143821f0c0a08d4b63546787e20a6413d938f12ba29840ad81b503664c6c89681d69c4b0fc419887ed0f6e1e7c5d68c85071a151caa58951129e250c4b086e7229119beb0787f906ee58e433748c38d1610f4461466f87e20cc440b87ed0f6e1e7c3e9861903e65b4c39b86cf27ea259c31886170cde5b44b66466f8c320a6413d895d02b606d40d98607023212cca3380a90d0e01a42ea46318f3e18c4335866f15365ac42a385b5082a2514712875b1bb15b4e30c8abd2da305bcae1461786621fb430b56cf88460afa8a6c73704f657144ae4617a29a185c2a2815b128a1bc44ae56cd95664ad4520550f8712543aa5ac73f2969597e3629589a5c6325a962c63325890ddeb2f960f102e562460a87b70f3e303c39b8c050a92271c4e28c030b6a18a48f5915712ce2fcc47a890f14f6460caa581eb06ee0e241c686cf2c922dcc605860d0f5a4e24b5c90beac2b115cb0a875caa63056ca9856cb82d602f40ed569782d204b40ec5589ab12583aaecd5d9036a1464b4b5589902e303c3629588ad8f1e5c10356b9813e05ac0da56b78e561eb486584490d4e088485f9217298a045c0b4812d020d5ad604f84a909cd58ce39591592c6600a2b40c3ff2a61597eb0795ef2cbd4ea614493a8acfb4eb465955ef82f257bab2fd60f0c325a1c53d55558f5a4e2439584e709c2027c2249555005158e630c90bcac67112427055fd8f3e57f2b07c4ff17b5582e23184731b014e7e3a6939eac0f0e34aa555858f9e5612a8cc741273d27fe19883bc913f00644ff44ff89fe227c1fd8aaaa7831834b34489f89fe4f04603889f2a3232c419887f12d721f4c2e787b709fe0fb43cf8c8f18f62aac2da862903ca245c4b38d8d128957d61c683d6ab3b046c035822eaa33227c603833109fe0fb46588c8f2b264b8c654489f89fe227c9e0c4031555227ea79889f0f6e13fc3cf8c0719621fc419893c118f6151c55583ff16aa5b244b3890f128a552c345838d19464ad45cb53c18aaa589c44f83230e520fa43fa84ff07da1e7c205828525520afc6158209278225a48ef92f119461a4c8c4550f846a0e0a9e0ccb122ca4f02a79c7d31031227e55581e509fe0ffc20187b70f3e1f4c6038b0319622d543f88331113e5b242e78c7b12ca151c2da8d8d12854f069d68ca8a49f0f4c2b0516dac16543a702d681216d3236349872d2311280e09b91732c0d1b3630d963889ff13fc5ed459d87961c248b644ff8d9a0f742ce880d195613fc44b96b689ff1b3464690d702ea167496e880d19560cf49ed84ff2d6d27fe02b811a89ff1d24a7c84ff08de223ca8c89ff0d9e280a646c6cd191a3814ace83cb07921c043c1878b19561b3c65186c5249e32a2646d3c10d9a53ccace93db07960f2414a8783067a3232a79ce0529e55676a9d86cca9e75ad465553c18d9a1674b078aaa9c0b20342ce4b4580ca0ca235ec9010a9217bc3779534888b14f422284e08b3b32c45a2879f0fde1524a7995f50bb6167430f91d30f6e2d541fa96c91c0a1af2705c1e52b3916763e9859d10311af6b1989668b3b57d4a798b450a921fbc3db879f172e2d541c6832d07ea5b24ac989671952228448789450e824f041c1954b1c1608d463d86b90b3a1af2afac6cd07ba45fca9dc16d155553ce36683352a722aaa9c9c46d08714a0619e81810791323639586ad2a76569c02c802898e7011c02281d496a71c94afa4b45ad8e31cc64787d310321c9436683dd02f20f2c1e4917f0e121e0c3c587972502597ca79860d19621e0c19587d30b9e1edc3f696cb168a2d4c2a3868d2d8931ce366879f2d9a48146468c732d721a2cb3e8b91071a4e4c4a7954aacfb0cd4b3e56cd8d9a0f740bc83c922fe0cac65887d30b9e1edc3f68b552d970fd4b6489672d6231eab64c3f52c855b1e366965d191d597e0bc965f07955b162da95fb8f3e57ea9c5c3152715493e865948f249d5b0eb2b893aad2f0244263476fad2e4fd22b0c38d07e20cc43d887f127421dbc2b056af87e20cc430186090c42056cb5787fead8309ec9d256bf84f60f4c9d256b98a92151c63955f5abea1aea05bc067016e48c29d6c5550c724eb485d46cd8d9a301cb5c8cab2d6e2aacb089506ad7b0f9c1b656b9901a541ab5bc6c51951589e0b7931eaa0f2f6c1f88cb0a81b05bc85d46cd8d9a301a504d3932771227e5ed889f2d6632a244fc73b2d6d1b3644f940d0fe21f4c5ed87b72c4e32c43668c7b0b9e5ac44b391490e7e2aac5aa81e52d291b36b5996271962281450487d310321d545ed87b7281a1fd4654873b22ca25a44b3888b11425adc58183e906461b0c65186932a0e2d5413f823b07060b7416a86cd0d960e440658312ad6f09ecb2b895cad631e7cb5856b38aaa18e485d816f2759541e3a39507050a4d2c87682f4ac4f203465586c51952225c3218aaaa7170a149c5540d86622f6a906d40d0779227e9068bdb2d6e5acc6478c070a921f4c40c87b70f3e589c5cb8cb1071a564cb1e8ca907a61d0458196b92d7618a49e08c7b0c3e11cc3e78e050d7e08d444f56278a921f4c40c87b70f3e0f9c6589593155632a40f296272d7618a49718c7aad774674b2489670dce25129e0ccb10c42) (ReplayFast.packedGroup 6 0x1e743d0823f256a5bdc58b423fadfa2d62114c21706620fc492793f512ca22ac1de827b05020a0c37886e5076e52d405983770f6e259c4508463121e1fc44a285530aa21534114838d0d8a0e141c187df0db21b5c09f823f0b8223f44404229a7ea25a48ef83d7116e207c01896d6842f493c059833107e24fd44b288ab077a09ec57a40b386ee07cc19887b707e2493c9fa89671142118c487889b12ca1cdc3cf86cf0a92283ca9a963d0de21a3c348895d02be05740598299042e0e341c983852a961b64091886510be21dc40e8213005a0d5210bc2990d221a3c1eb88b710e6207c10b89a70452357a059c377249e1cdc1f893f512ca0cc43db879f2a6a1bc44ae815d02be056c348868f0a9258f436781f312ce2284231890f11d625a4445888706a602cc4ca838d0ede0e4c1c2954b131256b24cac6910d1e1b84378879f14262334184802f005657244d3899512f20a9430683ff05fe06cc2148dab022e219a184c6910d1e206c6bb8413082a35b46b38391071e0c2436b8820942726248a648cd86062504a5d8847054a00acaf494a4908f00bcac8821481674fd44b287b70f3e54d4348868f0dde1b8437885492b26259c4508463121e23ac4b4891d11161cdc25a8613248e57240088d93117202cc50995f52ddd118e020803f070d02ce348868f103a207c4668847107a118c0598d8119ee19e4a47931b1b0e35f4a448cd094270c0c509514d931a4b6a509c75d2976577428f881d108e4c32507d51305320ddc927914d02b6057c0ae95c505320fc49fa8967121e22844b2873706a61edc198879f0d9e1524a9a8a0f14262accb1e86ef0d1e1a44a93881f002230cc45b88630c260f5c923838d0726048c1c2514d87e24fd44b288ab0f6e0cc41de914d0de25bfc3cf9534aa270ddc0f9924f07e21edc19895c527ea25943cf86cf2a6a2c145598d77082a0ffc6b3830316b1453619883f127ea259445583bd0de252d44b3890f11421edc3f8838d0f421b3c97086c5070a0e0c3ef8b59196615e411a952b18fd0dde1a983ab06ee493c629914d2a262bd2b7fcb8315ea0d4ca5a8b3f271657163678c60aa2718643678c610e5a571430c87f513c6279ca5a9513167d45361a983ab06ee314c30c914d249d5bf687d8ab2adef43ec53052d386621fc4b6494b512d24b4c4b352dfa5be17c2b7ac7f5095a4624304817322a95bc60f2816f0365582e345871f0ae956ee1f883310fe25bdcb6452d3928a179c2ba524fa5a65bc41a983f10662583cac996f319762af49278b0b2b7630f495495270c622d7aaddc7b72ca218a49718c84a49f583cb7883f106621edc3cf96f303e62af42a495bb06a61fc413d960b249e30f45d6861d0e561eb4b7a896712ca251445583bd02b6364c2ee81b302125a946cc863519095bd63db96c92ab62d7ab79c8172c1d56ee96996f106a60fc43db83310f3e583cac995bb2de61a2ca9a89652dea4672addc1f30a921fc424d86131212056cb79868b087a1c7c41b88d711ce56ec26456fb8d86319ab7cc69523115bde85794b512ce179c4a256f58c52205c61e8c85258a32eab79c81719695bc61a983ab06ee4b4e62c881718d5255e3db879f2dd115d63f8873f04fe24a22b0c43d0e3e1e743db838d0ac21f7c4ab895123be23a4969834f0ae959562de96550fbd5bbe3db8383070a1f7c11c813f2b595bb63b985e72dd71fc413d871d12515ba619887f10c1e18942a496baadcf56441095225a44a200ab05c72304f6126c5118a1f0fe21e7c2a489092d3a056c0af815d197618dcb408b5f0e7e4e6c3478691103a23346cc86292c163212a78c3bd0dda1bd4a7856e595fe4e3c5c956e386620ef449d96e184f62b2ab69d31b2afe12bc28950fb81860ffc18a875325b10d4e87d83d107e20cc43db93a11142226c99096d32dc20e343d0835306a20e141c1825b10fe216499f487f83ee21faac4c5b70cb1465eac48c76a1f75b4c87d83d104f64e9439d94fb233225b48ce86270e66319c8cb8c4cad0307acb4056e187ce0fa456d56df850a1d1c18b82f4adbb46644b688b1120e153431488030dd617c287dd6d307a243ec62c881718d61cdc9d2827b07d62bd287dd6d317061e8487d56db8c4a4752b6cc277274921fe43f8877047e1b0c10950fb87a21edc1f883312c7a4e8448788a111365b4c1c683530fbe0e1407584890af243eab6bc02f134e1a8c95a8a0eada70f9cb6956d58e8a1c9c298841d0ed15b4e3db879f07a20fc4198963d0a8e15242b08b93171a0fa41e88adb04f64e9439d96b317515b1e13d96c6ada3017c08c9550ad9b0a1417b56c78e6e4e92a95c7cf2a555ac603380650751597e15582b50e29548e07b95488cdf1d0435d4617825604641ce815888d71f3c3a0846b0d6d0dde3fc960f102e0ddc1f886170cde32649fa952312ce243cb03cc772c0e2e4aa91c3f127ea259c48783310d9e1cdc3f687b72c1e1e7c63b8c930a8e16d4aa587ad128a2a9c1c486f103d64ad44ae815b2712548c0da81b302120464b5281330e562a9c98d81d72c7319ac6c655238b6a583ca33c6751b193896b2f8c988cdf597c33749abad725ada337c817193118c60ad94b48c2f1fe41bb960f2c7219bc1f888171c4a4fd44b288ab12ce243c45083310d9e1cdc3f687b70f3e18640f986310c2e519ca91954b071a)) (q (ReplayFast.packedGroup 6 0x16f4330487f98c22bd4392938f21961eb45c148778ee625ac413896910be24a43918af50a8e42ec57d485f8932182c31086590b7a16dc85d8c4c8edb1fd4079827704f62c14349872523111b3637880b28d5b1c6c577449d987a1854635423f80ea0a7c44942299842151c85d8c26843331ac2a390bb190907e630a8af481e703cc3ce879f18c203cc3d0879f045103ce0fc87f501661edc10c83b7047e03cc30d872f094e547494184911fd61144219951f2d5e09dc1bbc4f90e2903ce3db80b303f208641db896912ce243c4b58827066208fc2bc83770bb60a641a987f10d5a4c84a5a83d702b622d4366868b0d8625142a280f30b7a1b3c2a387df0712127461c8c3d184e0c8c8f0933922d9127630a966a81e703cc4348c212c1612740b146cd9866318430a85bd0ede189c85d8c7e8d5b2d6459f8b370c2a1c7c18445798f6e02cc1db8967121e22841f88331071a0e0c3ef82350b7a16dc2bc823b18ce318462691e10d9e31aa2bccb5916961b3c3618578876f0fc48a4919d2d9247ec31396b3169508fe10c81f912ce25ac4878827047e4ad41bbc21903f202cc1a98b17170652d42de815b06ee29840f2876f0d9a18545bd43778c4e42ec5c6423f92ce243c05987b7071a1f7c2de85b7167e0ddc626421983f21fd41428c8d03f202cc1f883b704320e3405983f10f6e0cc44b388a1121e0e0c3ef82350b7a16dc63086c3189a54ac6334219850a07e43fa8c8d03f202cc1f882192dfa08fc1dbd19d22ca189c87d835595725acc54d423f8d164aa40fc80b30c9e0d4c1f887f90f6e0cc43f889671142251411f83550e3e1b3c1db85758c2a0c221dbc2850fea31ac39486c32df2319a1aacc210a8e309c36193ad187108661a98ba10d9e2eb4a8483ff14c107e605981f90f361db43ce879f0f42314c312919d12ca24048ea8c610e5a1ab45c18c2113ce53da0fcc0b307e21edc19883b70aea21dc4b388a1121e07e45a792b517260e341c187df047616dc8cb41f98f6e02cc2ba887712ca22ac4b3890f1142226c1db869b119a0a641f883310fe218944ab94f12d76057c0ae85510a9a0d5495a83310f6e0fc42318b17134e09fc99096ef07ae0e3c45b8873103e08640fc45758166193c44083b706a64e2c46682990166193c1f887f90662259c4b2889b1142243c455823f24122a9c05983f10f6e0cc43f8895729e25aec530815f02ba15442a68354876f15d4059864f0c3e0eda2bccb5f23c22d720fcc23903f10d563db8463071a0e141c187df027e048c12d886510be214c0888355005e5bbc43f423f8f6e1f4c0f2823f10310ede466857501660d4c1f887b706621fc41db8c9318521a2c38f899510ee259c450890f128a1b0c64b88fd0f6e0e341c287df0af2283e9718c76932b15d461488cd0166193c44085e78e3e1a2c059835307e21edc19887f112ce228448789450bce23f65c9830918a5179e3db838d070a0e0c3ef86c30af208d464b952b18ed0ede059864f06a60fc43fc87b706621fc43128957233a5aec4b4896712ca228445594f10bce30846308a8d2c162cfc3db87d3076e2062466c5750166193c8e94881a33a43ec904457581661edc954887712ce2594450890f115615d444088cd06621edc1f88463255202cc3f8862512ae53c4b5d89e713c2278c59f815f02ba15442a694f72dde0e345c148818aea1edc05992a910ee25944558967121e2284053835306621fc44408c930d161b0c3678945192e326498a895318ee4ce48f0488186621edc1f884630e5e029c95480b306a61fc4312895729e25aec4f089e3167e3184546815b02be05742a8854d2df61b3c0f28c4d2dde31ac0d787cf071a0c8c3a08b8322ee49cc08b828b2c3915d63db80b3255221dc4b3890f014e18342ba8881119b27e44fd8c5329ee16f48598b92910302cc1a98957167e52d40ad93831519208e25184e88aeb18343db80b3255221dc4b288ab12ce0fc419887f10aea1b9437083bd128a177c64986cf2c4a32622bac60d0f6e02cc954887712d2477c39780a706a6208c6498b4f0d161b3c2ba8c990932488243bd19d2d9218945a748238c1a029c95496250c1a0d4c3db88230d161b3c9698b5e90472d6455996a3296920763a087688c2f079430b476f8f6e154c3ef46f18c9e1fe4a7945538fba196a1dbc3ff047e46b40e0909486ef595ca5a4309921e5952140c745259908fe19183ff2dbe543c2144217895a182a109c7f5231102ce05984ff18b102ce19887b707e2493c9fa89671142118c487889b06a61fc40f983770166085c0ad815f02ba08fc140838d0f421b3c3b783850fbe1b6436b83930a9a18a497096bb0d1e1a443068989104606cc43b810904260d52140c23f06ee085c0ae815f01660cc43db83f1249e4fd44b388a108c625a444588870e6e0a043b5879d15ea2a3413d871d2dd6127c24d8c212ab62cfc466823912810a0611f8377042e05740af80b303e60cc43db83f1249e4fd44b388a108c625a439b87f115ea2784b768309128908fe05982810f4208fa140c29906ee085c0ae815f02b602cc0f983310f6e0fc492793f512ce2284231890f11360d4c3f88281071a1b3c1c287df0db21b5c1c9854d0c524b84b5d868f0d2218340d9810906aa00bcb734393827e5072140c0b3047f283c114d2b51705085ea5a82170452) (q (ReplayFast.packedGroup 6 0x255c63083f1043225944558a8d03ca4e3c5c189e713c6189403d896712d6209c48783530aa21dbc30689aa8aa315dc1f889651156086405980f312ae02d459f833104f627841de815d02be18943db89671142118c4b58827121e1fc42b086e1128a15442ef85532ddd158605980f312ae0fc4198821904f6259445580b5167e27841de815d02be1edc4b388a108c6243c969868f0fba5bba079c33112ce07e43db87f118a61e7c0798c930d161b0c4a28c97262a283a079c967121e07e4629879f0f6e02cc2de87df07120fc44b288ab01e65b944fd89f900f60cc410c827b077a056c1a987ad271242fc553809f0e5607940d796b902121834aef407b816a08640fc80b30c9e0fc43db91d300f618944ab8b3f2162308203dc0b506620fc44b288ab043209ec1de87b712ce22844b58827121e07e40598b4f1852314c39f872310be1e7c2de85610fbe0e449718c97047642b41c3807b2645152e3a28510816b0cc41f889651156086413d83bd02b64e3c4b3890f03f203cc05983530f6e1fc405a868b0f3a1b3c4a286cd0a964c542f389570de231322f3c79d0d3627e44fd8c990e8e0c743938c5318ee16f43ef86c307121da464b853d0a8254ac88b82452541152e3f8833112ce02d434587b70f3a251410c872107e22594455827b077a056c9c781f901660d4c98a854b0eda02cc32781f923a602d43ce85e718511b364b288ab077a056c5c9854d14c20c245c640b586620fc44b288ab043209ec1de815b271e07e407980b30c9e0d4c3fc87b70fa61b3405a895718c2278c4f38b83151a20641ff81e5063a56d42149349073a01c42a095b2816b25944558967121e27e44fd96e51926314c3d6872b0f3e16f43ef838924821a9c9c48227044242fc8ac809f0522023c05a807103da5832366c1f901661b34614895718411b364b3896b104e2594480890f03f202cc366885f12ae47b4626485f98ee158462946cd83f202cc19883f112ca22ac10c827b077a056c366876d92ae1bc61848a8c8d9b193c8e9815b12d6209c6498c530b7a1d4c1848e2524120c7439286590a321da22bcc3ff0aeb030c0ea43b78ee64752184c1e507fe191c862421983f203cc0598aff12ae2bd20fcc0b30f6e08641db83f101e608644b288ab2dc61fc4198896703f21e743db868b128a151434d815b01660d4c2bc927706121c8485d931f0a96151c546454b8f3a309c5c6857518990c261f880f30432259445596e302b61fc4198896703f21e743db868b128a151493b8308889b458433741f987e203cc10c896511565b8c0ad896711ea1fd4059864f06a61fe43db87d303f2186c93b94f50f0215142ae85550c4211349c7966910321c9cb1b85312c5a57e4b5a80a50a96490c2db925e8a9731fc4fa90bf1719113630d8b0515ea2bec520872b2d4a0424b7841f987e203cc10c896511565b8c0ad896711d602cc0fc827b271e42ec3788745089a30cc5bd8c21184e1c943d695fd27822a12226c96712d6209c48782190166113439f8b4b0ac22cfa226c3f101e608644b288ab2dc61edc4b3896b104e243c05983530fe211343138561167e152c633823b21460bfc36645618b6e189c3cf86150edd152e4b288ab12d2222c10c80f307e22cfc366887f05fe523c16a82350cdd11360ad8967121e23ac4b489250f6e2d2c63f8b8d189a1c943d6879f0b7a18543ef95df07120e4486586a7021203b4087843b291e4ce41b688510ada19bc3cb88cb10ee152c64194832c950d5628d871b0eb907e61f880f30432259445596e302b6259c4b58827121e02cc85d8afb0c4e2bd40fc85532a95086605983f1043246748b2862706aa07940b7822987fe5a4a10cc7f10662259c226868b0f6e1e744a2854512ca22ac3fa82190e8e0c74114861b094e49dcb57963702ee05cc13b920f21f908a64b288ab06621edc1f88967114211343f8868b0f3a251410c890f01e602cc1a982290dca09ec577856115b615d457a45618f3a1edc1c683830fbe1b0c11a85b71612478457d422992ca22ac22687f10662259c34587b70f3a251418483f1077a056c114844d0e420fc44b288ab271e0cc41de815b0fe2259c34587b70f3a25142a280b306a64c7c546857514c10c263db879d01e602cc1a98aef0e3e2bd40fc85bd0612158456d421981e60fc419886cf161609ec1de815b04311b36630872518420cc41f8896511560ef40ad896b104e03cc05987b7119a22043b4860d0a32217c45b444d889a1b343938747063a5912226c96511561fd407980b307e21edc19886cd0e8e0c743b6860d03f209ec9c783bd02b6220430a8c33139e27445bd87250f5a1da4ae0844d219522061f88c6110fe233439296af0ed211362588491089907e60fc8aee8edb1b3418e874712d6209c4b288ab12ce243c07980b306a60fc43db83310eda0ef40ad88fd11022bbc61989cf13a230849c787250f3e16f45bd87690fbe1eb428c83892bbe1964084862122ba0db247ec31d0e8e25944558967121e23ac07980b30c9e0d4c1f887b70fa60cc43f887810a8a1e5c2aa85cf119a1e7c2de89450ade1f7c701810907120e341ff836d14c12336630887f0e4a59b49354881816603cc19883f112ca22ac1de815b110214643b48725263e2aca440c96b104e217c44088b792ca22ac4b488db15ea21fc39193909103) (ReplayFast.packedGroup 6 0x179c3e983530c56173c27f83b10f3e1edc19887f1190a18ec34686ef1c66320c3e586e112a224043b68621100a17a4b2c8c768edb225c2018a9a8dc31a3464187cb0e920f9c6fb87b70fbe0e2435c868f06d24ce4200928f1c060dec1d68a9b1a86071c6ac468f833e363231dc79f0d9e31fc3d68945128620dc3ec891512a2239c37c872b0fbe15bc61383890d8a042428d83691906196411382210f961ae4310928f049118ae40783b08bcf0ec42de876c876301ec1a983b10a8e322a1d8c5e707620d4c3cf807b0f6e1f4c19887f10c5616d431d85cf1882230c65c868f0dc22ec41c689099bce10946c646e18d1a32fc3a086ef0dc21c9462083e70f5a4ad46fb8b530d4e432c587933908760c742b68dd90ed223b414f8519283d1a3e1d8807b0f3e1edc3f885b50662179c62088c319721c944a196c512a21eb4347463b902e0ec2315c07b1915179e31587d306a60ec403d890913565bcc32785cf0e4e179c64e861b1c6618ea2f3c3b100f6188c2f3868d0dde32fc2f487411206496c475877b2bf918ae3e98353076201ec48489ab2de6193c2e78a130c3628c420c83e70c5641a2509c79f00f61edc19887f1197232743458945128624544a88a1294631f4c1a9864f0b9e1e7c3db83310fe238cc4a28943237224544a8810900f62b1450996f11939284e311876e935701ec1a98c8a921316f4b794877920225223ecc5bd2bf50ec6a7983b10c3201ec37bd5c302de2b1231dc79f00f61edc19887f1128646e44a881092a960e345d883e72de22b121d8c07b193a0cc43db807b06a6322c2da85610f3e2b1466181f30762310437b8b650c762ec41c687df12a21af40ad96808def1c6c24d854906621fc413f87392736519c6c9463b87ce01ec6208353191616d451981f327162c3c13d863b0cf219d46c6866500f62b141a98c8b0b6a179c37f917c8c77364c38d849b0b6a1edc3cf854906621fc48dc89450dee04243ac95512b710ec61a9807b191616d40f983b10c3a364a1a9c3532cfe18ea383c3ef14a118ee43b880d06a621dc31d87cd251e1f643cf880f0e0e13fc2de89090d8a5acc55c4995ad6630e2484c7b716be2eb41c687df12a222acb6147d990ee203443b83530c761f3494789090aaa1fd4407870709fe5a149df83e7132a1a4c3d687990fb20ce419b804b1356284c51886c50e36146c58c88972a8e104c9644b198e722c2450c830322ba1d740ad8937115624ea518c04b066e0ce451090d894272d7c4cb95470d8a2d724d5cc3d139e1b14aa38c38932b0d4c4d586cf0d865acc65d490986a621dc1f2863b0f9a4a3c2aa879f0f6e203c40684ff0b7a1c1c9df92b5121242ec0ad893b115a243c3ef89952cd626aeb3e86c51969265661e86cf1865255e55e890d8d9e2aca484cb5f0d9e2d62383c4030e0d23f6ac387f50c36381243bc877119b01ec56248b780d24a1a440c0c321bd21fe30a8c4090ef50341a9485f87de2c62366c07926450d4e36683528fb7029c15e47d98fe61f343cc85af2242053407f812e8d9b2034366476d901e583a3b5cab90d8a2af2366c691157a1b149718ab88d23100ca42435380f60d4c64e881709fe01ec3b5860f0b7a01ec9718cbf0d8632e439285e68d1f1f7c315c38d17610d4e03d8c9d0fa60d4c40c43b180f6158439585e686a70d4c30e860d0f3e01ec3db8331198628cc62081f307621a3465f87cf0c5624241f683ef158a2d9431a874d2bca5b2cb4b961c8c571a443478a31146a193c2bb815f02ba207c562890d0c6a18ac6cc43b18e36126c03d85490f3e1edc19887f1128a22b448185ef02b62b141d885512d022d922a8c33123cd0ec62a487f1128a240c2f78ac502b60ec49cd83090e722d921a9c07b06a6184c661855118810d4e1a983d10a921e7c03d87b706621fc436683e707d207cc6208b0f04f6467c0ad8d93158a251431a8e0b115a4e72366c07b0aa2330a1a9c07b06a6184c66186cd188117762ee8d988d9b01ec2a8c6c50ed90d4e3cf807b0f6e0cc41a985510d9a1cac03d85e70d1a1db69628cbe8bcf15243cf807b0f6e0cc43f89535106e254447387df0ada0e3421d92c11761154603d85b10bce184c2a88c408bcf179c3cf807b0f6e0cc41a9ccc3188207cc1a9876b8d1a1bc69718cbe86a71c6c24d85490fe220dc4a288d711ce240cab0863306a51b3603d85608bcf16c42a8c1f30aa1158666186cf19711546319917a889f05bc0eb444d81d64bda1a9c15b2bb108666558625193107e645093a081e710bc22740b59156240496f40b38b6e313203dc3f1016607e403d919d22ca1894313919680f702cc3db8219016a03cc4ab8b3f00f61a2c3ce87212b7501ee05a80b301e6255c59f83f112ca22ac10c938f1706189403d896711ea07e432787b70fa60cc4630872b0f5a0d4c2e78c4d0b6e4c4c98a918308ae15443b5856118d6179c2268c668bcf259c45087b704761f6c1c14551921e1edc19887f10fbe25141bf86a7267236fa1a9c0b301e6255c63083f10662086413d896511562a349c78b8300f60ef40ad83530aa21dac3ec856118d656d43d6872b03ca279c4f196b70d4e432c04f96b9044e06bc2678119235e01c42efc0b901cd158605a80b301e6255c59f873f07e20cc410c827b12ca22ac31283bd12d6209c4b4865b0bc25baa2a8c0b301e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2448859177187d442e21e93950d1d382e3d590fd193631b45148a2d04fe30441ef910b0c1e184c6568e0b187d442e3d5827f182214fc0ad83df1afa1ca463690fd1936152437a86ed04ee1fb465b877f0efa17bc4829223298630fa87ec7ab21fa30441f087ab21fa30443c1827724ad43f63d58d7d04ee09fc5b0827b161a1dfc3948212a1b30e1c22b9598956f1b0455b451f860e147c3ae4e0587b238126dfc5b3190d35f66be87f90f56206486c87ab1b7e326a87ac7bd2dd143663cd87ab196e35f487a878321b2304287ac7ed0d1643d46368cc117da152439b87bd07e20cc44a28967100618a49718c86a1eb33043608cbca1b3179c56050c58e6e2002859c279060652ea6becd7d0f561dec7128cc4a1631524ade50ad83ca06ba719c7812c4d1ad63c086b49c4b100cb0f4e0b8e5e50f48854e0587f64e9a6fbc7830bcd379e23685ae9b7f1e046df4dd987b20f226dfc62f227d36ae3b486ff0a19364e2ca85ce9b1b0f9c2144cb78f5a1eac65b8c610f062f8409b8c0b0bce2aca6c3c13717e1360652a8303148135f63d58ac09aef4f9c2884d6d98d657146364d5f8d8a1b0465b4d59980a2fec605913717e520be41786dc9a8724cc9cb868e99ef1f243f54cd181fa331e0428184991b1cdc9234b53895a220258cc6270f764602518c5550c7a4efa4a1c32d0f4e250a509c62522ad26ae0aa8071091e125428749598a1a1444061864c92131d2c3bd877d0d724424135820105be092212ac255236d2186430887b26a904d609a812f0f9203fa478c4930072011406c91b0919b15242b6486d894614c4270481d8fde47b42a6923a82c311bc3e84011802221b40b047d9851e461a3b7c0eb10651db624d8928888b129422247498e56569a37bc72510391b861f2938a8d6b1864ad5468f8f464bc231dc7b90d69179e1fd95388ac31c9cb1544ff8c8256fa1acc1ff06b113ae02084ea8803079421443b18936184426343538a62143209bc13706a60ec4407880d23a613fc30a8c3d0d8a2a142008c3887630d4c09b807b076221fc27f43b180f604dc1a9860d1882184c37b8c9c86a70ec409b860d06a61e7c3db87d306621fc42b087f3101e203427f85cf0b7a179cb18863b0a8e29844bd897d157a0e3436286cf2a962ae455989510e921cac4a190b71bce290420c83d31bed179e09b8561101e13fc30785bd0fa60d4c2e783b10f3e1edc19887f1172631dcb03838d0a8e254455389430806379c701841907de37dc5a783d325522bfa2b0c3b1026e18341a9879f00f61edc3e983310fe228cc51b8c8b1762151c2da838d2a9625444a1868b0d1a32e465f872b0ac213fc2e788190c1e331c6f38741193a106485b8df70bbb0f4c587456180f62b140f295a1193a0d4c03d8c8b0a8e1fc43db83310f3e0ec45d8838d2a9625444a188ab0b6a04dc56285612c7217722b0c93b2ab62d921d8c561026e179c27f8615076218344068c3d23a627444e786c50d9e30e4619868f0c862a12347c7ad07ce548444b8337044218ae209836a8ac30ec4315863f076218ac9df83e70f021e5cb2d9631101a04dc306897d157a1b3c2b08ab28c7758c41a98a9a8c570ec440681370bce13fc3078c990d8a325c315864b154d18ae44b8403154d179e40783b1826e0ec430696871199158639587ad2a42088435343b1826e01ec1d884ff0aa7183c64e43b180f60ec431b8ac4876301ec09b881719860d4c64e8561146628dc3098c410d8a32fc0f9860d0fa645ec33f83e70e96128c2869555073a4fa209bc5e70c5613fc2de8353026e151c2a4854507621e7c3db880d190a31dc5c68553071a1f7c4ac861b104e309c28d86590d8a18843b68c828bcf0d4c09b85470a9215141d8880d190a31dc36786c518fe320c31f87ad21ea1f2c3a489f313ea5a14a62858988de1ada2a9d2930c862a6a200c7490f96100c3218806826f0ec440683b106a61e7c3e985e70c5613fc2e781370802154c2c487490f9618ec44b862124b6245432d463b8806104c6f3838d14c116262f387d306a618ac2e784ff026e1e7c1d884010aa61bbc34687b717520e343ef8de712a2106420989011bee380c4a483ad192e2ae40b78d588aa70ec43cf87b706621fc44a28943122a25443ef838d175a2984362876f0806584c5d444018f6e0cc43f88b8d071a1f7c4a8890112861a343778de71906104c44b86210bd22a6c3218c76826f179c3e983530c56173c27f83b10f3e18ec37087d90f5a04dc2a98951129e23a4478856d08764a2c20088971c0618842c4837b121110062008403082a1a3c52a96991481154e1d887cb0e921f643cf87b70fbe586435c954d13564ce447a928f122a18842a9468f88062af209bc5e70c5613fc3e983530b9e18ec37087d90f5a38cc1f38df70dde1a341d8879f026e25444808949192e2ae40b784031ab20eb4701413787ce1edc3ef838927121a3c1b490ed1b7e0dfc1bc8d431c06100c09b47d98dde1a2c1d891ff0e921f2c3ec862124b6240c55989490c86324a3ecd1ff0d16225c2018ab28dc30f9c2f3862b09fe0ec43cf87b706621fc44a191b911e6254408487df07120da401b89ab0ed61b8420181e50f5a1f6495a842906da1be439595510f16201c321861e93571d243e596190d72115c99c85870c424a3a370d5710d8a1b3c659463b87ce) (ReplayFast.packedGroup 6 0x551465c53c186062d929dcc34d26e94eb63ca877f2d79479e38586fb23cd4e6e34c869727354e9e1f2822ca74334642b48dd0a73b068c270539ba7ee462a64ac62319294e5e349869905624e56137822ca72351446b4538b858608b29c1c32f0f4a09ec107920b23de0d429aacdb30d423852991d389013a455298fcdaf0d42383a97dc0fd28a540261a4834d20114866196838298b7316c65651b3862e596c90c4c5bac1e316a491c495236518ee8c689230c754bde7c18fa3053a3992978d60f19590b5e3ba82d6a5cf05b40ea52e18f621894307879f2302461c9dc52dfa3021f7a96dc6f925cd4b4e3a784a30a2d4b3e02d80570ba146163a2804b008a128c8c252cd80ae016c2ec52c98d823032960c05700b6175295bc48f092a1432950c745095a1fd428687690a221904a5e529382fe1864b34528f808e012c2d7528b8f1654f286cc7b904761ff41fa896912ce249445090d90c754a1eaa9872d2672537a941c6551f89499607a92b6a4c3012ca5050a58946134c2178510a0ff5ac4214507987ba4292376d0791e4615a483f42db92ca22ac4b3889b12d2221c8ef872104f60cbc1e987a5041e44e4151835110ca0d5c351848304ca47c2169c2db0dda0b4a8eac73d23a9497e1ee94eea4bb031491c92ae816b18a42a696dd016a0ef44b286ed1005496e25195e0a4af123423a44b3862e1fd438584b32bd9493e3fa95f30c1549262a387bb2c7948ee3dc8802a44715249325221895e02fc28b520f8d1659d28f3c09f09d1475e1f893c2a3ab0fbc2a8823b23ae0b528dcd37707920f2c3c1878b067a1c04384829521961adc2178028a36f0cec14983cea32f1124274462b862e18aa86ac3fb21a941de03f80289c4b1fd4ad44cafa30232bc2d98c88996f0c5c01b803506dd29d6299940e8d6b29d409b8a68862f389418b86b5196e1b3c4068abc9e433c842b590769c4b1ad43bd8e24a2f71b3ca7c957086a7128c1a94e059c0a2f528a6cbe9026e303a702c1371805095602082548fb70fac3ed4df78e5e586a6acc4f308711ad635a8c710d6a35626ecc1fd052d361e6c384e09ab335645624d87835a13926acc6b5062e37dc4ab4bf78e2613824abcd8718291ad64ab86b4978b453460649578f02589c5fb47ad94f60fcc52a46b58d6a15dc6ec46b595362f1435a83170f5a189cb07881712ad2fde5fb86b51ab218a46ecc317196e2a6c97186c3157135665538bf7862e2fdc03d86b51bb218a45ea831717ee01ec9718d5917c9376618b919717ed356665b86c3062d2fde6ac8df7102e2fda6accdf7178a1ad418b960f0c4a30125fbc31722f632da5e2c3170f062f2c03d8bfb178a314c7028a8c978b0c5c5e5807b17f60f644f186b5196e1e0c3bd8629151a31341fd8dd924da4f6c0bd817d0e125874b7d4b33978a2fda432c2a9019e0a8a1cac39510c91ad635a8b33062e1e0c6ac4e3380f62f2a35acb33062e1e0c35a8e330bce46b6602919780f62f628a6c07b17c91ad68a68cb7062e1ad48cb8b330f5a1dec36795710e964b14aad8c8516be496c39f896723d5465e2a487b12c1e46043079188a29b0c5c8a685490f62205cb0791812313461c488865aa30f45d4930514d862e183cb7951378bce283e5f4807b181d1ad635a8817141d35f61f9914c941f2ccc18b8783141e35665e5807b0bce2fea507c31723021ad43aa87b1196e1dec71991d31ab210f489b86c3192e35f492e8a0e9ab338cc18b918116661eb43c185e71ab2460e03d8bc09c6738cc59946b596660c5c65b87810d6a460c8c39181187a44dcb138c98a30f31ac8c1c3170d9e32da8c0c5bd2c1d1ad618b8cb70d6a1b3c59983170f6232dc3c0877b193231ac61e91372492455c2d88c850e7618d496785a48d6b1ad4599517b8d9e303a8b0c46d0a19453613f90a2978b01ec5e24d7d8e961d1465d4b3394e22ccc6be913f8ffa448653d92ab14a935f618b8cb70ef6259c54686cf0d862af455c874124b61adc2398a9a96670c5c593c07b14e110061ff84008f5716cc97d43b3964e0fc459943178f5635f418b880d19890c5e3d5831716c20ecc1fa8bec87671eac56087ab076637dc60850fd8f7a200a1d9c7ab07662b02837c549087a184c2b9482fa0de4012264c6370a1d0ece3d58bed0f560c5c5b08c6d196e1e6c26483b3190d132619887bd0f560c5c5b0873f0fda31b465b868b0f361e042a38945115a259c49d880302b618a498f8c9a87671ff419887bd0d1625a44b288ab2a6a24ec64d815b22a61264253960b187d0c5e6be83170f5620bc6088c6d196e1a2c3cd85310992326c56085490946556c061917d195a536c31086470c1e115c64387bb0b66161c47988f5120254d44b392d512920ecc375880289931eac18b8d7d0a6213fc56043178f562b042648621196e1eac61f871f18da20bc60883171afa1e6c3c080c32c4e326c2a4849b0c5218946438cad0a6e2fb428787bd066211ccb4e8cbc89931eac61f8cb718da0c5c5158a271afa1d543cd87810992382eb138c9a905f1eac70544c98936184c2a4871f087a1fb43458d43126644dc482890311b624a447584c9098a1cec2b98261090e03440a1882e862f1eac18b8b0d04f609e46088b611c170f84a778ac0862f0fac6be87ab1c162d8418b872918da43f464d86e504ee32dc15f82c30412)) (q (ReplayFast.packedGroup 6 0x34499b95b312fe358a6a5c70b24ce352a0dfc6990d2e011403e81bf005138662ca850c837f1e4c3ca81bf037a041a5d3c695174e2e7270ac4b508a5384e1bf932e9c230dfc9ba4e0fa7ce360a6f7c0031bc237ba6ffc1692b4d37be00180ab0e061c2c6a285108edf04ec3b74de38e061c2c2884de189223faa6e8ce350b02351a6a5c6930d2e114a6a2c69327cd34f61bd94808af7352c6a2857b0afe34f26a2ce1d0b0a35120ddc149037536ee02380fd15b136b699380949aff1c2c38185129aa7123ca1e4003800635fa69dca85151a184c553400383e6000a68fc7870f26011c02585aa9a0b1824453c70b0df63412452cca918ce183c64b440d914a32b2001c0031a3e103469d88a7231534160cd8d049a77000c68f870b0df635fc0cf819b1c2a341627491d299c7011495e4c9f892a1742631c76726b52b5e1678e3895ab1254a1a49a1892a175a452c6930d2a327a43ec0f522a908f609e837f047a0e5c43e88a4914f061c6bf4871808a378241fc6950d2e495a206c0031a3e067c6bf4211a37e50e2001c0032b6a378c084826304be3744ad58dac8007103470895b51bc605040018d3b01d620fc6718871021e215c1088875134121c6ada8de30d261a641a0834d069236b46f782b9046120fe0018d3b01d6103470895b51bc6050408487030d261bec0688211021e0d041a68dad2b560dcc6e88dbb0ed20dfc3ad8be8842300fcada8de3028200b442b942b224d000e2068e112b6a378c0a0802d008e20fc453885715aa000c682803d105a46fc4388ad71b5a0d34a32810f1aa603a4005821115b2338ca5282a129ee56ec6f74ad98d321a5c019907695af10347088ad5005a20fcada8de30282000c682803d105a46fc4538857008e04243ca86990d2e1dfc01b8ad706820db408780e901da00a46a9807f19c656f4a524ad7ab6a0424ad58dd1007a378c0a0802d0d261a641b982311b760a64a034003881a384456a88a710ae20fc02395b51bc6050401686930d322b5c6e880031b5a00dc97d8d5301da043c1a0834906e608c46f78dbb05320ae4ad98ce3237e2b42001c8a710ae2b5c6e8840d1c222b5441f80472b6a378c0a0802d069a51940878d530006002c97d882d006621c4671829d04212b5e02395b51bc6050408495ab1b5a0d34a32810f1aa603a497d81c300be04ba56ac0d31ba2109c6bf48a7881a384443a88a71343034c066939d1ba234146dd898184d625fe172915e914f1034708883f2b6a378c0a0802d0f0e1c0c37d877f224e010c020803d1c1e36ec68288a700de123c8af8e130fd60b943ee8dd10ed21d6c66048a7805a1034708883f2b6a378c0a09127007a34140218e0f287a141c7098e190caa01046dd95b51bc61a4c45383731b5a0d344d081f31afd229e08487950d2a1dfc876836e907f11dc242847b2b5a384a206c97f1aa603b4ada8de3028220fc1a0810f10b2229c08487950efe0dbc1b6869521da36ec6318dff081a35fa41fcd7f084e2b546d6897f1aa603b4ada8de3028226040878857107e374456b8ce3053a2b4256bcdd115aa36b44bf8d5301da56d46f181411302043c42c88a704ce52ac56b829b2b512b5e349869515ae440c56c54ab95aa1c3437d81a1057d440eada8de3028252aa56ac97f1aa603b4ada8de3028226040878859114e042434995ab06e637446dd910306f2105c6ff4ad180ea033c04a498192fe354cada8de304ce0504084802d0f0e1e4c3ca878d0d261a643bf834d069236b46f780372b56006c11883730572374414c8dbb19c6033c0209439107a20c49a795271c1e13dc90d497fab6a378c6bf897f0692062c6f7497f9afe56d4084870b0f2a1bec34c86970efe576467195df1b5a0dbcae28def28620a844c0897f031a4fdc70a84e915aa2b443098aceabbf35fcaec95b502121c3434986fb0d3256acaef823103160b0aaefd5b50f2a04243bf95c506d957660c48d7eab8b062c6bf55c385ce51baadfc34f021d56f6a7b95bb833238529cece110d261a6406980cd01a237446828ce31afe068463c939d1bde36b414c9444ab7315dc4aa55b5884a35faad9c04104b620b2a93c4772a4e11fcad6d43d1c1d56ae3ca877f272e0db4a1b521f81d6487aad4c1a11bdd4e7638586fb273a4c6a11ec25906fe08f2ad3c16b22a92c1e39b873b160d568634a86931982357c65e55998d861b0466055938e061c34022804905f9501634a869904d60932991d4051add378601a86990d2e021407b80289b7301d444945dd982a17745d84cb78f2a32dc3bf93229a7337846dc837f1a715016a028d62ab231c343ca8415083a0f1aa87d5911026543aac8c6932b2233143618cb8ab231a5465f495792ae31c2a96c7c10e7a0fbca96550faa1e330aab0d53d1b05555624484871c4d54f63598d62aa73073417e552789061224709551d8d2a1a649f1551399c633ac2b48ccaaa1f1a4c34a940ea817502c68853a1a742376aa0fc70d0f2a507a42fc85f16e94e563498699272953de67184c11c2153d66b4829b1ae544f638686fb227953ce38186fb0ed153c66708def097e37caa5dccd31ad20a746b054a18d321a5c02e9608a90708b41b182c2a8cf0b346b1545384d6457aa28c25f04c63692a1ec6950d2e165c23a4d9f9b3e1a846dd541fa97e0f32a0cd4191ac150763088c9ca81f) (q (ReplayFast.packedGroup 6 0x1e4c34986951b3616bc2c28c7d13da50648d8826f2b56054c4914393829e033c06480d1000610ec38586fb0d2a0e4c2e0857f0d0220fc33986691a5a33e46b48d831b2a366c4c08585098655842748c228aff03442bf45c18afe1e1c3c986810cd233e427b85ae8aff1a0c6c443938f0e1e4c1c986330b510e4e0a780cf0192000c1c9857f0cda1a142e08d2d0ce219ec2bd841b1a8d1a1600186951b1e342c6ed86710cf626042bd8e351b82130c611466d800610ec38586fb0cf213a22e0c64f019e0324026805100061a4c34a868519f235a46c1898108561604ab0845f184631f4465843d11ee17022bfc393029e0344001843b0e061c2c37d84e51b1234fc70d8e270b0215fc333850c8aff389c0018e2b0837130c2b28c168727193c0a780c901a20144001843b0e161bec41f84e51b1234fc6848e270a0e38bc2bf81e7072635544388d230ad220420a7ccd3029e339420d885b19ce033466481e70cd9216e340844c8cdb053c672841b0cda193c66980510d06000c21d870b0df613dc2728cef199a1e1c3c98ceb0b5215fc1c98ccf10e2544c40843938afe000c34980f107262a5421e8a808cdb334c338866c889b504c41f441b99a6000c21d870b0f26106c0cf81871a0a33b220dc14f19ca106c677844d107e19b2226c0030876053c672841b19de5024a898ccb089a3332336c50719ce0334664444d8aee03ac02693308837332c0a78ce5199a334c026805100061e1c3c987950d261a64310841b0aee16a40aa848f0cda15ac2ec8ced034a33848619431089a08c41a78cd68cdb4cf4665444190ba048a20dcccb01d6000c21d87870f2a1e3434a877f243a123ca898ceb0afe19b20a7cccd029e332c075841b0b0a000c2158c4a8837053c66684411992216c67380d319b6260466c8ccb01d6334c0278421083656ac66f8d1b1c21216e677844109f63322336d4150b8511060a78ccb000610ac6668cd300a2032c66d866d10c633b422086a119ae1084ad54441800615ac22088bf10b64cfa431ccd30196336c665804d034a33842268341069e50dc66b466d819a339c6778cd30ce215dc2c08ceb02aa327a0a7cccd19a6053c43185770b0a16046778ceb0cda234466480cd193e339a468ccd31a8a339c069842719b5218e66980030856333402680511a9633240658cdb030e333c078812310c6234422f86b3280a33626a5c003085633344388ccf01e2312a6a2c4f719ca161427d8cee989701340288c4a99030d3c2264c57800610ec98f86b31b3d312e99681228243574c0904c498352041a623c4d70c3d310e129826504ce09846218dc6988b1a4c34c8db518f250b2621c70d0d261bec34c8da52906329a408c6930d2a311c62294151896310c3608811189121f6023887c98ab10640da4ba7808601046de4ba59ba2387a5ced2f118b12df6129915f2859261e62b897f8d86315247dccad2c1e2df2478c6931ad90d8e0e9850c8007000c1b184251a8a53fc37d877f0f0e1c0c34986950fd6109c0f98feb09221da440c95a12ae245ecaca48738e061bec3b4852a8b8f346c295c695173a2e9cacc86cf174913ae3598a1c88a703c41c943639bde000c67c8de106c63584130802f008a00e434a86991b12121c2e394ff1b1e13ac6b4939112fe034c229887329c634b407a915500fa52ec9f18d6319020d04896445381a621c46a6883d11c6114c2958d9488a71a4c34b942908a6334c25a807528c514aea7f8d8f0d261a5c32b8e150a5513ae2e394ff1b1e362402280390f0e1a4c34a86990d2e1dfc4c08d6309d60344669942900fa3654014865701ea34b42118d6f0fd61f741bf8cad17c61a1c283956089d70d8c6b089811ac6171ca7f8d8f10e236242438261005e011401c86990d2e23c4669807d005203a407a8d2d027e13ac1c0837f1af2104c6b748f19ac601046a68d89090e3584130802f0d261a5c03a88f1105a46fca4f845291e353fc6c78145084635ba2e3cd89090e34442e38cd301a223ec4c38141028635bc4788d8e930f0d8c6b089811ac60104130802f00721a4c34b882d237e261c6a68e15290d261e4c08d6301b2011434c8697010a4bec0148d2d01d213ac1c095c31af123ee6c485c719a60344688848706c63584130802f008a00e4381870d0df64e443b494bb0582261c47d92fb1a5a04ec34986971c2a026a47dc98719a634446a69439107a23ec41845c79a22171c47dc1431a95171e02286970d3200e403e802901d234446c483631ac21a4c2e380d31ad226046b181f711f60b24711810f10a221e49b78e0e9c47108c7114c5d9af235844c08d6301d234443c987951a5a041c1c0819526ca35cc42895be91f7011434b8699007201f401480d50f261e5406288fb1bfe041a47dc7030e161a540e8812d2b99171e34b869308a60d8c6b08261005e36242438e39224e23ec41888e3096a136ca7f8d951a22121c34986951b1e195c2b3852b18ba171a71cc6930086383a6a5d4ff1b1d25fe6b787870efe16c43ee87eb12fd0d8e1b18d6f04ce37846c484870f0e1a4c34c86970efe53fc6c787eb028a1f744bf8c79272a334c14c845327ce034425a8d830086026a4bfc7030df64e443b48cc086c737846c486930d321a5c1388ca7284e08b41a083631a2253fc6c781431a9650a40168299090e1c3437d8cd30586) (ReplayFast.packedGroup 6 0xea422d862d089a3a1c7248cdd0ac615a4504462d80be018c2ec96672322187a226c9e31452117c955845b00c2017c1d480350072018c22690630baa1af483286130c5a27e235ec0350072418c26184bf0cfe419a226c9e31452117c955845b00c2017c1d489a90d7a19d440884bf006a216c2b4844c90b719e478a4811806a00e4789834f07ba415a35eca2913c6017c01a803700720184031845f25560ea422d86bd1df63ff42b4856b097e400480194991ffd1af602f8033006e01841d4845b1cd51a164e2807b136919ee50886cf144119ce34591c28ce30a7c7fb466d9ef20d3c7d34015802a202c51945c18f524a22171c3e905c515fe06194d529f90056514801513c6117e4da81371389005600a805f00c2018c95583a9231e0f740b6880f0bb225c4514845b230200d401b905b20023c5c1a7896e88b726d44d4838d1451005651789e900be00d401b806100c626ec95583a9135a0e3400a89f70baa16d48008f17089b0d3c1ee905a802b26ec51789e9255626b41c6806100be0ea401a80330072018c1ee801520c6531c0dc401593d2463c0bc89fd02b628bc3cf92ab137626b41c68015065a1edc306844d0d7a254433292de802b017c00a925f025d113602f806307ba49a43c587970b5219d42ec442180e603246d6932488371a2c415888324150e4e01b80392b8d0b9e21e90b485c70c54ac340538856014c46a933308b5085606c967081e7122c07941258eb6121c9144051a25e4b64124404da60a552a005c0030f261e5434986990efe002c0268d2d0346066c0c481a11a8e343c0838d370ad6053c67a80cb1a6a31e469890f10d4250ca027cddd01963432026c00b000610ec38586930df61a64027819b035236540288c79009a362427084bd283230ca026c00b009e066c34c869300a231e40c78d4d03523654001843b2832049467c8079009a1a4c34a8699156632cc0ea82e32ac10136026883f09e615dc9958d9a824b1a643498c79000610ec0cd94190d2a260427b956119650146005804f031e066c0d387930e1606a43048d9500061a4c34a8d690196034c67c8d89029e13dc08b8d8300a215946c78125284e0dcc991953d17c9049637d8d950e1a0afc6b094f50cfe4dea028c70d0df6014415f8d6129ea2bd2028c6930d2a509c1b993232ac22f22027c00b009a0144001804f031206540cb8d111b2a03ac2b5811110a2232c0928d690196034c67c8d8909ee13ec6c1947d1b3504966b98d110016000c21d87950d261a643bf8c791ac20dc41c9404f809e002c026800308761e4c3ca86930d32041c0a781251a2233e407580cd019636246b4849518f250146b094191ac60b9c0d68d73069e043c994821485cf031c0058033280a344400186931b2a15ac4eb932f23624c8a092c7930f2a041c027800b0066013438586930d321dfc0aa81a30342182409280cd0196113434084950ba215dc1738c79280a43c420d8d271bf632046d9441b800610ec34a88a523a612d48f391550096345c025800301d615ac9a8899d1be20d3c6d742e7800635446ee8d1901e215ac99841258346000c0aa814f0d261a646798d0d0ad6049463c8d0117561a0424a85d10aee5152092c003029e068c686856b0342340c3ca877f21e2106c67e404f8016000c3ca86930d321dfc0278c7905ce10840d090f1024a342c6798d0319fa15a420dc34f170504963ca800b009e0b9c20d84210342068c3bf86990d2631e48788003019a11340928d251b6237e471a86a1069e5042226c7930e161824001843b0df6138471591d303ce34ea092c69900161a4c63c8003282620fc0928d271a2a508c2b294ac824b000c21d86930ad204946f88daf263e50ca210c04d0006363c6888cf90ad203ac06681111b122144a09883f10ba51a46c1441b8d321a4c63c800308761dfc3ca8189032a363c6888d611ae60dc42b48393869e50645bf42e78d32002c3498c790066013406387930f2a01140a78107031237fc91c82e718b9013e0278d691b1e344406580d319f2362427b94131b0604962c08124809f002c3c987950312041c0a7804f0726342c2c0841a872715dc06680cb1baa376c41f85811ba5013e1c9841b019a032c6ea9413009d106e6808d07089a2eaa1c9c7930f0e115c2d5804f019633cc0928d0a829f00cc34c869719c5049600185691899013e001843b27423132005c04d000610ec38686fb029e033c1c9857f282620fc0058dd31ad234d46ed8581009e067c0d28d1927420b0c075935101262bc2027c00308761c2c37d84e908363772005c57f0726504c41f814f0192031c001843b0d261a542e0800b280a10846968cf91b1e358cab08d83070216046bc8c7d05ce5064a379397284e06ba005c5c1029e03240058981084233e2005c5c10afe0e4ca09883f009a014402780030cda10846c78d632ac2360c215858108be0494469800b28c119b62e084211a5917062bf8393282620fca0285c1084e1e1c3bf87eb1ade1a546c795610fba2f8a2e0d405084e4c8a2bfc57f029d0e4e0a783930aff03446c480cf084e37521c9c66d029e033c0648d0109ee15fc0aa849507261702336c4270afd19a6001843b0d42367c9ff837f1a6117063c3879309f616bc2e8457f829e033c0648cf91ad213ec27b89812ac2360c0228d2d092a031c001843b0f0e)))) (q (q (ReplayFast.packedGroup 6 0x548d74c1d802a459a5e4c01522b12eee00a915492c700544b14bab802a4412014c015005101c600a807096a7005439493848b3b0a7c14d8e4087670ecc1fa83f3177510260b684090b392cce09581dc95e3005424a919a95a3193c9704abb8fde488a11ec25904792a2619a91b295030fac65b40b58f7602d253ac79725150956017825493af583c59948478082211a4a6c71113ad022e045894c8d7f191c35f46bd8c221af23ecc7f70fb128ce1e99382945f128c53a4a298f4641ba510c71f221526d61e989b494331c7caae4a11862e43ca087c13b021d2826076944a940f11e4a4944b9895e12e21a2c48f06890856172821493fb19045a949f98aae4e4a222c727088927de18b929493e70c5c8da49ed862e4e221b5c31706d50dc618b837086db0c5c1b649e9837a4f32461c7a31185211e0fb884691fb1cac47e49e38f725a724ebc7012485273e1f5916c938b3fac88349bb862e43c24dac7a528350236385808c86cf00c41b349ad983a000a4d4c25b26cd043e075810e933b00541598c7900fe55fc0cb9632932f0c54200498b93f6183c4f3497b8df21bfc28849718ad603ac09d935092df1dec3c085aa92a7012c02385552999254632b8fe2929b005414994c086df0c5c1b748f791ee460465685b3153123de5448a870b6e2a2a469c29f15a1234600a90e891931a842b48b7e91831c645f0485b84e20d949dd8866880b030c3a9840524791afe00a87530f9e11cc35f88812442091c8b39217025a16ba408c49518c50e5e016802b1c89049e12c837f072e511c093479b859e0b34815476f9d9e3b241658ed48d7b146c8f6862322ea2444ac44685862a4b64179912b299d0a8e38e827906060a8a33dc32d071a00ca2f1c13f027a41a22b1c0150f161e5c9479393005113061f98aba824704fc09144b985220304047445b857a0b0c0fe822e8837104c96e43938e9a554c9ef954e868b165c9f5802508e9018e1bd944880c3008425496b5280213a202fc71309c900de181950a802b005401b8a3280bb1e2c2f3403792f600dc51084030c96202c44b8a290d8a286201cc34d1eed00de4068015146500d613f91d480671e9496b401591ee00d401b80150d7a26d44e2827f00f619ec42d8a28802b26a4031805f0836288447b873f0ff21fb400a805d006a00cc01b8061097228a43d887a10072262c19482790e3a368c77c8e6908b620647f78393068a24e449b893510222514496896113f2178cb564039897228a420d8a21006e00e426044b980c6106c00a805d006600dc0308685065212e402e841b002a018434283290ac628443d28a210e32018c02f88f70e7e00cc01b89b50f7a1ff425d8969138a477c48e83db11821a8c3ae8e6d097e273a25cc3d12b1612e2342c06300be23dc01a80371df2116c7f783491fda104c4da83f51fe1116e01b840f1fe20fcc22d40638836288447b82ff00c519ee4a988f680bf106c510801500ba00cc01b803900c2017c17f8329083a562c25c8a2909831b3c508872d0d5112e620d8a2111ee1cfc0198039102a158c5038a110ede1c6449a875d0a32146c4e7872f09c9017e20d8a2111ee017c031c30311a6262a02fc68511ee017c514839300c624d21c9c79b0836288447b873f0fda00dc01c875d0cf60e4c35484c1139e1cb425f84b91316373c956479b8836288438d871d139e262cac388c112a22712260c8c913c61e6c473875d0d8a0e4c50c89cf097e130495c92e313e5017e20d8a21102a017c50887a9119300dc01c86aa8edf23dc031c9610ffa26d202fc9e3140e017c01c80630d821a8450c92e313e617442d9904c8d0b106c51088f70ede23241f486850606262a464c035006600dc15e898b0606391c73d834f11a11dbe01a8033006e1074211836913521dbc72583471c911dbe1a7834d1d091a16019840f1cfa0fd44da441b91ee1a144b789a90836204c51487b10976116e1ee89c48837204c342841b129a017c01980631452116c14e881713c617648c08e8e88b71a144b7805f006e01841d4845b1ff11a164a68035006e0f444098a290ede26a418b90d10d091dbe1e8876e8837106c1e88035006e2324468c9a9062e0da486889b5073e271403d8a289193106c1e8894d0edf0f4c4e288d112f5106e20d876f142112ee1979320883725bc4d488f7129a09e439f87ed0e42083c905841b110a232485a84bb006e107c20e8f7689771264019803700723fbc73687670eca12ec27289ce92df23dc4a6827912a71cfc35e89b5274a27124a6c94d006600dc4a9898a929b262c4a6881314512536019803712a225344e249518f620f4447b9321065e0fac4d448f7802a265a469c3e92b0d234601a803302da42b2460c033006e0a241ed93d690c71eec43148bf8f621f7a438c7412085218e31387fa8edf1c943b7485b87a22302408c035006607cc30c81b88edf00dc01c86a88d7b0c5c8f1462d865a19ca2e0c70109c911363d486aa802b00541ee94ef12f500564e2801513690b8e2cb85d0802b00542268813144100562e082e3131618b400a87372d7e26a2316c44d006a00dc46045c187a2005439b82e32d82262a2b1c0370072170222fc03f0edd1136514844d139e00cc01c856114421b3c1c98a10889b278c514879f002a1ec425a87ed00be00d4019803900c226d422f92ab1352) (ReplayFast.packedGroup 6 0x578a172c2e510b309ac12443d596da2e3c1f98b14872b572c1d6885911760f52031c13b06f60e540314e41a55e00a2568c54915a129d619e8a749497299c1fa8a4a9c4f15247134d4b871a08ec7fe438587920f2c6a5878b0e125752093c391070a04fc3ef4121859a0482006c13d024d00168ec8569000a00347204a7f8986159453f50e9887233aa747c27f1d1d434e373964895db12442a14aeb95d616cc57650d19792453a867c28521931a4c3968714a17f0c5cb3243b78fde146c24d875d126e24041db892ca16f1eec31387fe9c8f011449148d589224d6a421c48904ce1f74a59445d83fa08aa229c0f1090a114c8c08e4688571c143878510800300fc9ac80ad0002208204cc4790856026422e88d51085170e2c080eb0b8542b60aa85d0a0ff29bc1c68cc0968b01ac5a250798b662c6431390da92b31d4c4ac4e838ea63a0a83bc3d12d8d3b0e3148932959b007c7614ac9959a2b227fcc20304992f0e90e8ff908e92c0675d8f8f059a3e7a57ec0f129012bde57e86250c4e2bda57ecb010c462bf25d9c3f517652ba61f783f317852b265648ae8a0df0c0c01a41e983d20562834c0d900e12ab6405864c95272a445498aaca0cb128c3a5851095530fcc5544feb840a0a5c761c01d067d3a4619687bd2c913a0e06192309ceb1e8c86795409747436c8624b9983fe08c25c8c185003e0cfa0e6c1cd0c9927fe13d89fe971309ec1de4b87971218943138b8697132e443148b88972b2e645ca8623171d2a7e3d187a717452a4e5498a9e9cdf3a44338c67105360a8474146718ce239d248fc033123e42d2721c2a118131a845824bdd81d634f25abc06900de0ca2597ca6f07ea2942554c3f1163d16762ce8ec3053a390a54ec0c327e52a465488aa90c462a72548c6270c4a2a4256ec34f1191291652c83f514892b2656483f515b92b367f58acc963700c4017802b1cdd2c465888c0917ba0fbc5ab4b1196222cbc1fa8bb696230fcc1f88b22958f2c4456383d31635418e1f88a56a0af0fcc1f78a72a09b4f7c119831905e93ff63de83829e5b03b40758f2c9ff30094013833e9fef01bc03585d096df1a8424186de95c72dbc1968bb489e30bbc2788714959b2b8c1f78acc9fd70fcc1f88ac68bdb126c30885ec9fc71d149f24f798a364bfa78dc733120e5b6a78bd00520aa0d3478d4f13866e08b2787c49b0be112ce3a990d2896312c42594f058c82346277dc0270046157a0bdc33d02f60f22771c3fb2bed3b5639e964a9d9f1e7c96f4ec99e363c3c1bc8f049d2f0e343db87de9d1f1ce44154e878a92126c21e868f1a8639ec490865511ba1312742d07f015139ee21e91a90d1d39e62c885ce9ce3559c4b448798f4e0cbc92446dd87d206ba007c6b30dba249c465887908ba003c1204e6d80da4a5a735c3e7218539a61978672973f189c3128c7697032e045cf87a718bd2d6e39d873716b5393e21984509627182407d811a90bf217c1f883f51625392e07693b89c930dac19b82489c8f04fc2e291db02451b9e37586e72d413916a42961f02613906a4484bf26bd058e07881629c7305e469b4e2f8d261ea43cc4e278e66189492c4e238e661894b264a8987b22a22430c6250e661ffc400890725c9095e39694de824b0994092412184ae218442480af000a001c0904e1b82a6523270ac197217938461f992f49c1f09bc1b5428f851e0fe417c4bd18f7a1ccc48386250fda183c2a485e90dd61bbc401894312c91cce312896b0ffe18944b588011c2218944b58dff218a383c65d92eb19821f1c39995d50f761ef45e84e118c4a25ac8628e0f0e7e1ef45924e0f9c2a38444b586250ffe245c3dd8e0e9c2b18944b58dff122e2f92708c62512d64bac5f6862512d6245a707d20317a92f465e886bf14dd37fe39d923a8a0303cc28096170b4937c6084838906d937be864947e9ba30204054441b851602740b591f687bf0f7c20d49bda1de14423b6c7ef0ed9267e053958b24cd260e017802b1ba239b44c189bd07a6267a6f0c4d3013e348a6edc4a5087136f63f08db08e931cac3fb8715052a1d2401449a787d20f9c1ee83d1005600bc01689c3134e262413d832f1bb60aa4442889b1b7a0d5a6edc71d0e46287cb6a89cc9bab3a5c3598e789ba7126c9234dd1805600bc7388e730b02393a6e7c0df065136f63d389e09b6303e4aa446a3805e00c43d286a288370cd420d92269b5f1524ae44dad86ae47bc154487586fe4be242bd445069e21d442b810e9b4704fc0a18ee2802b00546ff487d802a21f2491c0151245367e00a92fa9adb0054a5f4d55802a507a6a8c015273506fe00a81be9a9700548dc44b3802a12ca0f0c01503c1351600a92609a7f005483c4d37802a54ca69ac015250926ae00a89aa9a630054b7a4281802a0a02691c0152c65346600a93c69a2f00549e245ad802a16b268ac0152b81343e00a92c69a1b0054aa34d0b802a42fa684c0152aa114ee00a853a9a0b0054a904d03802a4572680c0152a4933f600a950499eb00549e44cf3802a5432677c015234933ae00a94c499c700548d84cdf802a42da66ec01524a1336600a93f6999f00549c24ccd802a456a665c0152755332600a9308996f005490b4c9f802a47ca1e1c0150785320600a921098fb005490d4c63802a4852190c0150641317600a91a09847)) (q (ReplayFast.packedGroup 6 0x43a6405880f0b9d3fb6775834f06923fb27e7c36d06d21e54157412186fe04826cdcf2f22da00fc90f4bcf82ee17fc87487988b0b1a546cd8d6f1b0634b46b195610b0a0dfc5e74d91807e364222fcf2f1c7a117c2b58f9d0eb63f3a8f7c493086140de0379036a3b70cdc1b751b580d201942ea5055a02a3d0c4184e7f806200ac73f503780d6175280ec26704ca09847f64e3d9c7a3f82803c15707513fbe037935c8f371e6c3b74de3a812378a536c4a32a3529ae53686c114d50b1637d870d05890ab615682b70e293d3637d870d05853d2637f929e9e7f1be4b454c2d8d9e1b1461640998006558467c8d891b0602646694f1f84ea0bd478ac1fd0461004ea3c801303093c2660e85109dd73fbc81b834d1e11021e00f808727f92c8e5bd851b172d2c7658e851b16453a8e7518f489dd34684a3b8e2e9d933cfc764825f05773d3482a838120390abe15d82ae9dcb0be438985109c973cbc7bf8f651c963eaa336c66d1dca3ba41a38eea9e033c0478a8f1f069a401a82cc3e9064210a201ccee700723e5a780cf1506920d1c78046ad8e3a1ab26afcd5f2ade32ca7ffcc0d0d82302a78acfff1e2a0d3c82c51b387d20f748d086932365466e00f91daa0bf0fa42145045a9224cec8cd4d57892a355a813c26d1ff136460218d90a03f3bc47e28fab1efe3cdc7b28263236904ee09d8ee1027a3ba274ac253049e405273fce951cfd3d5e82280d3019e39827a7c0212b05369691c851699b75064a5d8b04956f000c15e8cdb1b92390c6d24aaf956e2ac43628aae9e8b3d1482f8f5706fe409a7a2d01f1e9e0de47a2501f86f60e0480f51e986f60e048104f8986f60e047c451e38c96510255bc6cf156d476e0118184a36346c47cf8f7f05363ee28eac611154d2fde3808bf6a387041c5dd51b98d2e47a2498c195031e24c28b6c75b1e6138f63ad8fa29c273e5c7988f871c263b9a22fcf2f223a38f422f4f43807e3d0a7f5cfeb0f310f161ee83c503653cbe8b68ef09c770de47974ded9bda38ea498c66d126146d61bd8e4aa36751dc3cc4ded81a637b28d8cf371de23ee47bf88571f1d46be1f4931aa353524401381fb294d3a563ad8e94801300c4418883d098651d40049244a34b532c01451a1973208c48cdc6990f3145ee12993ef202945ce14d8b04a2db1d6c7734e3d8a321d6c71e43998eb63e5a12fc25f069a0e62887c3490731110e01786a10906110a674c47f19d1117e887845f1e6d3d0e02180411e85457e01f915e9ef7012413580708cdb19b41a4834d1ef524c64988ee9068e3b928b3c701051a0a14a70515f807a3a823a7c74f103121b6133886ca2bb02140e481848277050409d8f32a0d30114834515b802602a2595d06316554566111839b06d14556137827306d1441e18b83a10fd5411672b80d11f3d40ee60e90de9d9b3ac40648e569c7f3b3406880cd1c7d3b3673080c91d753a8e81d837b208938f67cf8f31090e117a71dd30f26163b32718c37b25f138a68fe8802931f1c744c748239046150a6fec6fd0e1e139a6fac0bb01cd0e660a09371073137b60658eba9bcb012c24580709a9f01246a74dd7853a2c126c8c03d1d4535d614e8c089abb032c0678e3e9aaf19142eb4d4f99d600a40fd83709a830e7c40c4cf1828604ec79c4b958d321bec3ca94e106dd2e1e06d8aec964303f4099486d891250ea42ed49d02612156070854290a307148b9411386f205049b9811288831c9c43642e38e5a1a9206bd10701ae1fd43f987910c9e362c6ce8d910ca6365c171844101a2034c66a8d6b032e06a40d684231a9e344c6ba836d1ae228241a4885110ba21542bb859712aa34ba42acb8717290b8e247813910aa0b8c6974855827a04ec6b88cf11a25110624784411a5e165c0a685d0888321542478d8b1642121c01f8ce91a2606a40c985d119aa353c2bb936301e21102674c03f005a208442e95b90ba12c8601f88551b161fd40ab81531ae2344c016861f096a121c293875b1ad6105420e8d7b164235d242ac48f19d217640ab88549a5705342eb4cf18fd250d2674c7e910ab099c6b8423f81d6520206bc23f0fea1fcc32780d703ca2a4a06bc23f01ae193c6ab8d4119d238ec25a86571c7a06340cf81a3034a35746958cf11bfa03b40688075012e20f442a944b084a37b26abcd570fea1c3c37e94951c79355e3fa870f0dfa187c0d184e49a830554a464ce98fea193c8e9861f1c7a195471b4b218692018a11fc1e5082e08fc3f98ac4847f1c3c382850d08ae49bc11f8e0d16420fcc1f88ce9046a18ec5364ce98e221c14523842705e92c8670687f7181a18ec2128ded06f2299211fc7f5240d05261f883f31641035e0f280d71a821fd438786fd0c9e05246ab818d0312139c8e98e2c82931fdc20b8425083e38046f28df5075a0dec53240d78f1e1e1471887f50fe62a44947870f0e0a0524097801d01fa355c8aa80d7018a0b24286859708ce38a4a3c8c9f0ca2094c6eb8e2d083e068c6fe823f19d1455638787050a25453e3f987f50c9944ae37d870b09c936466ce86551b21442e166829f0841441e382870f0a19441618b83610f31440e3a9840aa1e7010401e8eae9f1b010c0208f8ca02b0994133825b202943c612d82671f113fee7d882591f292e3e1a4834f1ff52db69a380a8962b05346a248bb84ce) (q (ReplayFast.packedGroup 6 0x107c01c84cb0aee031a000c5cd25c6202c3f287e9217a14642e587d300721d542d886210b22165427c801301c2256c42a81a707ba00044be807080034e1c1e88ac5083e103c1f38d7100022acc555844317461b0452784c11819000617982f904d209dc0008fa3114a110c3608ca280033bfc39b8fcd00021ef49d294b714ed004e1ee92e3217a172c3aa80130a86019c8e985950fca103c3f487c90fa60f9c1298db116c65522129c41f1f4600e40d8825323360932009c41f0fca42f43e484b50a66004c66a8db084a71f941f4841f081e1f2401c82f30e0a19246cb4013883e17342e580390362004c12987e90b2a107c09d8d5d0b221f942e687c90b9600e467487048e9f44a436886c717bd1c161ee81b1223e040c5c84649a6f60c0c0a744cb9556110e91d8a8c80c713f47239343011213c40318f1e82cf1c2c3818167209d00e620c8038857315ac221414f965a2cfa01cc75500721d3c32440399246132c8d7814f243a248c26580d5008a17342e580710fca1f2403e8647034200e420781d90b1e165c09684a322fa49bc28687050f32451413a82b9217e46840ff8d228997248c0d08b40829f248c0d080390eaa053c32484fd1389053e405814e82cf165c28b414f8eaa248c24a895b10aa1f943e484cb13f2038432381a10072059c1e8840f109a31cc0ec84fd00fa030c2c7812d029e00a48db83e707d22db46cb8d6b0eb22c7a11fc399047e45b43ad8cfa9af746e49284b6381d237aa5a0c03913891f36382870f0a2d192640c87cd0c92275e20788069247248c01c819d0c8e103c1f396a69247079449149c5881e21324c5c0f11a7925564c58a0a924700e40d8484d83aa16540ed445f859e02c20deccad13ae316a058c0cb0162213418540c79d7e3bd479d8e651bde255201cc0c7039200e43e6961e80731d5440c80c703921f842e685cb0fa61d545bc81c3037a06440e5804502d2065482c80391eae248c4e2926b08bd248e7ab83e70b5e2d8c8d9954d27ce117a01cc16d02de031c0e181bd032202140e481cb008a0f444918253018613dc97185af0aae32dc6bd8b41114a1cd458f80389af706441e882690436555c5a088a50e6a2c7c70940c7831606440b7840f018d35c68bd901c818f031c1dfd1dd0c8e143a1aec40f290a2062063c40f0c8e12543aa953f290a07748ee8b79025616642c792e306ba150c42a8067018e3a0c1278e9523a61dbc4d38ef51cca3afc7d78fdb2a0205049a7884886bb03f429984a300e2145c86f87050e061e641df914504ea0d74a3b4d2f9cba0a747be4b1fa6f60c0c5968b1e847f3cdc69e8fc4800304ec00080cb1d423a7411f8eb28003457c418912910923acc0008f3282c701e40b14bdd86f60de47a34b4183223bd479d91a317ba3eba596cb550c1e2d3a58fcb1f16825b0459649c5a68a2be437e89c49a2739643ba8eb2994b029c8e94c958946556428640eb9dea3cec7d780eb1f125202618cebf0eea3992609cb9f19392fbe3a98ee496c7344c6978d7117ba35ea176cfe923f230c2031c2ed222100e67988f971dce3e6c01c806287670ecc5b18c1307de2fba5b1c3b316c531d692a94ed222e4e32618cc75262232546524c2d985a30c2847d08f0eb6412a94bc6f90e020bd21ccc3991f5545a60b681790c993fae14d829f1ca5162e3dd87fb22d2162a5b6cfeb16d93fb699c8251066e0daa791c4a31fd93c661e98bf29e0751dc19f8205057d26f683289bc9b0b3c8c78c83471e052de63f2881896ef2ddc3608b7899f734f47cd4cd599f61dd466a4ce99a5e36146748d129bd735247048d3d1bd5362e6c5875b1ad5095e1128256a3e300b48f8529581c6231a945c73723fa45468a8875ca5131c6438e8b049f3b47f4a5b4f779c8208ca4dec4a315f226f426f425f84be3ca2151c209054530de06d9238986330dc6184db187ce36c2766c02508a1395e72b8f771f3a390c7cc44f189e202226aecd5d1d99384e7d18f9d1c263b9a942c49509bd3be658286c116110d961b293bc9dd73be477552618c3a173a92cc611169d495e19b8d231c812e461f38b9084bf419c12f90108abf0fa40dc44338866157a928cee929d1492610082489d63395c3ba8eb090eb00e443a4fedaab21442783c4a329b521d67988f971f0e21d47734ef99fda3c1c1a38ef8a09f1dfc3ca879318f93c4ea338cf881433c4c0508cea9ebb1cbc16141e3814a078c0da4edba09e3d740658edaa48b0e7c1b552438c222bfa57ecf4515f93d767ae904ea407016c02b85d6847b3e8c79d8ebf1f263ebc166823ca3ab12542a1479b95564754542476f8f361dbc9019048a47b0d74929523b8c1e2a9a7b1cf631cae22ec41e94869c2715ac7095229895a128c30f5227853a3dfa817d339294d271626f93610946124c4e2842f0a193d767ae9067205e3b6c911c13d0241487e03f80a880bf1c0402f521da9fe482a90dcded08bd2f3e6a88601179d44562fb861e9b37482c0d4912a872f3d5c09d8f2f223a0e5c8b683991b36018c88a4e318eb63cbc8b68399007238c47cd52178eb600e2254c4a9011d48568768ff906dd484651d8303148d482e37d870b09c1481e37d870b09d13906789836c98bb4f6c0bd8e408b830f2462e85c107953c4e7898368a4070b4480d51c38f2a1e4c8e151f7850e258a8f9cceb06d9) (ReplayFast.packedGroup 6 0x437c31085ff087233641239084a16347f43ff508587da2b148fe87ff12ce23ac5428a9b151a429c559506f99ba102a831cb5b1001413e5ab935a952f2abc54b501f94c229ec5208a71065a2e2280ec315050a0af4864966e9d6733747594fed9bb20a5c102836a9edb124424684389d67204c7598f6c9f1b0dac9c6879709621822040c715010237627b6d6691d613ace4098eb29ec7091c17b4f47826e2f92797cc3f0c2a31b278fc40b08513a6674c909b1c86404a773c5350a723204772c15122320e6c08d4eb382de3ac659389569d57028c073426d84da49224abc95719893a9e5f99183187d3a8e1978ea299f712b4288846908de01c466c828d19f53a8e89896e107792c9e5938ac09ceb37bc8e945f18e6e5aac2f84e698d161fc4197955f216929fe53f8fe892a3254473a4a7f8ca23f5453f8e669aef074c2988d77088138c679d8fdb0b023f92657c7f11cd1252e39b894a98df146c30a9078947f38c47de45418a823ef251eca3f160a429c51e4ab594fa2ad453189b51485313e034806d023632022f1ccaf189e16dc2d98c6e8747178c79d43a187460e82750d5db06d539d67f28fe90caa3f82725cfa305363e0a4a8ce7512a115067258fbe8a7b150429e807096df099436f426184c22dba74ec287005125464a88fe69cff2a1430a8a8c9ceb19443298fde9cbb03846e84e59a3da241c3994c13973e304c6454e4b8ca23eea718cfbb0cae3ee2609c6231825389e0ad80b493ab27546034de38ebe378a70aca7900f629ba709cac314fa29cc09b8a8e949b1ca48b54a47949a291c09b8a4893533e4c75f8fdb1f460b344d44ce7950618545454b27964e29ea5facb65238230524eac9d519612ce659c82cb059e3a9a59cceab059a3db2567cb3915d22fd214ec34d053a2b3a261c3fb03b112f600184c3097a339a6f7c0030876029c9034deb8c4a183c2a490d29bc71d8c38a4db1a3363d3c07e91a49b57496459b4d9f892a1da26a3cd471879362e1a9931b0aa5351e3088c988aa71d1428b43b98aa6183c1dc8c049a7b184468acc9b235a32723a3c2f30e8e091c12192309a1f054cb1d4cfb84860bda679c49325092806241800293ab01ec5ed49cb93aa280421e89ca99d3000c018800b1a8e00fc6744cef844601c2674c13d01e2480266fc2f7081533562fb895299a30114025850e94a329e41f98a5097bf1d146d54b918fda1ee491f918c96db301c5aa94b517b52d9e393964687430e840384b63a30e244258fc65b104e1cca4b6c80b12d9286e198832f16cd25b61f383e907ba204c50d800112d9286e0008cc292db303c5d68b0b14ee4e3c8cc896d143529de60783f117d1286e8b292e31975269e607897187e62d7a408c60f1931163e79a8fc31f823f244b88eec89cf163c273476b88da00a22d7c4a31b0d163e25295a480031074000423f890611fc8424001847e000420f939082cf361c30f4001800206640b343cf90220fd4524416782ce08fc3868795081e0f3c3aa849500024d5c20f94ff0f260f440d583e9020e163c25a876b008a13ec2d7476ba90a213450d4167847e1c343ca840f079e1d5424a800126ae10643c3870307a2011c2ca814d0356201c1f383e902ce1dac1848b1e8ed71a5434c825082cf1a4c34c82310f0e1e3413a8e4702cd163e24a870b0e1a150c2c7808f294116be3c387930f2a1dfc927861f0f0e1c2c3c9878d0df616bc0d581ad1b0e13dc827458f81b64752271cc1d2b450e5e85d861e86bb1dac560423f86ba00040d2880b16c600040cc90bb0002103c0cc83e7134e06b40d587e50fd2187c6c584b507ba0fa47ab87c90b9608fc0ec96970b1e165c6bd879928ee39fc02f84e3067e080c17a839707323cbc7c681410eb63d8a1cbcfc514ee2b2211fc84d0f9207442c6823f072e38c480f8ea2872f44747259217072d08fe3e991b301d208fa4d3c001034a202c4d38b6387a20fa41ee8b1f94e22b1453d96c71481286e7588d810ea60be413b8ac50e6e29c49d28a7a934f202c00081990fca1d541e883e7081e0fa41ee884d01b613ec06192e3118e51b40ec89a7099e163c8658b2d163e2d0450d83311ffd2d0660a8b0f20de32fa50dc7c90fa643643fe8b091752303450d82db19652cb65f086c117c92c7e5ae8b3516ca2b2c39a96c0916732c46038b97116632a253bce61244e3e7a4fccf8f06fe3cda000c00106bb1d541ae40399aa2474a000d0bd000200e420f84cb1c79018604f8060938b464c7f649978c1e389a491c6131ce920461f790628f9b385485d475987d2265a396cde31afd0f961f291588b7f12942df43538e8a0d4a382c67f102116460228d9e898312ac4fc43e18e3e42c2129c7392b2d08f61f08d0e83ef0fac67941258e5a337a063c0d3024901f63fa8d1480c71c4c6774001800242f401c841f09963652009cf93047a07dc7c140018eaa000406d91d50b9a107c3f287e9217a00e4265801307ce0fa41ee912d19a206c44ad84d900fa4e1c6cb8062802700e485e85cd00021d5406d91d509ee13ec20f87e50fd21f242d7878f0ab236c41f383e907ba331c0d8895b09b201f49c380628003000420f840f0fd242f43e980390996031c00981a7032a3da47d78ef51e763f240768d3c818f17342cb87cd293a04ba009c41f007242f426587e50f92004c6cb8db08027)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c4562430b92ce23ac61e8c6b190a429c65a425f92a2188428882f708ae523c11a921b197618ec5624213885205bc8374131826207f628d875b1dd62dda098cf0102622ddc30a8b828263427c84c825f0ad23ca2092ceb3103102be7598213015e431c0d981b50aba0294092815102360e6c2968070824b42fc86340af84263acc05784fb01b61ad2057c0af0846084c75981fd026206e405780e502e6084c75984f90a5a0c2c2288381094e1fd439581250e2a046c1468b4488a30cdc08c836b04de01c21c0c415094e05bc296802709f218840dc810905fe05cc0ad851919ba114408d967709d22d1438082fd048e2ad413e8cbb231a25944558a7714910c2e0578eb319ba084c098817702de13cc2ff8cd90b7e26a42688819094e13e43fa871504ee14b431081b902120bfc0ad851920860e0414b8c9f02322ad413e8cbb14de1cec185438184ee0bfc95483808b1f163c2ceca5720ae29f22c7c3cf14a2230494543818c422b145ad8381251623044ae8ffe87032d6c537830b92ba29e2098c0af02de05cc1098cdd1d661fd44ad89a9026207f685f93be826313640c780a712b60bfc25a85190c4213e42799347051a07f41008b450d521aec09884150b1e2fd413e8a5085d717748318965056f22ac51e427da5124a2a057c2131d6614b42998671042614cc296860703720adc0b7817302b6129c28c8cdd1d66188427c84f305d613a44d487010e2e1cac1c095291b2204246ae842907da206466f81fb04062c6c821836b023604e42058ab5059242c44b288ab14924a2c1328a87130612244108831108a2254185859d04fa02ba543d0c1216129265378b0b13fe303a51ecbad1d46303a3a7ccb5216a2eb2175c4f309f217fc31082130a6614b430382b7094e146475987f509a21c540dc81731dca09dc0b781b902e6056c66e842905d62064205828d19b216fc3a792bb13072d2454b8dd50e6e260c4ae8bff0b662fe24c1c73714791d3e20595291aba1d3c1188c75130629245438a9725122b7c14f928b15892b7e7448e5106fe39da54bccbb19861cec4ae8c0e950f2c145858b0f160e28f64ae92c8930729ac537474f9d421f4ca948d910236260c09c9043202a1d3c52485dd147a2c1c582895d181a1b04572474f94de2a1c51e874f20b52a1e58286c115bd28f651e8e8105423fca524d05b204a0dfc7aa4a3d853e0a6c739460784263acc05286070d69219e7fd8fb11dee159c88746b58a5a19c69df881911a24e02303c2131d66256c3fa84f90a5a26a49a3828d02de029466e8f1f0703234440c42b782e645dcb3b80a711fa0a1c24881b9057a14ccace811919dd084eb438eb3095a39b428c8213036606d430386091626256c07084f909f613cc3c486b7056e108c85f42b78c12181c31081b50366337475987f5056e37442ae8781217e219c1cf84130d564fcc47b8e1316b647f43fd896712d623ac4138a970cb228f45248ce7208e291c1818e14856f06d466e87f5055e3e341cf8eb08427084c7598173095a337415b84fb09fa036c27b8d050c062bb491c87810702108c9c086b511ee3f9a1c0c28d0a8239b4098842905ea07ec355838121922cf41cf86b50ce22bcc74c43818a8229fc0c78d4107022a1c3288ef51c6247e47c1834f17152a1e7f2887f0c4e3f44779856b150d0e061c08fe6949715a42e143819f0a3bdc56e8fd4856f084c7598e6d02e60e049ad88d5084601bc4d482b72192413c19b8753051a0dac0fd82fc856f12b43fa8315050e292c0fd8e49023606e415b87150e96093a525c287095a1fd4a8a811b03720acc15b82070e2a1e5c27c86028703084c759817308520e046a090c894930ecc7098b2f14960f3c3678615178d26a62568d0519b217fc6ac4381842610a47598e6d02e604c42568cdd053229fc4ad885514921234682860321be145c0fa87810df21d2ca6793ed24e60dcc1c08bcd0ca238c44d44bcd96562f343b78edd2062414412d80b0979b127443f83cf14d52cae7e386511f910e067e58fe70f5a21fc5e68f61070240d2524ceb302e6084c2148a7f09f213cc96c8a491032410c8c94a7f8372219c15e4a4984263acc27c92d909e617fc14c84291cda05cc09884ad19ba1fd44ad8855031e0abc21c806f08ee3364143820726821f4c53f87ad10fe1dbc5958a4894ff29fc792900f20e63d6c81588571e4d3c962c78f351f863bb430a85c294ff3d6481490711e4a215c80642139d6612b466e9085167a084c27d80db0c062bb4209938114fe1ad67098627150e1ad454c4a7f94fe3f9a109ccdd08161d4c25682132a3e341428b8415051a12347b18474842710542098eb309e617fc310908519ba102c3a9817321920fb42568819223a434c17582130e6249c48768ea0a1a7146417b828d19b23db421c845524e2434a88ec87f1baa3f925e6cbcd0b662f5a6eacc710b66322a50bc02b1baa285a43fc87f18e1434e8fe90d2a2231acc72f50d38ffe25ac4138e7f0cb921b60a2886c96932f542d98bca967b038490f4b3b967616f42d98b4896772cf42db8b3aa19339b4627811b10aa06e2842ceb3095a421427d8603082642fe9c08818a10b3acc256906f062a1d4c14282f7210a42fc2ff84f3139f104c40c89cf208643b285fc41303ed42163a98315050a0bdc25687f5219240744ad8855091a) (ReplayFast.packedGroup 6 0x108c159836912623bd479d885f25f1081e09282ef04ca117c75f40b1815e02c405381b9040e0ad42a0845102da4f8420a830f08464aa40ee84a30a5a13dc27e83210232304c6ce8fb11fce3cf47ee965f0b020f547c244519522132c7f442b5815e11440588207014e4aa425a84fb09e613e415a881887ab0d1c1ea42ed9cc61dd475e42b5a08643ac61888a5056a1dd475c86b31d5d0ad68888e54855748ac7ec4207814e06e407b872f22f245dc7a4860705160a1c2748429005207348ae842f29a902c628c8451015e474c73680b105fe0c5446a82071032108c20a82e32bb6127418792dd05da06e407b811b27c20c5c1b587eb05560ad43e3934303ba2a442c742ed85c60acc176420788a202c49ad848d11aa02bc32684ef09f205ac0b48423062a2064aed9381087200a4143849d2cbe410c8758206893b1df43c287ea8163114405791d3088e39b48e982990c9a13ec27981cd09de13e4a3590fb0852181c40c87e3031e256c42a87d30d6e11dc8c9876f093a02c41578e171a9238846948a4b1c6d02c6058901b1e1a41047a588571fe902c613280b0893b3b5c76e8ea51d3e292c76c4451864611443a294d888a314c405791d3093a13842284607837203dc53f44e186461ca4057864d09f6073427784f902d2204c87d8a7f09c20afc13686018ede2cec7f244e1a6720abc3b78b3b1c6d127605793cf039a11468e9844798263fa21ccca911fd10d0e1f99130863714cc29688d0861f2cac7e5430b8cae398217bc49109d10bbe7d182ef1f3d0bc617b8abe85df195c7d042e1a7c20752079d1fd0ff502be7598819015e06cca2c84ad270205446a08b12815f02bc0798413024a05bc4a885ff02ee05cc7598413084633743fa88191a821f8c3f38799067e08141018213252e34c2079c0af12a218040bb816f02e628fc66e80f326a60bbc20a812505c21cac691960509c2009c0c7844b140647cc0ac85dd193e1eb2170c2ef1d66337405780f305c20c640b78753082a04949a987f510322b1451f82f705e239040c7936109be52c48218fff07e229c2178d13b05e10bde53783f114f10bc63f68a4105e22dcc6018c0b17f61eec58c85470b66083c4b3867306864002178c3d314c10bbe07980af12a205bc2ff817702e6337421482ef0e56348c205828d1a610bbe21483ed015e03cc9a9895102de188466e8eb310320bbc56290c512ca22ac0ad901f062e290417887c70fd50bc68628965115629ec4ff8b2c85df05bc55e42b784be0f4c7ff425f97421b045d441fd856e25943ff88010f761cfc5a340f3815e25440b78621147e337475980f303fa206417083150636097c2ee839305de2af212fd6d104bd0bbe18a86ad05fe4a2c28d8a8485c31054092816f042507f605780f3082a0bfc4a8816f0bfe18040bb8621147e337475987f505de0c543988d3105c20a34a6d81fd19b2119464f96d10bba2af413e851b16463c6477c42ef815e03cc20a812502de3374109c7ad17e907f63a994db08de3364146824705f904967e38fc90cae3f12079c0af19ba3acc21480f31032084c0fe812505de06e46fa811904bf3a84110822719b201c42238465092d04963fa89510c021d4c86788510f5205bc0b98a3f0bba04940dc8393189e046c035813904be39fc098425f92a218841f690c512d22474164825f0a0e0bc480a8f431eae1cdc2288aeb0912146c1aa922f0056398212fc75329b643dcaa6845d05ed07f63fa89510c02084c3a990cf103228fc12f849d03fa0bbe0c795db06d9097e10987f512a218043a990cf103228fc092849d03fb2c2c098cfa3053e3992092c7530f524c6c90f94db072643bc87c82f70e02432a079c429015e25440b785ff02ee056c51f8cdd1d6604c40c79529024a084c3a98df501e604640fe825f0e6234c413b82ef19f63be44c1838084bf3acc057895102de04c4a948125042603cc0fe8119062e10a40c78df50ea60b242ff87f505320af4111821d06c201c466c879908ee11943e389cf04be19c443f425f9e8640547ab83a30c0e3e8a0fec1190852063c6fa87531eae25442ff817702de056c66e849d07463e8c0fe87311a6209dc1778cfb04bd07f608c831708521d4c164818f0fea0a6415e8223061e08741b08071112a33643cc847708ca1f1c4e78a1720a903ce2148213024a05bc0989529031e02bc4a885ff0c0205dc51f8eb30fea0c2c1cc87311a620bbc14694db19b208c4079846f03fa3be21ccc75312a20af480e83730a0e410c3388bf10d6a0e6471e865713f11ad67c88fad06fe3ce2338c451073238f432b89f914d5181e50b922e88a325443108f9d0eb63e82185c429042604940b78131031e0fb405789510bfe18040bb815b19ba3acc3fa830b0e6234c413b82ef051a097ca6d846f19b10c2e3a98621203a141c821830a8703398c14f8fa083fb3fac72b4131815e25440b785ff0c0205dc0ad8cdd1d6606e409287d303fa4c6c640873100d2019c22a8f771c823c7c69894db04ee0a3466c846f0262097e54b8a6e83fb06e421480af12a205bc3008cdd0fea07f48818fce83fb02bc4a881b9085205bc3008cdd0fea07f488182ae83fb06e405180af12a20494214816f0c023acca678213050a21440ac81fd19f61f1c283926283fb10a442883ed12a2188412f82f1061607f48d8430b8616)) (q (ReplayFast.packedGroup 6 0x1f8c46892410d6e0d948c9811b26f6053c07c829b05963682006c0af0c9a01cc0da81d307fe003451f8413082a0bbc6f680eb018e029c090915f0272206400993391d42044c32b8fab1efe00bc1a3886c82731414251864d088243bc37b8d768243128c1778a3f20ca14443a280132672271408986571fae3cdc7d58f7f0b020a6c1a38ad282273f7c7d68f810eb60d1c5d640138026053a075c3a31ed23f847f28f3b1f5e3afc242826302424c347c988492672538c0178f8280270bbc58086571d7a0b347c8400d815e0034296853100e606d405384d90c9a5ae427c84ef07fe074c1fd83ed0366104c20a88190fa603ac09c811300d6365c9a380812492004a075c0a701c2046407541398a62206429680a709b2134c25a84f909de13cc28c8621022604e49bd814f04023e9c7cc8fbb1f6e3ed41318301039108062ee873f100225ac413865f12d2477c3529043056e1d3c2b28c6a839315941b341c7805e0982089c0e101d701c426c849d268e020414b820104e9003603981b5015e13e4279864d07fe074c1f686210826474c0758855103201bc3e990431e763ebc718824f001a3e4a075c3a30a32204c7b48fe50cba3cec7d78ebf1c62209c36687dd0e663222058c1c70c9901ce05780eb088e044c0dc93e1022603ac0588073015e07240dc89510a6614b407384230a6220641cc80f7099659045a2811a8393044c0dc80eb016202bc25a8207152219440e482ec840f081c73380f7096a45743ba8ec08263052c590411381d604c41878073015e063c4a880b1014a1504298852d01ce206446887d304960a843a98c1309a636749a382df10ce41ac7959033213615ac1a4825902250a865a28b2084970c3c2a08159040e0e02098c85101d602c44a88531103214b42098073015e063c052815900e207f4098820782da110a098c41507da4dec2a0815b08860ffc098814e83fb430c3c591068263304c2ee81fd06063e92075c0b1096a01cc057864d0396092c618864d0396071c0b4816b039a45a4310818f014a04c451f8207054220643e982b508460c2c22b850501d62d5c232848b08d247cc5fb95032276177417e82350c7624c48fc8b9a81d705640758124861705640928f0716ae03ae7bd80ea856b206451f84291a8223443f39241277a392a150c2a116cd081e09282b51032081c211815915923c1c3a98c9f08ca122c8f98bf72a0641348fc8b04856b1d1422090a500520ad4150c42302b20c2a098c0a5031e19340e381cd22d218840ad84f309f214c4296895b01ce04c47de424b815e19340e581c702d20734058807304960a8457c936109be37f4a5889bc854358b40dc864d09e64dec073852d0a6612d41dc881908460e6415043b99cb61dd475a42a1896a0a821ccc11900e209bc75042a1823601ac5a282eb1a260bb41cc877505423ab21ccce4d1cbe394c2c0834717190bae9ef845d29f9092e251864d0396071c0b581cd22d218840c780a5049628fc092937b05d6108c0ac830b07022d5c783875308ae443423484650e0222948f982fd0bba08d431d438180e2327c8aa814f0bba0fd41f98bbc8617128c3a28441064a379428842eb947e0bbc214829b16ce20646a083a50fce234492082331f02195c7bf42b588520ad456487471031092e052818f0c9a071c0e691690c42056c28c84f309f214c4296895b01ce0bfc40c842302621f4c0ac8fb300e2327c7bd950304de053c35d83b918e22aa4764827d177104c617f85191032108c0ac8071193e3deca8191550d76177413e89a705d5039e298842906362062058c0af0162031c073816d0731039e058807312a22cf40638e65037203dc2a080af0262331c8ae84f701ce0a7c7d18767042a15fc8274131816201cc4a88b3d018e06e42a080af07324f8473281dd082a039c14f8fa281cf2bdc7f440c7815e474a058c073015e19348b481cd038e072c05880c71c7e039c21191d307463ebc7f08e651d7e457c015947f11762122073c125147e10a4073824b02620ad45798ac91cc63b741648420856b0e944688ac917de1d4c234923084970bbc15a8381053e0c2a063c0af039a01cc0588125147e19340e581c702d205ac8b4818f2afe487c177842900d2019c8e98fe51b46092c6a088190fc61f9c10380c7291e46a472540c7853617746c88bef018e1d2c127876f158e0fc459a40c797de10ac28886b7086e10c41278ee90ede3bfc063901084970bbc092874510262bcc14d845104962a743b4424b8c022cec12582cf005207ec762445185de04945f785110c022cec60e81fb059e3b12146c28d0ea60be2058c64d039605a40e691690c422cf427984f90162108c27c84f30c9a05a40e693cf2192206446a935b209e01bc750904321da459ca7e40b1837210a40588ee71a8102c621481510162114440c87e3074a1adc918824f0ede2b2c7328fa3053e3ef2228c42902a214d429c8bab22320bcc3b7827125ee2b2a058c4290a3202c440c8d470fc60e9435686b7246236ac15a8303251617745a08bf0856b490c57740b1885214d429c8813175634f41798aef16f636ac78c8fb3159e2ba45d94073815e02c44a8864d22d207340e381cb21f601ccb1191d280e7049414c82b51c7e0f5421183a31f5e399475f8f3b00e60dec9ac883901290f563038428856b049414c818f040e) (q (ReplayFast.packedGroup 6 0x1416022804b0aa505fe320817e89c315342f844dd8d1a1cf43b644d98f7e1f0c5f344438f76110a202c3fb2286101420e8319215648b2269c7c30c5905fe0bf8ccd19e913463a6904288871ef422144ab871a0cb4ab444a98e6e122a24ec68d1721122e3dd8629244911f66438e05189911a66af957288bf46f45fa4453a39647f465f44518e9611a4821444783ba2c840ed414b82960402221c7b117a510fe5b4807b175d10de7198c6c88631fc419787a721cd1086594807b16c10f5603d8ae08773259c4b292bf15750e8e0bf93cb1a3107e619881f91ff90e663e387a90fd50e4e0ea84fb03b10e061ff964086ef0334472436787f64b421b2c7c3066225121a1ce1121720d0a185cb6d196104c60ed813103b90c0606592228487090c179427584ea40fa17eccf11de500b6016928d14110bbe001843b22550bb64088c6a816702cc2de8dbe85cb3d3488282bc816702cc636422b84e208aa0e4c1c90c2a31342db8f2e8393072460b85bd18490b7e7949067069241f215ac9f71e9e47ca156ca4714a50aae867828527f50a863bf87870fd509d641790051bae3a32130c0cf04c6093212cc07915ad093614f883b11a503c60788a6084970a44254420193ce18544e841fd8a1a539428741e3863a535a0e6c7010e121da20e4c5b70b66307a0decb830b662e3209cc16310964c32090c7f5095a47dc52640df81be0ab46e841139eda4d5a078ca4107a629ea007c24d18890036006800f015e000c21d920b0efe1e1c220881906361faa057d1d31b29003e6a8800d815e003c00680f103664f842618aaa81e302bc006953a81631fdc1fc831524d210a415e8f491e7e433c1ac40af815e003400780b12bd6473a063cd0306d902c60078fbf001e3fa400780af036a02c400680eb173a204caf592050366045c8e9937b180e027c13d8c7b1962323c65587bb0e6e04e41d685e1100625a49078d0b194502c600780af2bd606d405391d31fd102be006815b039202bc05880a70372046439780a7268a14b4299832100e2088c3ed40b1818e003c00691d3239e3fa2057c0af018e056c00680b121f62d5206ac0d50dd9039e50d8ae280ff1534787400f80fe0034100864d039a07f40d993e10af2003c05c81d304b22c443fb85e725a205ec3c5879702360d6c035842902420ca2007c1fd03664f840e682010c9a01fc00681d507f6003c7de80e701d5003e100864d03fa06cc9f081d5082a01fc0fe81b327c2080432681d507f615e40da81cd001a03c440c800f049614140de81e3022609820dec579037909866f683a31fc23f947b48fd31f5e3afc7d1915f090a00c413192a481e30fec07841fd839a07f212cc4fb03a6141c8468f7121223d6c845858108a50736100864d001a01fc87d81cd036a029c00681bc84973da47f08fe51e7638c4229400f92b613cc00741bd99622d5439f81bc839b45a40e68b111f9106f66478c7b1962374c615407f80fe00340d981b5037a1fdc66e918f26ee19349f083fb0bce439462e92d1079605ec0ea87830f161e5c255870901724c6c28387490d6e046c1ad88a500d610a41948813195a4bc44bf41bd80fe06d40d98621001a02bc9f082010af2474c0de80a7102632c40de8c071622053c13f8c7b19562f6c3dd8649214608d411d82159952081e3a595528403190405740b58eca10a203fc0b500fe056c0069169018e474cb16813883fb00348b4815b039303c409ccb03180e09ec6038cb119562f6c39b895c824713441bb40b580fe06e405a8119018e07348e983d514da128c9338491064102d68b4815b001a031c32690fb029e02c66038b9719620cbc1f980b480ff01fc0069169031e02c4063864d039605a4652812323a606f41cf8e6b03fa495a091c00d194a03ac8e98b9d02463c1c09c80d518b104e69f3839321dd048e5ce91d3014a03ac0a78c5901aa22cc3a5811389461444245811311a21272090c813173902d664780b518f503ae0758b96822713749f3808129bd03ae58183d3180d039e1cf81bc81ab3c842b285671e3902c60c79169001a031c0e680b101e2256c8e98c5901d6039c29692f101aa0c6c0ac8c9f162103c640981bc81d715942b38eee81ab55b484340c782de02be0068aaa80e7426c35090128027099c9a7400d801a01cc9f081b2801f3da47f28f3b1c623f6c7e980f1140e1454091400d801e00340578446801f003c006895109ee01cc0da80af018e12d42698c131fce3cf47ee8fd50b02159421f400f80e6003405781d71522075c2218fe8801b01cc0da80af0c9a00340ea857509f602fc283850b0a060494009842301aa003c07588190fa63da479d898b1f5d03ae4098fe50bc62cec1fa8b48801f06d4abf8423001e206410a87d32bb61aec1e480eb0cae3d9479b8afd1f5503ae0928a3f055630341d68f66801f108c0d9875508821c9c192800f05ca4ce48758e49004e5174484924129d1003e35d88a50556195c23e8fab1e8a3e3c7eb90f10fba003a06ac0a7055a474c6cb4013801a02bc039864d03aa13ec2858507017e06d406a8575036610a40a8801301d602a45b388191a821f9c3f1811b1b2e03e2075c0af00e6003432681d50aea13ec283850b0026049451f90e529b23da47188e3d075a3002009c1b3085205441778125147e06d406a91d3014e2d9c40c8d410fce) (ReplayFast.packedGroup 6 0x29c50148c7907e000c21d87951b360dc23e6c0e105de1a4c34c87cd014e08c23e6c2c5107e03844638d1b0f99231e001843b1b351f3637d87030ed24e445d645958e1a1bec15f800308761a4c6fd8ddd1b664d548b940e1907e165400287e9102a1e5407087cd13160dac40984950e1a1a4c37d8699118e2154033938a8f9b20fc00287e90f2a0db440984950d26231c42a80671216438c85e823323a6286c6fd40e1907e1bec2ca80050fd22054001843b0f2a1a643e68a3d06d60384a708059130503867a6818f01c128f63e68595102a262e44f89839aa202ba3e6c005107e16543f488150f2a1a4c34c836d0f9a08c4117801b04d20a647a6800308761dfc3ca836d1ae250ac4fc8031036635446dd91d3121201046ee8c6906251f3641f80050df6262c2cac8150b2a0014409861f118e260c85d90e28b2b0014001843b107e205438686fb0d3216540c981a90c3e0b0c00494e121763fda2cac83f0f2a00143f4836d102a1e1c3c986930d321a5c3bf861f0f9a08c4117801b1e9a02747fb8cd92386165492747cd800a20fc40a861f0df61c3415f8a3d0f9a187c41f89bd19aa06ba51ed2cf12da26f250dc0030d2636cc7218cec941353d46b049db85360a7c66b49bd8d321a5c30f8cd9035d262e0dc870d057e25b698d872c907f00142e48815131612544ed896d000a262c24a8815107e172496785d1029a26f401c49db82a617424dec0030876481c0ca91e72385262e4b6883f102a0014001843b24161724967803892db20fc6ca437986f2381a41fc1ab107d17262e4896c9303000c21d87870f261e3434986990efe4e9c822483f883a000c21d81ad058a1a4c34c93ad0b230fa41188cda858b1fa4002c0050541069e4de8981174d0016002815113b60b1462a8005284e000c21d8693034e164421185c39ac25064a7a8b048b231c340d394270df65b3a162c0050352509c06440e1a31602ba064c1ab00130b14001869313150016001944f000a03845048d8f1a22269c6ca84810b8636eca8e859119a6358c67c8cff04b6032400445c38006363c24087d3282634b441f85c31b05282621180e1032e000c21d870d0d261bec0cc82c31406336a4d4c0030d2633846ba8da88a0b1c2c34c86970c3e44542828cd893071a6434b861f055e3362070c0e1083206ca070c005102a10640d7842309ae187c070870d0f2a0f341cf8ca70f261bec15f931b015200742099627246e27646b947478f0e1e4c3ca877f0c3e18fc92744bd9ad2033c6694005902a000c21d9555000a482ca018747130626a425e8c190acb15942b58d249307000c34989cb1aa21f4c56c80e923a6260c71a4747800a462c001843b241620543e991d30e8d001640a8a09000a509450bd115032e0bba002c39f000610ec38586930df606640cb84e5000a50c44e58d6d01d5059e001843b0e161bec0b34a0988461c0c386879529e6547420c841310160f3417a8d7927220de2501c00308761bec34c827129c1190e32193ae93f336240698d6893b70e7cabc49c980061a4c4e489d3087a27aa23cc479000527660ea80f0939f000c018882d237e36246a6949b19a50016aaa87d3000637e46f98ce1000a34724c1d1d91a4d09764c1945104ba369a0a2c1451b1d26f6021803d1a0d26a63e980031c6a38ac693800519d9269e001843b2815262e6b08d731c86334a4c3d1bb08be47320a2c1451add260ea288dc6827f363c09f8d2c8083010401f8d32855f016c02a854281030abc040497f963a2c9223dc0cd08f525c6656960f130d256e2e7800c9263075447b46b38d6627ba0f1c1cb03c522ce38186fb116524266b7813d1a591c1e53786950d3209443838d3891ab0c5c3c5810091a710dc5fd470794de1c1c53c48c19bb2476c14b48b38b2a22ca45dc7f521fd16ae28385aa911f3cfc15e8f49111e08ba459cd9f1a5522567d4837f1f15219e00f8017003a0a2c14043a980da01bc1d4485fa0fe297a42bc805085111e623c84811c3921467538c408d6b555c35a484b89e619ba424cfef200d20ee22e914704651f7e18a94408c0f0aac9ef42ad855a384c1fa83f314c905f662e817d00510b2e16586068ddb1ec49cc87de86f3330c37683f5198625c459842cf8f6e0b3a15dc37905763d4c1bf902290733c4c6b4482f8e7e0b621a6cf0b20720d347f8437985760dec1bc8f4086033d841809034902347a45ee8f5090033ebc0a08ef488432d942108b348e9b1ec43de874c8f67402c83d8e6f18110b3e3d98be685970b2c16742cda04640fc1668ed28c773eec31d8fbe8fbb13dc0ee47db8eaa3f341898d6b1ad2378a083c33d020d1eb69e58c5d079611b4a6a477d805232dc6f3476d8ef61e042d4474f96b645943dc963e8e9b1ee45f147478006349c6ad94211c691cf679e8fa51f623e541808ec08e6319547d042fd99e20bf409f8ee08e2f121c2448483212d1bb65dc897117d51b362e685cb00e11aee71d8f32868f2e3c77e83471e210b3e1678ec68d6b4f9c2d546718d8a3032328cb3f165204dc59a45c5a29a31aa242c4850b8918ee32a8fb88c0f405c765445b8e5e116a300c48d299117c6107872105510c364ed89d90619163e3138f79163115fe2db8e968af3436c8c645678f423a5a293c7ed0e7e09e4495447b88f6149a2a0c7a9248114566e6875b1c01)))) (q (q (ReplayFast.packedGroup 6 0x3a61bc8015000a000c21d80e904b20dbc0cb85610a090dbe1bc80e900061e541b686930d320dbc1188d1b1b1e34444648d6086df0054002837901d209640d786fb0e061da426b861f173a1e541b68693227a0dcc27d96cd0c720e5212cc857103103a600a8005000610ec349869501d2065c88a856108d103a6a278379002a06bc20980e909ae059c12c8a03194e0a641a08d731a220dbc6a642598eaa1c3437d82bf263646ac5be8d691a9a35e412c8cf881d300541bc81af08260014381870d0f2a1bec3b4881901d20dc45019177013a187c8e193b10c8503a600a80050df61c0c3b4881913f255541bc81af0826513c38684cb0816027c9b48bbb1b6a0bd407491e319fe34444d3883289971e1cb2c861e872b363c41c8b3a86f3000c21d86930d3206b40d2837882cf00143a3881880a700143c387030df61da40b38819100a596200ac6790cea07cc30e95550c9e001400186930d2a014c00a81ab03260e546c48cd30012353425f939500ea30b414c88e0872b1bec3818769053b0014349869508d100560298795072a35540d78015053a108c1b695ab2862205c07882b8853b1c343ca86930df61a6416184cb06da08c4078829c89971bec38187690e1a0b0c3ca8a0305720dc40784395883a014c001843b0d261a641bcc3e70b210a8600288f080a700143ca86930d3206b40d4805318f20dc440b81cf8846171a029c61d0cca205c029931b1afd014e4fc81a9289e065c0d6870d0df60a6404e82bf2386510c62282a106f210a40e794410592014a1bcc1a9035a104c65383411ae65134688836f872a35e2150c9f905410c36501836c85730bbc002800308761a4c34a94f1057230b461742a19072014ea2795552722269c1868d6880370014001869315062a2c21e8ab0800b000c21d86fb000a014c02d80550542006c341837906de006c029804905421fa412d8a01000a1a0c023805b0312462c85689550aee356c6748de886f30a843e6805280370a84029804b009200143ca86930d2a067c3f481a506da006c68d89a318ae2692071cd1f0096011c00186931392272c1008ba4818315ec4e44053800a109c1508379000a030407184950d021bec001843b00a6066c1b7c8131045014e15083791aa2014c1b780c1000a1a0438687950d261a641b681e510264a548bb8231099616521bcc005084e0dbc002819f00a61a643ca836d0d26068ca1882311aaa2adc33489a88183001421380c10e5a3544001843b2416014c37d8d55000a1c0c386869306de1da40f2841710161f7c1bc819b0586445c17a91d324ca31a438343798df61c0c3b480030876482c38587950f1a1a4c34c836d23a608c41558c6906f11f7e8e985948e5b014c6aa80050542109c00281a3033e1c343ca86930df61a6416187e906da08c414e8669800a15960f280f085430dbc150429d8f2a0db4a1882ef000610ec6e48d1d1b523384a78829d1bbd0dbe2128004858b000c3ca86930d3231e40cd89bb1b662b7469340c183e60012029c41f000901062b28002800b000c01887950d261a64002883f01820b14020805b008e00ec024804b00ae002c484825b14020dbc1b58c79272a0a6433487050cfe12d404d805319c919a606082c50f2a20fc1b7836b272a0a64349869918f20104024804b008a02621b7c83f01820b14020889f015d0ae600186a11b5102be02480470f2a1a4cad5836f1a36266c33489a280830b14060883f000610ec38587950d261bec34c8815057201041b58c7909d2260a020c83f0df60ae4002804102a62054060800308761c343ca94371aa202bc24a80e50e0a1d9c411818f079a479c49e887d082a327c1c980c513b2132c6fd40af8572354440a80030876482c05742b9800a01040a98815058a030441f85b10f0e1e4c38687950d2a1dfc3068193079a06a415c836b13da09bc9ca8c6315e2036417786cd0c3e493c31088131016105418a950f1af22d6c588927b01e5096e133825b1b6d0ae602080c1286e20fc12ac1a90011010616280c12b561e541b7883f04aa1cb40d9870d000a1c1449e8d55096a000c21d92071b76002c4849405285a010415c801501e10ae60018d1d1b520ae46fd472d907e0304162800504aa1c1426b8697ab56002212ac2c5018256ac41f8d1b102a000c21d870d0df61a5434c942b0d2e482c6a881b31a1206e473a8dbb0532444c6d988011b8a002c12a4697800610ec38586fb0d2e139416280c12b5620fc40a80050e061c34409880b0c3624f42058d531c321c2c7fb89591b9d1a5e00280c1107e20543c387930f2a1a6434b877f0c3e26f466c924f0e5a19043ef931a8f9b0114396440b813e03860cb91c2818320fc3ca80e101820b14205836d06d6000c21d86930d3237bc8f38117045a01645dd440b81c2030434986990f9a0304001843b01c2481c205818f23160014905867f107e1bec38682bf0b2a28249bd440b81820384349869908161f366f782308817000c21d82c50efe35c441f80c10fa616546888d6f1ae615ac88740c181c220fc001843b0e061c343ca86fb0d321f3426b82c3058a231c1b6836b032653841e68059022e318c5dd84f70852202c27d92210182102a463c83f0e1a1bec07087cd09ae0b0c3498699046200223e6c0e1107e000c21d87950f9a231c6cd836c918f1f3407082ef118e) (ReplayFast.packedGroup 6 0x10ec220800a808300e400481a1058a37ea01cc695007201240259561143900e600c8009000a000c21d80410072482c24a9435001200e4001843b23ce37bc020920b092a481c00c80050df61a6495185d929c2055c0a68b952386065468d84410a55003e02180030012120c01886950d3212fc5038ced1196003c410404180320024002800308761a4c34a89710072481c02980550c1e01049fc918b000a1a4c34a8c9b114a1b0c6494055800610ec004803908820a8201cc01900a6002401c40538012365201dcd1f0096012402380090d2a371470f8ba50d6500b600286950d2630b461795991869006640b829c802f001434986951835005602082a0801700240018e351a4e15a41504009800a005402d8009058e005468f8009000a012c02480590e1a1e5434986fb0d2a1a64060819f034606940c683cd084e0b0c1168371156e26a44ed80eb130a2bcc6e04009802a0304002805700b6176400a80c1019200140238019002e011468f802d00121d9c15788192b22105430d864b030a24c46c7400980a6005402c870d0d261bec34c800b03520b0c004400b802a030402980c9005a1c343ca800b100a20341e38019002e016c157942f0c36192cb39400b8182014c00a80c9005a011c09f80051032002c8c29114801700540248db50096011c005805700aa00ec02c805b000600c421d870b0e1a06bc26b915b05321f6a029c01500b206b44c0841d000610ec38686930df60b0466d402d802a016438186930df61a64029802d0ed202640d48323001308b400440998df61c0c00a802d0ed2014c21180ae805b014c00a80c10192001402580550092011402c870d0f2a206401688052b260f1c9c8842306520c4c14c81a90131014e00a80c10192107402940c9800a012c02387870f261a4c34a928f240615ec4f889eb0d8627ba060c0150096011c00287870f261874332928f25820302016c0050d261a54506959914290056016878701d200540028703028a03240d481a6828b1d9c0a240e98192067c0b380c9005a005400287870f261c3434986fb0d3206ac0c982c3034e2b5407494270462445c214811718c613dc2d2947b0b09069e3ca877f0f2600b43c380c90326493c00a82ef0c3d059e0d480c982ce109c064416782ce032438687950d261bec0d382c3061a2adc1b889a91aaa15920d3c1a30191059e0d280c982ce069c06481cf0d2d069e20e80c882cf03240d681a70ece005401680c90d261a6463c81ad032e059c0d381cf1a361e543bf87930f0e493c1b880050e16187c47d840b284a354c6c541cf884603220d3c6930d3231e43ca8371000a073a0b3c0150f2a1dfc3c9802d0f0e065c92781ad0e1a0324349869918f224f430f4145a5222062064c70d0df603240a282c3061a03a20a2c0c9005a00543c387930e1a1e543bf8145061a065c8bb924f0c3d05163bf81450f2a032401680150f0e1c0c3c986fb032e493c0b38d1b0f2a0db41ca41458f2a1dfc3c9802d0f0e065c92780150e061bec0a28167988e1da20a2c02d0f0e005400287030826201c40c40c98e1600b43c99663002a03245b3861e819300143c3870313ae2062016c02d084e00b412a84f31402069c00a800505720afc56a81a9032605143b380c9272a0a6418a816728a6097425a825b0016026c66940c9857e06a406442bf857200b412a8005275a56ac20e87670b8d0976385870d057d0956016842704ba35540168015000610ec15c83130352064c6cd8255286e4e5408c89ed0642187c6318005000610ec31c85070b9e125a12ac015005a09746aa82b904aa0c4e28293ad082a065cad58d1b000610ec3498d4d1ae635e41d6941916e10ae6211802c84bb1074016425981ca125467140e182ae391a016c02d033e00b400a8005000610ec381870b0df6064c0708ad50b9e50d46cd8d9f0c3e598440c40e1805a06a425e80e10e1a1bec1618193002a00143498699057213cc23c836f028a09643aa825d0462045c27d8c6284bb1c3437d82c3000600c421d8693156e09744d489db160a0c4c021931e86df00b4070942701d10ae600287030df61da412c86fb0e061da438682c3000a1e1c349942702a22adc15c826513b62064402898d06de04fc07a8e4486df555425e89ce857f21f427d808e81d31c3437d82bf000610ec34985c281c306ac016c0e9000a1c0c37d802d06de03846cf82c681c31c3437d81a3058600143ca830d06e210942e3402d81d20054002836f06f222cc016830d1e9a0274070430d8f2a1a4c34c830d046100b60748015000a0de445986fb0e06367c1b78d55000610ec0168561137900b6a049417001628040cb84cb121209746b98d111a9a00b46b744cb8e1a1bec15f879506e200140ab85d70c8e03c46b9437981d20dbc00a800504b2132c002801501d220641b7825902ae355c1bc8505942e06ba1bcc0e9002a0de438686fb06de0afc0748005002a364c205896c8997280c7a6809d032e364c8e14379892a4d5a1b7c01501d206b40cc80050f0e1c0c3c987950f1a1bec3bf836f0ed222cc27d8c7c86df103c002881906de5214930436f800a1c0c2e793b10c3d03a6310801506f203a40d1870d0df60b0c30680050f2a1a4c34a8699084a0db41188d1b11f60dbc28c865d122225841ca880d2a1e46345d44395800a14aa1b7c00510e5)) (q (ReplayFast.packedGroup 6 0x30c2e18599197a321c586873504f6111c06e925b2d3e326c61f82ff0c46006a223c64b101a1a44201880b2c22587c3bd80c3101e171c7368447084e53240378e828b8f4b4c877938708d11666362859917c9170e2019611101613c42e143ef8806584440584f107de170e60685958d8a30421f7c80b0d220fbc64385c717a90fbe325840310165844b0f869121d216542e183ef0f12382c2e3962717b1171e20196110d8a166609b8c6687df0c0c311859907de424c82585b7084e43ac65e823b1f1516662cc8be48b87202c27885bf8ca22d822cac4032c22202c2ca8b5d0d8a2d822cac4032c2216545f2880b0b331b145f645958806584427885950ce2165434890e90c96100cb0f87892c220fbc36296271906325c2db8623212516562019611101613c40f28c11161a32f41f7823b1f16464c875905e86271e9cacd41218e521fd418981208b23152424d924a86870cc43de83428b0b038c343451d8a3a166494e424b813e092a050c49b014115ee09f81872561043e0879329128d1596427930c86bf0d7c0d044f5a0d60d2479542c187c60b048bc841527b50b061f180a70e5e1594144931d00c60b042bd81750052112427285850f0213d22c2c4490e5e432a27ac4f50b7d15ee8bc841521ad159619e81712469120e33184828a5743b40fd912f208514a641487788a3b03fc8e8426b84d6132a282cc0515fe0f4c5c944fb892a4cd227bc4830d0d09563e4825489e301749db44b18aaa12c48a944e38b66138630792f285d70bac9ef826f2c9d13663129188899b1cfc3764253866e094a265d3391c9112fe3dd91eb0c521534880428b85163a72151c8870546553a25ed26b1c5d12a65ec8c9b026e301224bcc1d22c200a21b7c7bd0e7e0dba241c81701c511e6b3c81d881c7203c23c80e30c32205468a40e381c611e42e288151981094e10e836a832b1d2c12940e3890611e40ca80e3092e18d41ff80c32c8204ac33c969f0992119c64f44978e6e1874306881510a2374c23e40e388f2187424b84790c1a1874241898701c61c6c40a8421093612a45de827f2ca64b8c5f244a98c1a187423c848301c6261c254871b102a108424d84bd04fe04dcb2992e3197912f660886c525c603b2254c81511a5038e0718497902a2142071c497102a108423e80e30951125e6108bcb167e31345fd87bd0a9a18a48ca88251c21120e23c8481902a255a23cc1950c3a1994206445f83b2076c9f095fe881b05b426183dd07f643941b3960088174f841b64195901e06521fcc13714b10f861f48f3e832b18640ca8aa6876f0f741fc918f24d24f6c0b881750ed629d20cacac5151a199440a8ac1032a2a6c971835c872b24cc483896b21890de63e48cb704590dbe1fa922486b729ec5608a8d026e29c2001c00311750c4e0018866861b000c41d42ef800623520a5c0030295037e00180de8243000c09041238006048a174c0031cb90b3e0018de2858f000c9e9408180060202162c0031b610b0e00184f08203000c08042c18006434215fc00310b90ae60018dd08543000c6de429d80061d22140c0030fb10976001965e84b7000c95042558006389209ac003026909360018280847b000ca5e42318006530a116c00313e5040e0018102839f000c17441bf80064d0a0d5c00306b503fe00180fe834f000c26640898006022207cc00301f1069600187148343000c3cc41958c5216d47f34185847640a20bec7370e7632ea0b3c8c50a5105162e28cc0828312b4ad1413f87b227da093d3db02f9044654d8629154d03be7148dff0e7e293a076cbc5197d03a66a7951481c70fd48dd40dd895a5782064cd17081e34da060ca6315860e3453940b1998a55f463840afa3fa4522050c62909c102761d5845e81331e9473440878c9e178a02cccd109c5005e19680168017183c005405587b602c2029c7b1059d013e3dd84d8808302841b6403b8fea2f3a01cc7a307c100c618b823c805b1edc093401b8e360eda007c00f2c9100660439230802f0fd46a5401589b63782007c6e90dcd002e3d18e86801339fc55540058f4639ea001c0050016016c02b80190bb2002c01d8009003200e4001843b01c6255490381892315002e0058039001e055400c80051875002e0048d5100160064001843b2416474a007c00f001600246a88019000610ec22091d2801f002c00a80091aa2002c00c8039000610ec453400b8032002c0048d51001e00e40aa80050e061bec2ec84271b3d003e0048039000610ec38586fb001e066c2748ced252a00b425f8e2a801f0014004840d00720554001843b0e061c2c3498d27116e4a8c2ec85cf0542351424a85771c3e482c715802d135a146c28e800f192233040a08ad1256e1914a87400b80720024001843b0016481c0cd80528017002471a80190072002c0ce81870336356c00b8755084e00246768dfb1bba310c02a401780720a840f291810035002e00c80050d2a00243498d5112e2000c71a848100621a24693800b0ad2050c00b804119da12fc71587671bba310c067804f194227746328c5f18a24ba4419869f0f7e03bc40e404f884a00e2020c0091c6a349c0a180030ad2002c240803900621a4c0c481a101ba01046ad859501da0c34088809d10a6510c6e295b3009e06fc21280c51502105ca844055819e0932029c0090006) (q (ReplayFast.packedGroup 6 0x1e94418883d012600e415488851106226c65788a906a24e3c3eb837d23e100e601c8096812709ec1e9832f041e1c843d289b51b5a057c04b403987a601d4250856a805700e4638854917621e9421e86130efe193c587820f05ce28846a18005124200ac04988ef0bde177460a8a35065e026448f857d10851dfe3bf8b0e80732ec46208039161e31c43bfc20f0e3e002c6584039961e31040f983dd176231c4107861305ce2864490815b11ba23bc01c45ef8a92184c21e8a29028615b22b5c54904f60cbc4da83bb115e22c48ef8907216a15ac2f741e783ce3af22f0c5e1215d1df625182808ef71e7c3d0879d16fd1de614a81750795138627087328ccf1554b4283ee8907199c24143758f3e1ef43f68deb06ea2b423b6c54d0c5212723b5c2872af516263a585888e931e8c8d3856c81f303e408181ae8e8f43743994211842223e227ac4f521011d0e3b684f312dd1cee326859f0a951cc67d68fab0caa3ec2396c0f902350b0e06d82c28e2b05bc258470d91423ff2385d3df2b0119f611394de8cf3205c332457b884a105c2bd4675829a1aca15fc14d057d199633286790cfa19d42c2470786620ed2045c0f92c050116022808a87df01141f74121808a04822c2c0450b09120e022848289ef011427b42c1808a0b02258c04509610a2e022828a892f011424b4379808a0de2071c04501c50ede02283b6824f011409340c7808a031a064c0450191096602282588e07011478446fb808a256a366c0450d991bb6022877c82ff01140bf42b5808a0ad218dc04506350e8602283a0801b0114006453d808a14f2162c04505891ba6022953680830114020403b808a00ea373c04518b9170602285c08d97011482c46c7808a3c1235fc0452075005602280148d77011471c429d808a0a72359c04515e11a7e022899c8d33011435f4697808a2d4a0f0c04503c11a560228d3e8d27011469b4691808a34d2344c04513550936022824c8d0f011447e4683808a348a338c0451a2d16b602285ac80fb011403e4031808a00c2331c0451a1514ee022853a8caf01146824651808a3402325c04519f907de02281f680c701140314643808a3372317c04519b118660228cce8bc7011466545c7808a33222e1c045196d16660228c9e878701141e14321808a0c822bcc0451845154e0228c1c89d701145e44499808a258a157c045223100a6022802880e301140384201808a23420f3c6571d75016e0228a8880af015c7c4889480af1aec79a404ba3da146c47f40499f4a1cc47cf40478e860692022c0470c96015c3dd805b093214640248045009625f41ff82f305fe0c544c7807f8e6e4542025c047009607cc03f83ff0c6e54fa03fc04b093214dc4bb404780961264297864b00ae1eec02d81f3008a011c4cc89d10e7e190c4018965120225f431b81e703ae27ec0ad807e80b7012c0f9805b0c96188410086290aa625cc0ad816d2a7e26fc1ff89af296a2642100c621009607cc3258045008e08044ba862f03ae54fc0ad83ff0c310806310804b03ce25f2025c201009627ea100c0570b86282c02584990c9614644aa89e720f228948c289d113720fc4711405780b627d2025c04b1556011402381e502de19040eb404b8c96015c31387bb009612643318519143a1cec4f385b30cd20804866897c80af016c157805712e50abe02d864112e5060e3128b630cb1012e02d89f50c961eec025862100b62e740c184990a3213ac10082af0cb219a4488873f12c21ffc1f685c7133113ae32587f9093214c440c4057808a011c0f2844e8097016c5ce818300ae12644d0864b0ff2012c02489f50c4e40cc84e88190ca213aa02dc0570096011c02d85e30b4e19c42cc86711416012c02385e30b4e16c432584990a3227ec31286830cc628744aa85788d0719c402580470bc64b342d346718096011c2f185a70cfe12622a9c045008e154a337ce7127e919a686d87fa8cc71d2c02580492575194602580490cdd192e51b801b12f9164638f85908c870fcc2e1c5c3138d137613c84dc8c5f011402381e507f64b9a30cc9c1136252d44c945c780920114b4844998b8e126431786190b87170c1fd897c8b8725f40f285c28c5f1f4c51288192a2e1b1450e4619938e203451b807b137117664a683ca89331264516880b0b8e282c5128cd1146e279c2ec820113a2146c83c89f50c3218f44be46198b8e282c100861f12fa07947f045d98b8e3344025804520ca28742ec864112f917664f385d90bc7191c4be45d993f628dc310918d12d6282c27189f48933171c6688a2d1012279c51b804b10e22874505849913ea46140258871143a1cec3dc89d1142618e44fd44998e76012c02291850a96080424c84ad248e27ea2e3c5c7102e28922e3c815145a1b1440b8815143a545c51b8cd1145a2894025804520ca188431789d113f65ab44b289011266279a2e2c3e92b5d170e0b68c728b6f1b2c3638cc08b33254c2ec455383ae25ca0f3c045008e079c22741838306277c2db89d2830746042d989f083031f0476a408ba176060c0c084ad0c721fd43a28725034a0a04045829308da125c61b855289e306d4a9181b888e72a8c55286cf1541111e4fb88c087df0c5c67581a081bb11cc938401b901e202c5ce880b101a006c66084f10b89006e32586910806202cb0883ef21f6) (ReplayFast.packedGroup 6 0x188c5a643b981963ada0f3c1e71d7d0ede3e8822c874316cc3dd862521c212fc47986eb10ed0c161828307224d0dfe2f9849886fb14c4b1040898e8a02221b2c98717e90d5e1be804f23fa2f5a0b3c0a702cd0d463f88364868f1fd433343458fe23a3a177d25f076d0b9e0f2840c83f31ef40fc42d984d214aa16bc79105dd0b063bd8b8085570af43d94275857a09d201dc31700750aa632387ac85431abc3a7429d8a920ee20fcc3f103f1097612e82aa84831fbc6f5423189d60a72108c5530ac508363f282a0841705d401441d39972002c64e41c195c22ef41e98b6882cf1cbc27582f724cd03b60768cbc82bf0f3c2ce412794b60fc4531412383ca2aaa04cc811013104365228b6a82170d1c78b410787aa2b9a06ac4a918a5034639c873516b902b605382bd133e37dc2488320813340ac4088f5b06fe418204bc1570742175a04ac7551cd9024e24a86812159021ea2c8aac80ef15a47e34073894e1fd49a996770516048a003c8e311be21ec4228241000e02b201bc3f3060619ba015c17b024d002e015881700162b12019c7f704620a5414985c30a621c9c9f3846d0b3e42a42b080290352065c083400b801600ac29884a318e200cc39385490d362a7c34587ef006e05b401c80732c5210ec9f383530a9607040e983dd0bce1b9c0d7832b0f161624084857311ce114c41b40738d36002c01580370072128c298807309b64f9c1a9854b0382074c1ee816d036600340bd954880e7002c01580370e4e14c485481a3035201cc2f38037001600ac29884a30e4e361c34d80390fee08c40b687830f161e5c19e83c1024e376c28381d50296002c015853109461c9c6c3869b006e1fdc11882c11e2a19b45d84073806e002c015853109461c9c6c3869b00721fdc11882c11e2a05b41a980770f061e2c19e83c1024e076423783450296576c62d808700e6188c64540778bce00da01cc7f704620a4c14a816d0a621d1439386470b860d4c24b93e7067a04b48548c490ac100de015881312ad00ce3078cb0805700cc015800b05823052019cb0f007200cc9e08cc2806700cc5d88b0f00721a6c638800b096a330c5b2940f0e42330c39c8279041e00dc4428889054a081c11a82d6806f15243f7803717e100e65d88c710066330c5f895450ea6152434587ef25c6410c64584570f86250c47988151962188c870403789a64b8c645403399861b3c662402b9762330c01583ab18e21a6c54f800b096a1774587832f0a921a2c3f78077115220dc9c78037110a226c019837d17e100de03b88a9271e1524345832f0fde20dc13d820f0e3217c401b88650072210445e83f7276a1f043788c8a80ef09ec1078719065e246c44188990d4621941ab8a350da21b4c08680928057002c1d58c710a921a2c3f78ac517620cbc9548b6504fe00ac658860f00ee222c04a815b012e22b44588abb120e17ac64591cb0de1025e9548b6512762fc204accb1198607941f48bb1014e1a6c54f868b035e042404a864719161eac47393b517e1025605381e507d206bc89692a916ca1ce434d847903ae0fb4055895705b21b0417f8cbf057a0f843e393dc80ef31c4658860f03ca0fa400592a917620cbc053872f0a921a6c54f88af11da241403b81af021244b43d585730ade322c21d85b10c8e58a4a6894dc80ef056c04e920c80574c640054011a7ce410a005c0110056002c5fe90d5151d00465d887a51882184c2a4843d005601dc04a856d07c60a2424d87ef00221b3c3ea8096802302645d885491882184c3d2843d005601dc04a8573021636bc38f849b00161a2c3f78cbf146a2fc4662874b25c60cb43e386b71916115c9da84d30f86246c46b890310de1a3c9769541085a082c03a8010813315246208613176200ac03b83e30512126c3f786c12396025e04b95630e52330a04bc7a50d1621bc1968bf0812b0f8c1448613087a1c7c24d85490f4a1a2c3f788ed11ce477c46d956322ea1a3c97686f90e525504104809102b60af491a90d726ee0cac3c58837224a1ae465f86c10f822faa03bc00b182900be24f84a11035002e620809711ce235c00586a11762083434e802f065e00ac14c87a5093631c42a4861325da28a42f7856d098a03441a78489146a20b48df9439012a01dc8cf409798e22ec4015800b1882126c8ba86a104161a74017832f05321e9434587ef0a92184c4999541106e05740af80970b0615f441a85910ada23b446d92ed01a250e451a95e8812f2ec4015800b188245d4aa0815f02ba0cbc3d2868b0fde152441b861309361a84105869d005e0a6404b85910ada121c47688db25da0344a1c8a35107a233c40f88350d62118204bcbb1065e002c34e86a1005631048ba89330f4a1a2c3f78549106e1ebc310861309361a6c2ed85b10faa025c26288d911d628a4084834f1916331428088150c3e0fa406a40978caa32c440a8cc48017310404c80970dea1b945d8832f00560a643d28c710d161fbc2a4843d0c26002c50c868f1442350c41b8749124215f43ea88dd11de13142f780d10422121204bc0970a9231c204bcbb1065e1e9434587ef0132025c41b4099923631043478c70812f310434587ef09361c7c4158c71087a184c005868f1442350c0028921091215f446e84c501a21d5c0b3402b80563102049c27b07a60cbc10787210a92))))) (q (q (q (ReplayFast.packedGroup 6 0x36c79f8f490a19028e10087f5084a1fa440a880b0fc60e9c3f381350846104c4099317001a1aec30d84a129d21aac13a80a3057a03c2051c0a301e109d60af88550c762aaa0afc2bd04ea0bc40af92111f3112863fa855b2371127651f85f70c75050e0a18832887f1d5440c424b975e10fc24e84a10036092a250cbaf14b610fc00d849c887f2dcc3fc8baf087e12765ba8b6b026e2e12032c0651b0912263aa84858cca3b8c1fd81eb0c6e05b41ee84c3036605ec0a3811a88e732f47a38c0c8397072ca9c4469833e061c304446188de00a222ac7b103f5012e30785b30c46012a208c8f311ea24044b389490dd6218a205c74b20850fe639184dc878f191c24b414382863f1a1e1c6392bcd0d460a681008523151c3d1835080fb12b43a9807c825f0a4409743c18f8e16220e2c7f10d1a1ee44f1849d128a07121ddcb1912d61894271439b87e253ec85c891686fb1fb44b0929b106d0de68c0860f1199092e5d783f914b905aea95939f048e343205ec16b017a092a00ec023003a040c24c42ef8c420bba1bac2b31b9d0dce39780a707d206d40db81ed084e07c405685c51e9213a4248807104460894a2f4371941e330a1afc7c909610d6619787a112890cce39c851e859b07bc39780a70a761dac37442cb85960b32188c9ed0cc50c0618b835e8323091c01441118322044217cc6250f620dd4b2842f58c1e1e7c3d8862504821524568832b230e0e241b688e72b6d0b5e03d8be08587151c002429196723dac1688ea8825b04b43a986bf05f2165c2d182910b8d09c616b840a84cf2ed45db8625177d08b677b86551de503262bd88170ec61d9c3af92ab101a099c19a87f705ea27dc1b593cf07f60b0c9f09339019209c4549873c81930bd49e7880d045a205c133800d0ec61d7c18080c90bfa0f0a180d2ab066a0bd41b59339101a099c40985e310960eda17ac80d045a205c133800d073a104c1cd853d2c6a187a167ca4314760fd451c4293823201c2147c39d073601c2138c5370c99099e19a8267079a448c147822d0fee0fec89982cf09da13bc2d342678ece0cd4147870105120a4c138830104ce0cd414782710e020a241498301052a019c1cd836b13da0bd4014430180de1244a70862a84e30a3c9588293052a170c389827102e200a47b6826684e34ac419a9349030e2844138836c819f033c18842f580e2089c1be84c0851f0e74147424d8fee093414a8028851f04644fb42738782189c5a1422d892a0cd4116836d02ae0dc413882678a7201c2116c153102613ea10ec2731c1d07ee2a486250c1e461c473879f230204dc56882410ade099c197833326e9071645685e5077505d63ad8e9282c312f422a412f96723dba07ec2f30ea20bd2060c249225e0a3a032d00920060d3c82e405580ca03f402a82891eba205430f40558182015427882891eba0154b4192951e923cfc15e87f70182105c12e92fd13d2144a07ec1790ce1038e0b681b480ab0a249d482bd01fa0d64071828927520af407e8359079a0154b418f5d0b0a05e442d91c481fb015403282892d063d7407e812f082e161406083fb090904beaed927881fb0a24aed83cc80ab0194144805501fa576c20b83c681fb0af49d4828900aa0d64071c411078d015603282892d063d7425493812bb60f1c1e680550f9208b42d480fd038a44b409780e3037104be736812e80ab019479f82bd275212a49c081752aa60a24aed83cd2d063d747a4816d02c2030402a8c370a2e123423a84a10a8505d61b9822d0f8e43b20b0c81500c904460c9800c818301942308f491e7e0af493a853f043a52e495583fb01822054088819302ea0de4006411181ee1f84116817500520de421a90e31b49030603294b9030e14fa032c2bd0182131425489f708c20a240fd878b079a0194a888f3f1e92087407b92ab02c25a0c7ae93a9157a061c3c48f4902222064332860282c3021461b8469005205842864111903219940888d3b1f45044640c866524ca2abc0888d3b06023b7a088c7cf022111a60428c3722c200a2032c28903f61e2c1e383fb095203044fb82bd043a0a240fd878b079a1e2423096831eba3d2479f84c5030e4aac4fb80f7103219943018469010a48e461b802900ca143423693e909ed030614481fb0f160f340ad83c70f1212a423082bd2d063d747a493a906e649a41fd84bf095e180cabc806524720304234cd3b1da2417474584892041030642f8d3b01822abc23987cf12962a543678a9884172e4c5ec838d193507ee79f93a9057a1fdc23486b90d6e0dcc0fd83170a7e08b4081843504151316955933888d30a24b4193a908d112fe1449683097e11840f98818897f0a24b418461037212be33c881889530a249d482bd06b2104c1e344619e7e0ff423044a180ce009c4474489a21640f2242c4850fee06e4abc820d1cda2544555448582f2187a230d58d24f105460a8957888bb0f2c968845c88a71c9c272442d99625074620442b81aa184c206c8d312ad0e5e1cb881702a615e424983250d660c9c6a283231026109c2e7841d0ec21d9428790a90856152c26085930b1a0ae425783ef09e10fde7e48fcb0ca63f121cbc39702a606a42bc84930ac10e5e40988170b9e064c1cb40478fe6011a1f1c7272c510f567e392831f950f3e2cc84288223044456243c196a2) (ReplayFast.packedGroup 6 0x173c3f092552aea1f4c24984950ea208cc0348aad010e140c03e8797252e39ac30380659556019412e8e7f2cee29c453d817d148203c4b604065807e01940938a5880d3123c24a95eb287e2a4c8e98069212908ce387914f256d03be04781a303e6173c2128417092a204c2478493058e0794a20929d00de11440f2824f1e4603ba047c2c703ca2b140f881e5082e1254247841f03e60b1c15d8275017606dc21284270926173c11985f30fc21f943fa81a108a20afc037808f1ff20aaa13ad18f0bb1023e05d841f036e16c4212842703e6079420b82c7092a124c2e781f1102608cc15d85f30bea47d422886210fea18343f287e1091e01bc1488369242a0fbc8fe8275129a0a14047896b0156209c32d8b5517b6301c654823b12bd0a460979045057a03ac32d891112c2463414842bb83ca109420b841f03e6173c21380bb058e125424981f104661fd415f848f00de1a4c06384ad08a21a240a092b728ae0f8407882ab857629c2119c1b700de2ab4549861f0a82170402f91771c8208cc07882aa858f07cc40585ce852330345d483d316110a165ad80f2826b0cec09a4275a2ce550a138ccbf17e22d94a968c1484c3189458f425d840a2b12059c0b31739090e11a82072ad504460c38110840b203455e8243040a225c40583fd06b50816407880d157a0974405863f0c8a2b045538a9b121a2b044068abd15561af4542872b040a563ca7c933908ae2a3435493130f3e10ec47988e906f109764068abd04872ae4362824284b708d48b1956a840b203455e8205150a096c02e880f080e1424555965915362a9c0258a8c84b7202c1ad4205840a090e4058ac0840b203455e87d306b61df4395890c83ff18bc93b41f98c3e13c20fac1af09ae06ca0a2c1f5168a2d5c31b842700360bfc2c284150baa4b8c1df80ab028a03b421089570e9a0fcc0fc4145828a30320fcd64312d2222c41782d304f208ec57041458b2a05120e0c5dd00f607020fac813102e2e720f5c52d24b5073e0109212838f1a2c148419f8e964a1a0cec411262505ae2da954b0a8e37c42b841658ee61dc44954143961a050c1818b60828705ac0a1875515820594209819d095e10940bd87f702da179c0d9878b0f2e06aa0cec16b02ca108c0a183b302be1cdc5b082790eaa2b0438e8dcb103212bcaf8904917da304468a87bd0bc225720b5c3d107ba057c39b8bed2d8230420b2c7551582050c14c8819095e07ac0b283fb08522d141fd817b02da3b8c08d81b282cb2fb40af873702860ecc3aa8ac1103207ac257871d278625a4443888b16c2304413c89412b9e4e944ae83d3046a32f40ad8baf036a02441528209271a020a0afccc50287006c56041358f2e0cf46ed802880bb20343e587c500ba0d72097c1a127da494c35540b583ca4f3c05a842902de1fd4b4981db0e8a048412d96d3039e02fc089cfed08f1043e2a38c2081ff0ffc74140fd80321faa07dc599048604b207cd6972d9605aa069d3e106da09c40a695da817707c40f985cf1016066c0cf8e1b0176173c409842503ca54a40cd8187033e0674213841723aa034c3cb80fb2a9242b41b5848f05b203be09180090132299c5398a6f0b1e29a2074c87f1961028e00480a281a7021c3028a930f3641b485090831ee63a6c829875b04c100fe84690891eb64124830900f01a600fc09e875b038d02ee04984de81473b6c04c876f12fd01de70d8110807b00f41bb4051981e0cc45f4401f8ec21d9406f401d803e008c0744019873e10643fa85db0fc61f9c3f4881308261094211880b102a0e9c1d28019003a04d425683c3001a17dc2f982c701460bf402883ab27b64a049ea917f21ae0f2c124802924a61c240d78113288237b428890f328e61c5c77f8a55025e05944358f75106101461d380a30fea0e9c09a83c3001a17dc31083890c3606bc05d8023065618841d2838900ee08d47fc93b309a2141c02880f114e22b140fc8a7a80ef081c03b944126360a1407e407785e601da05dc32b067e4fc4102820701fa510403bca55059601dc5388ac501de259c450956b1ff9028e3fa872c80ef03c43428212803b190400cc423084a104c3f187e7003205bc1d187f503b2076c07f814b04aa454c9d1947726964c6c23c4019874e2054405842508261fd43f187e70fd204d498b800d003a1e5c2fd83c9003201a65388ac507e229ea00cc8130fea0e9c3f381350fd21f8c98b801d084a2054405800d0bf6104c3cb83c9011601a455581af0bf20e9421183d51dda2464a1784d7091a1d4c22890df00324c6c1bf829904ba07d47d98f7d1e6a0d3c0874069902a104c2128aab0fd206bc405800d2882057ca178491091a11dc6c882131dda24641dc82651e5a050c03b8fc0803b10943f4881510161f8c3fa83a70fce04d41d284230826204c16380a3017601a498b800d0d76186cb4280c501f20074555815f84260f5200ec7f5095a123400e92db1e0503e692980a9155607fc57686ab01e2057a060c0a901f102ee35d84a108a2085c813862f040a550a051c7f5058e1f8c3f383a50846104c10080a3017603020ffc0f10c7503063fa82f304060304256801d067d028e10087f5058e10943f4881510161f8c1d387e7026a4c5c00683a50846204c05181ff24a64ce4a48947304ea3aac256942f099e3cfc9bc4275a882)) (q (ReplayFast.packedGroup 6 0x4f6c031925d034a0a5404481af0792136c09a911b23ca00cc3264089810a1fdc3b080210e4e105420e93db00c6069414a8003063a0094193925d0ece065c0b88453005210bc2a540858042000c30d8813102e2e743b08767083a108c40680250e4e0c8c18e8325082a109c156808929ae0214162870f0e76035a042c31d0042000c30d8025084e1054192881306462034211841d0ece1d8440b82ad0112535c393832723ca48a428880851cf205646f24089835e027c02a808181e23eca001c3250646008420e87270ece5ad42118025063a0c9c0628813102e2e74213800312a20e5c02a81b9036610541fb880d28b60ab49ed81710d3e216433680570219000e012831d064e008439387672d6a03144068813084e107440b86fb08460c9420a800309464b8c39d824f0131000e01087270ece5ad44068813084e107440b86fb0ec2108c191831d0fea4df432184a72c0a000c040818f088e19b4125405586223902023c19305c100964098025003e008430e8b9d0c36183418e8325064e1054213801b0a620d9406a804702b60154323969b06a62c541ea4055973a255c20685490166110c26c4039980a2d3c28284bb1725009620e8813084e205c012880d0df500964098817173a109c01c831d064a0c9c20a880d0112009402a8578804b10540108813102e2e740448423084e4f3c01296b900720c74192846b049e02d40ad969b225a022c0928a3f12a20eb40e8859b0b422cd40f383ef05a2359205ac31d0042204c40b8b9d1462203401c80468117343c2204089804228c44098817173a109c01c831d0366056c40680479a2a10341b2899712ad00964098021102e2e7421396b900721c9c191831d064a0c9c20a8025004e111425282970af2011c37d8055036606e40448617073a0da4093869e81130c8ca758813084e092c211866c80ab0abc0a993cf025500e601083231026105421383dd27b62034afb85e70056205ca75878327b200e437d40218646204c20a8427083a022402a801f01c600ac010957e80ab015420a841d01124f6c3fb876706460c74193842724ba022c3b08765057206d40b8824d08da1c0a045c089082a015440b861f0c721aea02ac415083a02249ed87f71026205c02a87f906460c7421381550df658d40bc93d5003e0f24abf8859254e1e0c3c581af0116026602b8a70811303d404c8089102e10741918327084e050431e861f23a606d43b080b4828303d40448813102e01543fc841d084e19040aa40f58132022440b841d0646105421381db03b24c6c0da81af0c3e051c07a940d0265026604487671026205c5ce80550ff21074191831d064e1054213921f02de187c8e98d09084605f40a083f712a218941cb84f1038609ac0a4809904cd05f621388130ff2187c5ce831d082a078c1cb812a816b1d940be408990262c9c02ac31d064e015431080b501121554b42940d018a1d9c7f14089882a188420e8323084e02240b7845e81131fd4310831d064e1d143b3876501124f9205ac0550c4202d20aac61f0df502d64068813102e02d41738956816b1074191831d10260c9c2138b9d0c3e34243b3876501ae2544044839680ab204c02a880d102e2e743b08765016a187c12e8427083a0c8c43f832702aa06d40becd9705710556409816d12ad05062138fe8816b108c20e841504ba16b431e80b480ab205c20e831d10261054213880d0df6187c211876700aa190412e40558d763f8c05a805482570d940924127882a109c12c93ce823b054c6a241038eaa373a077c26f06e9036eb3491d2810b065cb14861e80bb0a2c7ae405581de510492e80d900aa019c7e5805d079211743c58e6f25320b3a02ecfcb24ba0364a20842900aa036c9ed808500ba0b3c737822b24da0e7c38487130a1a05c4014849708de10d41db405d80ba4a62077cfcb040a084a029c755095d013e1b1854a803f03bc306816d0fee179c77181e507ba0fec406878306561e2c19d833d07961b9c384829502fe1624081801f173a187c2e7853104620b0402784c307aa052c398835700a6188c2a6811c809f3b8c16083dd02fe179c195862100a61534027811d801e074a029c2c1190e014c0e982411899037e06f8e84803f05b407781e507f6179c3c5833b07ba1b9c1e58295020616240bf8713067a1e5c1958783101a007c26181d50a0e10e490283dd07961c24306861f18a608c426d81af021231dc64d91ff0f69007e0b680ef03ca0fec2f3878b06760f7437383cb052a040c92f858902fe1c4c3cb8783101a3b8c86a87f7023a052c1a893e1279e10a40d794eb003e52bc26d8b9d1bb6115c093862103a631dc8fd80b30b15049e105873082075a6c09585c72c761302077c4830c3a0b9a05dccb9161e083c5d840a3820e2c32047c7bd0f762f52046c31318d5021e5f483d107d20f74585839b181d01f63d481d280d31fe400d825c80cb541c60340598256076201dc1f302aa17440f985cf08a207940f98aab00d206340c48cf30b9e109420b818b0fca1f840dd842703e21254409848f00de0b1c05d803b00b227a412780a28077173c3f287e10fa6123c249849500de453c556803b0bfe05e4097904500c9016606b810303fa050402c93db011901a621381f303e212542e78813091e0b1c20b81e50176109420f808f034603bc94e8bef091e) (q (ReplayFast.packedGroup 6 0x243c55986c507be1cac55c8a411b021c7413c89410cf21d7411a851925861a9c21d820902d60a9454d809115f24aca050ca8d01ea205456080a1154e29c412e838d034a2a6c026c04d2d51069607a881515821b1455c800f258a2a1207ac0a1154e097453887bd155603d4530832d151a1e9c12040f584ba29c4050920922e225a40078a850fee4aac02282890e5e0f7c55986c122122ae2050c00f0d2a2a12022c25d14e229541fa888b040a29044a08243087d003e05095ef001e2aac28d80a1008a097439b84b514e20f748c8867114aa002431083f526010286007825d096a29c40508aab0f36482428d92ff22e10286553849b04ba003c25a80a1153634ec64640a1808a463c12e8a7114aa0fd43de964312d2222c022800f0c66096c4a08a4107b60a241e692e306561e2c3cb90d91571011612e8a710f7a056c0bc8aa7008a29541fa964312ca2404aa08a8c808b29c4007815b02f2097455380a115361cdc3de8a8d05de455a007c1491582000c538800f01e22a3425a825d1556002402282f9154d011655581270fee09743de9181028201142568a9b050206943138a550e7e19a428c81ba801f2a3425a83ab04ba29c43de87ed1566003c0788aab0012052456086c323022ae4b598a9b0a8e429c46188e7065a258489f8a60801f2a3455987a3096a0eac12e8aa71a76003c0789208801f152412e8a710f7a0dbc0079121065a2982062c0f50a5e10fa027c755018900863aa80208037013c00d401f803e006a077c75501dd000e001801a8103020400d40c98192006a0f1c7550b6d07363aa8b788243048400d4045808a006a0e0c7550c0106fe3aa8b868377073400d41a98a7a006a0d1cbdf0035065e5b3801a83271d548ea418f8eaa21520c6c7551a81062e3aa8b4483131d545ab41878d2e006a0bfc6f7003505f68f0801a82e3546400d4159a3ca006a0a4c8130035051e3b1801a82831d1400d41358e82006a095c7270035049e392801a824b1d5419441138a72006a086c535003503d6298801a81e3205c00d40dd8ed2006a05fc0d7102602fa06bc16d017e1fdc00183fb07ba4b4487281e5003e1de41e580e30e021c243898b6701bd02fe1fd95f703ca0f742f3832b0f160cf41fd816d236e031424280690036035c1fd816d236e1de41e580bf0e121fdc15485c7078e02e410681f523a9035e5aa8273029e2d3c5b28b29162e2cfc3de829d22e103160348651004102fe0348818816b1f9428e4077830e01da056c3ab038102662de82f4811b183c1d0408b87d202b2044c71b0665021e2fd837e81030f6406440638e6e45944b4891d11160b5437282d301560b243aa96150541016e31184e28087010c23d405186020b92019c16f06bd006e55e80870806330c5f4801b07da0ffc5af873f21fa259c4508969124a25940408c0f00c632641a1815d00b632ac399890706e233043de8051006615dc63582ed0a9217a4377849f2a6a1e8c65a80dd197608ec0c0895f070e11fc6258564810f021c6608081181e016c6558063193200cc635948508aa330a043c80b1986020453b80331016330c55e81e50102303c02d8cab0036018c64c8733120e021c2e485cd0b961fa463582ed0852152496a886105fe16642f4815b12d22d7c375884d111602ac98340879016330c00d8087157a00cc4058cc300b632ac0318c990e66241c0f28081003631ac17692d51c46056c61e86470612383418783d500b2076c296831b09aa135c05f81bf0d96044a040cabd00b632ac0318c99006605b45f4918f07ba3b8c5af8409175a330c1fa8bd118d5006e0318abd00b6086400d8cc280b72af440788151986330402d878b226d016e01988151982203c6618be9141e4b8c1fd8cbb080a016c5af8bad0ffa471c00b4063957a5034019cbe900c600cc661406380c62af492f8063157a05b46428081193218a42a687ed0f862d7c39f83f51006259c1fd836707ba179c5d6832b0ce632d41c2808d197502060318abd2526018c55e87f900430fec0f283dd004210a400c881880c732140198cc3181e0fc40318c3d010232ac72c8c9906e22af4044896711ea189c66087c3143e288c635916f21c2071c08f8457196a27f49388b5f197608ec6be845912be032c5b74089998632ac313919d181d02060318c3d0066303c6618051157a3214635808107e257c40448e2719310226af8968119320dbc5af4085838e259a040c6292be23262031c03306e2330403188151955018e0198cc3190a303c0318c6b07e249f2031cabd219a0bb2019c01b157900961168ef0804310543634003863a204c1938415084e00843938025101a1d9c3b08817173a000c30d8033032606a40318081062e4b4408c82ad0af2490404280d707aa08f41cb4085a7a21c9c32692292c52119c2a5894d047a57e43c286b48103018c00180210c36204c40b8b9d0ece108c4068025082a109c04085cf0c9a2a4c1ea873114e223dc1bd8f5e8103018c00180330352204c40b8b9d0ec21d9c01280210e4e0c74040823d07c61e143c780d71a1e16aa040c0030066008440988170ec21d9c20e880d004a0c8c18e8325064e1054213808127b606a439392290a2258a42368de5022a0932040c2ad0101018e019802524c900ce01080030c36205c3b0841d101a0094393831d064e105421380850fee) (ReplayFast.packedGroup 6 0xffc1e740a181420112028c71100a103d60b7861e818f031c87b40cd825e3beca4840c788de0642046c1d9001101e628c8b0315ea146c57784ff24b63c1c57f864708ae023457d404381861d4c32093e52c4e12b44fe9153038202542ae813303ad00be08c853a800f00241f68043082a0ffc1fd80c701ea104c09583e7005e2b845de827b000e10fc5ed871d0e6e01e45f286c122ca2f844b4888711162474859835517821dd4b4695d680f30c5c01bc7c725c6081c3f58ff70995001e13d871d0e6e1fb400481e50c9e205433c8bed27ea00dc4b48519090e222c36286d9128242cc0668d671c7a24a425b80070a4900be00483ed008610541ff83fb018e03d4209812b0e6e1fb40f293c312d2222c48e95dd005e2b9c4e1871d04f2250485995cf0eba08d411b80ab181a1464243930b00f2193c40a86791822359c7cb8e3d12520e4425b88e480f3081c21f402f87da031c9e1896911160024021841507fe0fec07a841302561cdc03d9141046a08ec0a1881500f200bc1038c6680f31cdc9e189691116450411d8235042a2e72017c00907da010c20a83ff07f6031c07a841302564f0c4b4888b0e6e25944558551260e52d44b388f5123a1ef40f283e70682193c21f802f0bb600cc03c83d715f622d4313886902c645ba03cc71d0eba148c09c80d31e6100be9e1896911161cdc8a0823b046a00bc1038c96805f1cdc9e18969123a0d5432794b511164c1c03c9141047608dc03d827f2bba259448088870f7a189487a85490c1e05742f4813f0f461dd4371849f0eba211c36d8523054a00bc493412b8e6e07941f38b3508422b2c5948b3f102a1c7413d93c316aa25744b4815b123a0d543ae8b370a3243345a790f50f462d643958541062219f404f81af0bbe0a4a07ac0c70e6e00240f283fb07fe010c1f680f5166a10845658b29167e205413d87bd2d822d544ae829f0536056c095927d169600cc3e48b4f0c4a43d42a483950c8e1e8c59b8b5909b2399c7c285b1013e08842e3413f8a9216ec2908182825720543069669029d03d600483fb06062b9c1f680c700120c0c57093c312ca22ac480896711421ef418383ff068201eca5a83310aa2050c231881515ea2c0c1eb88b5005e00cc57d8c6f219a2bba017c84513122c0c57a87bd15fe4dec312854902ba17a4986802f0472257a063c00907fe010c5b28045008603d440a8cb107da010c00483fb01ea30543f883ff082a2c3c5f88c71066205ac0638033193a15249718cbf0d1a1f0429495ce818f05ac5f8833118e209fc3f88c8b0f86151c0638cb90d161b044378cbf0f8e0652063cc71191605ac00481e507ce0e7c09580c703ca0f9c1cf9687027e3272063c739001205dc63885b30a8e05bc30d86411882031c1aa81092d1224e20b5cc710e7200240f283e70f4632e4095816b02ee00cc30d8c8b188216cc28d8355127e209c330417797e231c464e8177191616cc311817f046a08ec1038cbe82ff2504979888c82ef2fc49718cbf138a08ec7c3416b98e21e8c65c812b17e207941f3839f2d0e327409f92e3197e271411d901a827f31c4645804b18825ae4188412b902a07941f3860d0c1e21fc64e8a310a825bc49a6800c81eb00241fd8956816b5b045ed40a1828610841818106810b189c9e18967114225a449287bd047606043ad83870b022e8a022d3c1161d010e2018008802b02148eb400f86fa253a004c25d0fda29c40078a7b06b60fc40a488150e6e2aac0218a850e36005413f8009154e482424d81651e350026007835b102a010c12e8a71029229ec5558a85002a52d40ad80090b1e011200ac25d14e21ef4007835b029229ec1f8914b12d2247440a8aab00862a1439b835504ca146c38d896511560054530938f11b60cc405083bd0dea0a0c4498009098d028612e8a710f7a003c1ad814914f60fc48a58969123a20545558043150a1cdc1aa82650a361c6c4b288ab002a29849c788db02b636e41d88aa7151a31bc022d0bb1535010e538825d001e29ec1f8801514c20d6c40a8aab151a2f4455387bd0292452c4b288ab271e2904954861b06e618c452a4015951a003c1ad839f062e097453887bd029220545558737002a2a145098c6f154e2a6c3fa87c904aa33dc19b8339016a42ec31c81770dd900560218a55001e0d6c12e8a710f7a052453d83f1229625944b383310fda0054559868b0f461b040e389452a6a2ae454d8545154e1344a958471048e07fa00ac04314aa003c1ad839f062e097453887bd029229ec1f8914b12ca22ac39586e125861a9c520822129f627fc1e8815b13da0c4400a84b88087003c53d825d14e21ef41ad814907e2452c4b48815059201144b392b515661b040e38ab925c62a6a007c3ab04ba29c43de800f150a02840a48ac101ea259c4878a8d02562984021912082570e340788ece8087003c54280a102922b0409580030102010c55986c3157204d406e4043814202041ec825d14e20fd439f82c9151a003c54280f512ce243c4b489251116052456080030f7a25e41ef80f102fe29048c08ecf15722714ab5827907120e3c1c8818105ba04fc02192c31a1e40b207ac12b04ba1ff43be8a54814303d440a8ac104ba1cdc0078a85075629c43de8a8d01421e7c5308317066a4aac89083d907ea590c4b489670d9e221c445891d11d6)))) (q (q (ReplayFast.packedGroup 6 0x1ddc195809304120014043809505c6432c37e86ff02fe03341f389ed08524bbc4ac8124812b474c30f85cf092647bca47816112b20d9470440938656173c04994df089a1bf424981608127005cb0b91f9010d01f601d87f502ba173c03e87e50fc20024320816f06a20762043cc7f18de328a03ec00907da05742e787f5007616c41ff86412c5e589c0b783fb2bd6005c3c085450f12156c30683512aee113c055814900021fb439b807d18de1eec6038b5517b6452419889691186222c65190b305c62c0a03ec7ed17aa300c5a593c306621ef44b488c3111631fc85982e315f5014e06181df03aa19dc04989588053106c158802902d206ba00cc01901e2348200cc0190fd243a402940678c82002200cc7e90032055c2ea94e709264fa42e7866b192900668748157084a1fa42e794e70baa0ea4004815d0846005c00c842b1c79015e05a8b0280972b8409b8b0c80871524312860f0e8d00ce02b8b68804b433400b401198c21c6439b875d0d82146463396290e96004200cd511000e57da000c0430132193c034843f00d20064000831700f9000600b80690132000400c864f0012191c3e48c9d0936187c97181e5182a1c6c65f8735004a0d5417f87eb03fe0e947418365061d009639a868d0fe224dc49a892d068a032a00cc0010132193c034843f281a006404a90bb22660f0a00cd68f00d202640008639281a193c21f87c900321554ab287310b4a499401284ad0c16598c24e8349176211b41a340018306026432780690086021407485cb0b9a1f2400080170a361fa40e680331762012c0fc861f031e38b439682de8097012c31080690066026432781cd010a010c3e48555094255dc0338cb90d825acc65f4067ad0a1fd409786ab0d4a086c37f862f0931012e01980690132193c0e68085008631c407487c9000216c400b851b0cb2244c0258901126632743fa855504aa1284566957705c604bc355806701823ba2019c0690132193c042804318e203a43e485b1002e146c02592b50066196448989011266327438a80088067021402180990c421fa4034864f0b9617340008009000e00cc09584290c3e0d9438283f680974b8ca07404380d2255c043800900d2322c025816f17e21f0c60a83310132193c3f8801701d231c42d98547118632e402196270c822d9402287890ab607940808cbf04e200d41c483d10bba034c00381d882031144938902f2a9d021e03480990c9e0024645804b02de2fc43e18c1506621fc400b80e918e216cc2a396692c4e12b420d88c30f02021c9b68cb88097005c04c806900963272065c27b16ca43ec587404b809631c204cc069196201a4240408580d2255a00bc01700d23102040c16d0fee0f740f281950bce43541fd84c326ee1e0c3c5833d0ef20f2c0ed810104221c240df8496806f1224004402da33a259c4508969124a01ec1f887bd047606041c3895f1afa0e0c23f811f0196098c04286de802f005c6158815002e2f040f189cd0ff230fc428814f032a2bbc59b873f006e4fd4356830312d2259c445891d1142243c859875d005a2dec01ecee3001100b636c86d7065a1e84016803c806f005c0788c2a802f2f040f187f9006e30fc42883dd032a2cdc0878003002e2dec0408c21013230a40bc81bb2465005e5e087fd12ce243c45087bd0f42005c2bf838d026a309cac29218821f193c21f40378c9e2f040f18149021e00dc61481fd16f507fe20987ea83fb2f4461041e3809e0fc45f9410f8292043c4ca81e30f521b0461941e3821e1f240fe410f806e2dec613810f1872078c610410f8f8e043c3d481fd83fa03f2087cc2b1632259c01b8b7b17821fb4619810f09a507f62d88c2b006e2dec3f68c2103fa30e40ff8c270c4e1eec58c854712ce23d489a8457178249c42698c3283ff2dec61087a718561cdcb5991d3185215243128e91178107f601b8b7b18421e9c61587b903c6309c5e0832d048230a40f3c5552c4e00220f1c7b90d1a30ac3f68b190a8e25944a18bc0806f2f0440a839f07ce0c5c0f18b370ffa0fd44b4888b03ce4ad461986c1006e30e20f3caef1282573c11a82071871078e1cf83e725562fcc19883f123ae259445581e315de2e240ad81e701a6002400381e50ae9079e1cf83e7062e33dc2e685cb0b32100454241e3873e1d6400441d7880200220e0c21d2691069663896c717f5058e3fd918d0f7a2f9200ec0270039037e18a83ff0321013e1ee800907da060c027800302c64b440a483cb052a1c4c384870121ae1fdc00f81b5032e037a027c3ed03064f6c0b190d725a2013c0a5c22b29d610a2027c3ed27b601a40ca81630792002405f83cb0e121c043c587830d4e013c42c86b90296503a027c3ed02c60f2c38083c90f061a9c0ca806903064b4400480bf27b6013c384878b085209b435c81d302970fd459641018202052c0c58428832b497c0044191803210a20aed5f1001104f695a8d5e81db0ecc0a18cc51a2a03b45138bed01a22d846088a2b23964f0c11d94b504fe0cc44b489670d92357c0f1815d274a222c45092b505aa0e1c7fe8baf060e04f41a5876d2401060e0f2800882eb05d473e417f8fc207340d04177843e1a0a06bd25f01ad005e5e08017187105ae30686910859058e0b68008829f4354004413f98c22fec6578b8282672fcc30a8bfa8257) (ReplayFast.packedGroup 6 0x1a639780a707d60f942af81ed03e2109c03885c51e920bda030c01d07d618341cf92b523a6094c4f680a70e5e059c030806907ca157c0db81e1056901a61f5839f04a627b40b392b50e5e029c27584e91c9e0c5c08c808b06420d84111917700e21c440f881a1036a1f2403b401d82ba18341f58073003a195c31c860d07d601cc00e8069020203ac0b9811126a6059c29983e503da01c2088c0690026574409140eb8c1a0fac0398069002657440db80a7024501ce03480130c1a0fac08b90bd095a173c0808111033611a4af5855b084e18840398187002e03ac0e4851b0c2a54bca5b4123802e03ac0998615086d01a6256860d073e019c0fb403380d200ca090c0690349047e034816a81db01a4076404580d20112062c0690189028603480a0823b01a421f411380d2055205dc069017501de0348076815b01a4056411180d20442087c06908190436034842a820b01a41db400b80d2002a058c0690161040603486fa813b01a404e40ef80d20d92006c069001903ae034887e81d301a40c640d380d21772068c06912b103360349204819701a48e540c780d232e2060c06918e102d60348bf0815f01a45b240ab80d2322a054c0691829026e0348cbe813301a4587409380d23272010c069176100561e8842903220e7c282401381260054603800907f60f740b683cb0e123b8c009869b21aa179c5cc93db032a02fc0278b971606083c36783030d8232b47f88ca910b2554a00ac015191e31640348bdb19621ef400a92050a920cc400987a30d1625144b392f123ae052200ac069173a052462c81e70042004c6588c7b002a2f6a032c057002d00865ce8c07029201a4010800880af433400440139946004c95a80691606004c1f3831719622f6c3de803d180e01944ea827b195a05241cf8737229625744b4815b1116002409180070852015c06981d5015642cc0618b5480af33dc42685cd0b9602ac2cc90b316a9004e5ce806919622f6c3de80930e6e004c5818057009e06548a58b5512d20c0c13c888b05aa573c11a8214812b0f741fd816d0709015e0348cb1180e03ac02b4013801201a40098389172e2f6c19680931962435487d8c0700ca2d540cf91d71952259c11d870c802701a45cb8bdb065a32c40498737140a002486a8759180e01945aa830b23ae09fc4b4896711162494450819f195208ec0c091411ffa0b74183838b002652a2049c149173902360b786410241021e1c687b704764862041c10d02260a3a01fc60d0b8a192201dc27b04fe2b2a00cc005007618dc00c80c3102a0e0481b91b5029a2c54a7384c88033001424490e900fa006498c8815002e000439b803381aa11f41b2848a8053193c21488150cfe051200cc005003240dc8da81250cfe18dc874807d01aa11f44ab83650c52423a00cc815000b01f401d80190b9e3fdc8718087000a00a40048053024a10a41f380830816006401d8ff721c6021c03e80050052002402990e90b9e049421483e7010602541b287e10fca034401984950726056c0b48199061600fc04c95030126074a01fcdcd0c923822019d0e90032173c7fb8083012a0d9487181250fc21f9428a820d00661be42d78493007e02340b48099886635ea01fc4930a16075449781691af500ce28a824f1e863a5425184b50fa60c34aeb803f0066555c72791b8806714547a184b50b5e1c0401981a7047e026201fc477092602640d68033806600fc324834c813304ec7ab8175013634bc43a4095894605342e88493092a16bc37c897b03a24ada041d0e31fee04948718ff7162a173c3f087e521d20d94041874b2aa60924011820301524bbc28a817e8107123c5e180a90a29014e251801900763fdc87180870b9e1f843f290e90ea6030c05e80950132014c0b480af023a123c06394d30396020c20e871100aa2f0a057d0e9094600ec7fb90e3012a188400c85cf0fc2256492a8519092a17440a980bd01861d4c91882ff083a015417595d704fa074a04cd0e31fee2c54a388958812b220458a83808053002400c803b1fee438c04380050e5e4aa4053905f0946173c3f087e521d201f4014809509ca19d41c9815b0152026427c84fd03b9026635b80d10132503a054c4f30fb9026635b836501260c2a04ac01900763fdc8718087000a4aa405385cf21d201f470d95570dba056c1b283c106160344a078093815e265c4b38c77180a324c0e38bd88053029caeb950326da386c2248028810f06541ee8429001243540924005a1c6064c03e861f0b9e00ec00c87e10fca43a4002849323de585cabb948f1c3602549358959010e417c9b580ef0abd021e3c88c8107ce46e2002c00121c601f48e9861f002e173c01d87e10fca3fdc04980050f2e0264043844d05c604bc1b0923d1901026621e8fd281271bf470b90cb087a021a002c005000201f48e9861f002e173c01d80190fc21f948718ff721d248142d8817f0a8a073c049809902b602a4043844d05c603340928d8c8153230c49187bb18ed026604c80a907d2417c15981b3248a083204cc1b503620f9c10640938a8a001400090e3032601f48e980170b9e1f843f290e9240a16c4049895924aa1bfc8fe90cb1186021a049d0e31fee173c01d8b1525de041404685751559001600090e3032601f48e9861f002e173c01d80190fc21f947fb90e90b62)) (q (ReplayFast.packedGroup 6 0x22ac59f855113c227944b387ed005201a4626801106820f4c316813f15ea067c011802d18cd0046019802700a2313459f8bfb005e005c02580130c4a43144b288ab179624ec0ad855107a227844f28969123a1ccc41381e500522e0c02985230a42007413085b900aa0a64053872f256a0f5c0088305117101560148b83073e27844f281e5000e21b47d4401d80a207942ed860d003a192402a81b5000e3e6c7fb810280a7004c312865d0cbe00742d880548067009c028802f002e012c00986250c1e265c0ad8053177a2f445b983e70096004c0f2927d1806191c0198fca80a7005c0258013004e01443078625218a25a4445802900a6138493e85b116922d2c87a8bd10f4606f463f839f256a0e6457d95cf1905014e0258013004e01444cb86250e6643144b288ab0c1e010c37a815b00a60ebc1e881e50052191c971806b21ea2f443d1806d00de2ea465980330e56150433e805900e101be3238051218a25a444581e51f9600a43e4841500662c5c86c95cf0aae156456d805d814e0172036c1e5014a02e429985df082a076a035c06b0f722f92035c60f0c4a0794014829d04822da43d1839f00662f8421481db00b21cac2a0867d20d1014e02580130e0e0ed48e4806f07ce191c0199074805f009c028873700521c6c029802e80d3176c98a85491899014e24d87ed0c4a388c78d8b3f17f609fc0b24051809e03ba01dd1c900760ed2020c0290a320c6c2e9875c806700a43e4841503ca0e7c00389ed014e1cbc30c8f5d035e155c028402f902a004a013c033009a556c00990fb07fe065439b802707a21074034805f09665b645734027804e00a401783a707fe43ec019955b0bb6013402980410f8e004c31280bd01860794214800d05fe011c0f4812900be1ef403f85191e0e5794230406980660134aad801307fe065439b83d1083a12cc13b805f274a04841dd8c0280bf2f541dd8bca80ab004c2ed860d0c1e4dec0068bfb20ee2f2a020c5db0081009e014802f074e01ac0368033009a556c009862521f6176c01380418e3a4dec02a40278e6e01340798969110e03fc17f91fd0946556c061875321f60ffc0f2807f0a323c1c87b847521de53f401382770e02017c5fb8091008e010202ac7370dc61c749238afa8083107417f80bd032a01fc03c82a72236015415b402f80660134aad80c321f60ffc0ca81e5005201a420e83190b3211442a0852d005e3c1c247800d008e003430680130c4a1cdc0798965115625ac7ff8ef904f601bc1f8895d271e056c12f80e9008101be5a492f280d30ffc014806900de1144741406983ca00cc03483ff096609dcb278a9d009a556c009862521f6065439b80290fa601c4100824504d21004a6f80f307a20f9c4b288ab1ffe44e477c825f136626dc16d8be080d3029429995b0809b030c3a983ff03ca191c59981dd145e07ac07d807080671cdc01480170066205434c83090026056c31285ed104a058a019c017093643ec35681950e6e012c0098611248e00cc601827b15f5012e40a80288067126c3f686250c2205949238f1b17aa0fc4601402f8a5a1194783402980522fb4004811d005201dc608807303ca0fc48eb833112ca22ac0178143161a0ffca988b88805f01cc08e8077005200240ae873718da4c6487d801700664b8c076402980ee01cc04f80290e3a041a014c07700e6234c08e80770052092c0ae80d5005e2ef41c686c5009a01a4239402f823a01dc04f802f02ba03542a4802904961e8403980ad239209ec0e28473009601a69718e048097012c0398029023a01dc004815d01aa152412587b10fda079431496a912ce36641ac404b823a18dc0044029813e047403b800902ba035403987b10e6e07941f3810f005e1c740148621090618d48ab86cf08fa005c02696b907120c44034402f80962b9a014c11d00ee043c3cf809f0012001c1f380730e6e079406d896912ce2474487802f01421d7428c84f70b6222fc1c48028805f036c4b2890112ce23d408e8077021e1b14239800902ba03542a4809f000e0f9c03987b103ca03e423e85b5009a18a476185870712005c22b861d005e31d206dc11d00ee043c3628473013e0024003815d01aa01cc0f293f52d5203bc07c8e04813f047403b800902ba01cc39b809f021e4c6487d801700664b8c09e409f80e601dc4698077013e381436292e308e5027e08e80770496057406a80730f621cdc02686292d520e348ab8bbd002e4724011829c809b0134039408bad2a0352039c00900e6021203bc00900e7122408e406985ae302a017c3e713da07cc39583170cc61a9c04f96b5044e00bc0dc40618c1a036c011c0a700461834035806f003a0c7c045822500c2046c0c1855e80c31cbc05383e91e923b342744023814e0fa43068061004601a403981b901ee06d2039c72f014e0fa40f8842700e23d2422584e880d307b4034402380c2008c05383e9003a183422d822f084e022c034c1150371018605383e90c1a018421381b50372000c98c801d09e244b408d8151001a01b408e80690e8633da034c72f014e139c4cf96b502ed018639780a7003a18347a4805d232e116a00ec60d07d6018400e81ef00d2022c08b8223059900760308815029e0074086801680c30074306806123a60fac053872f0ed601a408c811701161ba4111811d0351) (q (ReplayFast.packedGroup 6 0x1404d80c1010a02c42a3879f032a0f7402780af0476002c321864b02f219c42f985cf26ee041412880211b8612aa005c085032a02bc027815f01821e7c00380ab0a8e001404d80b5019a002a002c005010a025400440078002001c0028127010a004400c809b0f9e05c40be80310e1500660008011002e02140ca80af009e0f740af80b50046228c043802101920062011c0af000e02641fc965d012500660008003000a049c0a080dc802302140ca80af009e057c060879f016a4dfc06680930a924b8c04d800b895600f401040078022053c042400580020524042814f000a004401e8084800b00040a480070156031c002815e800f02ec063800b0032004400080b5013200840af867b113222a444e8887071a1b5404987a50d16007405480070fe209ec2a88a33276a17c4067854f00ea522c448401d8002190c00f80088033002c04983d101a6192c34a8013023e030400b85b3058500460008148800f0084054809901a649fa002c6c325c6026a000c0110032000405a8009000a433404940058052001400880c1003202a400380ab102a004c0e389150b66188c307865a803300f40088007015600140108019012600743218695006e02d430680170182004c3e1832d0a36151c2d9924d0de6230a00ec0110032024c02b8000803300440058004800f004400292e30d82026a002c009000e109c20a8011004a000401480c70f52108c00294a319ee09bc36680d901ca0efa002c011004a00040258007084e107420a80c7000a030400c800d002602ac2d9809b0946433401487a929464e1c98190ed099e02d406880af00a20612002c0110096001c20a8029018e4b8c060800508460e62003c011004a000401480c70e56537c00880070052008c00e80208047001c008802500024aa41a0800907fe0baa003c183000e00441f4804501320f9c1e880af004a02a40638029016a014401d8035115e0a8c04d40078022031c012800100521504003839f040201440528023008a034ca4b402380a200440128001018e008c8bb40078022031c012800108520fb40039177014e008e34380c10e120a1c15e80930a9200440638029256a0084012800101821e9c054832f0046095c05787f10f5202d4943809b0d1a032cab4883708620d24473959f2921001e2148011004a011400380d31f31009600880c7007a0f740278195002200840128415084e4f6c00490d502f6062c0a584230236042a012c011032a00940a78044804b00240088195015e02d402783fb0bce02548a29019013500560f283ff0186191c00a81dc803b0e7c1f381d6802b0a340964011801200440b780152176009200ac00900220054866801702de007432780610b1d00960048011002a00948668017005243540b7802b003a300c6268b4b0c2a023cb3d896b104e19743108027042d00961f481e501be00a200ac0150012004401480252c4e3134013c7810f1201f407e4025801250340084015803a00ac0088009163225ac4138025002a05bc0f28229167d00963138024802b007458c896b104e189c015801506062bd4012c5b30cbd005600e8b1912d2247400880090e6e0d54012401180560074008802d173e31dc3dd8015169e009c57f871d060601fa013c01500a200445a78bd9003a00b463b8b1912ce22844b4891d0f762e7c01580090052435460283310686009c00b80890066325c1038235005e257a013c01d0022008c0134015801243ec0088195180a00241ff8bd9005a31dc3dd801d173e00ac0f2873700522bfc38e96c100fe0bfc00a402d80222f6401487c90012079400e864f0e6e191c0168017010230148eb8969123a0d5417f92e3192e00cc5a783ff01861d4cb65969f051a02dc0c985c68067475c4b288ab12ce22844b4891d11160cc41f887bd00221cdc044893b04fe08ec16e802f82720e1a016c0090c8e00445ec80290f9201349718b4f00a2325c11d86c100c6324c18195d715fe087c86a841b256a170c07390d88057002400e80110a36005c016802b0c8e01349718b4f192e2f64028823b0eb6018a015c011005a2f6401680110056013c1f88c0480570074016801118ee2c644b388f512d2222c3dd8b9f0056146c00b85230a320024327873718a600648b783ff07f610545a78c0504fe257409c9307007e49f2016c01d0a360192015c01d0a36005c00490cd003a146c00b8519001207940158647009a00b43ad8048805b079420a805107a900ae00e801118ee2c644b5882712ce23d43dd8b9f0a36005c25185190c9e314c98a85b321c2115c068802b15fe008c32d402b8022007463b85b3163225943dd80090c9e1fb414c802b172600e402783fb17b2380c4a1402b80120794014839f07ce001caed800d085207047358047031606248344027a0f2314a00ec04b0025004600481e50e6e00a4013805100223b8c86a83fb02da179c1ee80bf27b600ac1e5877902f612243c1832b07821c240098625218a25a4445891d003a0e5402180170dc608c402083c700be47f45e882410f462e8200ecbcb15ea573c6334011804e0144014802f002e012c0098625218a25a44b2888b115600cc59f8bcb17f6154419883d100221f2432392e318ce4364ae7823b0aae156457a806305fe0172008c02700a200cc5fd8bcb06621ef401780170096004c31290c512ca) (ReplayFast.packedGroup 5 0x101e2000400a81490026007c00180250009000e003803d0002005400981490166000c1f68005011e1ffc4b588270cbe14644b388f5021e11f487084570002000c20b840f029200540808009028248a400d40078002000c20b840f0292005408083ed0026001c00b861b000a023c5cf87ff003e25ac087847d00b60352003c0010006103c00a8149082e12d408983ed000a002c00f847d000e4b2c00840078002001400a81490166000c2078417096a044c080860d0b9e104c009810f08fa1e9c3d586270212019c27a4003800a002400686410002000c01480010006001c1f381e5085200540418149007a03540098611001e007403d8c030042006200ec0010292001c01e80d5001e004c308800307ce07942148015010600745ea802181de0674061845717dd003e00080150292003c00940078002001c00a814907120034009801f0496001422180090c82043c06a87a704822b441968bec803f007c0044007800a0004001800903ca10a41ee814904960f4482f800d0c42008400080150292009c087847d01660e6c2a380071821008600080150292110c001800903ca10a41ee824b07a2004c087847d177a2fb443c81fb01160272006c009001a008c01090fb00a100360008003004600840f2800d011a065c30f400d8002000c011802107d210a400a8149002600341fb82fb1092125404b402387ba013c0118008804300840028001002a052400980258c4e11f2010c0010042052400a85cf083e3f9c0008015029202ca010c001000600840c184288043000400a814900061094012802105f63fbc0ab80e11a8a068a010c015084a0094010800900564f840e181f52bfd00ae0048021084a07640008015084a00340a480c501e9009609880088043000421280150292050401093e502b2044a010c42500260f5400480c300a100560f3800900020094010801f00060054014c197002d007e00081e50292000c3fb83dd003e0fec2f3816d08520f2c0bd878b0f2e06ac1e24025800200140a480131936314c3cf85bd01aa013c77180d704161332010c0010292053c06a80010292053c0028013004a005c469802101de388a012c0010006065a00ac0010292009c0008013000a18940a480030c22126c391801512ca2404b6d87710ee60092013c0a3000900560008013000a000c430801500a1009629380150b7d008e000814103ca052400987f7003e0fec86a80e307ee051c06282e8804300040018014803b2f6472c8bd48033301472c8c02802342dc009400f990e304472c83f117d9002e00e824a800f1ec43d0832d001e159a002c0010292057c05a80070156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36742 : (runProg 6 (evenMask 217) (s36742,get4 s36742 0) p36742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h16 h52 h62 h64 h78 h91 h96 h103 h106 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),Z7517,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4652,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1588 96),Z5555,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2336,Z6580,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z207 65),Z3506,Z7760,(R u65 Z207 65)⟩,⟨(R u53 Z1041 53),(R Z4993 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),Z5806,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2498,Z6824,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z428 65),Z3735,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1185,Z5171,Z1185,Z1185⟩,⟨(R u103 Z2016 103),Z6054,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2741 117),Z7089,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z644,Z4128,Z644,Z644⟩,⟨Z1358,(R Z5379 u106 106),Z1358,Z1358⟩,⟨Z2198,(R Z6321 u16 16),Z2198,Z2198⟩,⟨(R u121 Z2933 121),(R Z7406 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,Z7584,(R u65 Z30 65)⟩,⟨Z899,(R (R Z4714 u62 62) u126 126),Z899,Z899⟩,⟨(R u96 Z1649 96),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z6640,Z2401,Z2401⟩⟩,⟨⟨Z264,Z3575,Z7837,Z264⟩,⟨Z1093,(R Z5030 u15 15),Z1093,Z1093⟩,⟨(R u53 Z1891 53),Z5839,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u52 Z2576 52),(R Z6902 u16 16),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R Z514 u15 15),Z3782,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1222 96),(R Z5214 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2047,Z6142,Z2047,Z2047⟩,⟨(R u53 Z2760 53),Z7132,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z692 78),Z4287,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1435,(R (R Z5406 u62 62) u126 126),Z1435,Z1435⟩,⟨Z2234,Z6352,Z2234,Z2234⟩,⟨(R u57 Z2950 57),(R Z7429 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3378,Z7648,(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,(R (R (R Z4919 u15 15) u62 62) u126 126),Z941,Z941⟩,⟨Z1736,(R (R Z5707 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u103 Z2442 103),Z6717,(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u103 Z323 103),Z3620,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1125,(R (R (R Z5054 u15 15) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1939,(R (R Z5869 u62 62) u126 126),Z1939,Z1939⟩,⟨(R u52 Z2667 52),(R Z6943 u16 16),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u4 Z560 4),Z3833,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1288,(R Z5276 u106 106),Z1288,Z1288⟩,⟨Z2072,Z6212,Z2072,Z2072⟩,⟨(R u117 Z2833 117),Z7217,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z740,Z4392,Z740,Z740⟩,⟨Z1484,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1484,Z1484⟩,⟨Z2264,Z6430,Z2264,Z2264⟩,⟨(R u57 Z3014 57),(R Z7453 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3425,Z7701,(R u68 Z166 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R (R Z4950 u15 15) u62 62) u126 126),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1790 u39 39),(R (R (R Z5777 u62 62) u106 106) u126 126),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6787 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3690,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1158,(R (R (R Z5100 u62 62) u91 91) u126 126),Z1158,Z1158⟩,⟨Z1971,Z5990,Z1971,Z1971⟩,⟨(R u53 Z2722 53),(R Z7038 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3880,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1322,(R (R Z5310 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2140,(R Z6294 u16 16),Z2140,Z2140⟩,⟨(R u128 Z2894 128),Z7287,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1532 78),(R (R (R Z5497 u62 62) u91 91) u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2304,Z6498,Z2304,Z2304⟩,⟨(R u128 Z3084 128),(R Z7475 u16 16),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3295 128),Z7527,(R u1 Z14 1)⟩,⟨Z864,(R (R Z4667 u62 62) u126 126),Z864,Z864⟩,⟨Z1595,Z5571,Z1595,Z1595⟩,⟨Z2346,Z6588,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z214 65),Z3539,Z7772,(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),(R (R Z5014 u15 15) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5815,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2507,Z6834,Z2507,Z2507⟩⟩,⟨⟨Z440,Z3741,Z440,Z440⟩,⟨Z1198,(R (R Z5185 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u103 Z2022 103),Z6078,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2745 117),Z7108,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4181 u62 62) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1394,Z5383,Z1394,Z1394⟩,⟨Z2212,(R Z6326 u16 16),Z2212,Z2212⟩,⟨(R u121 Z2937 121),(R Z7412 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,Z7600,(R u65 Z34 65)⟩,⟨Z908,(R (R Z4722 u62 62) u126 126),Z908,Z908⟩,⟨(R u96 Z1653 96),(R (R Z5685 u62 62) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2413,Z6656,Z2413,Z2413⟩⟩,⟨⟨Z277,Z3589,Z277,Z277⟩,⟨Z1101,(R Z5035 u15 15),Z1101,Z1101⟩,⟨(R u117 Z1907 117),(R (R Z5845 u62 62) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2609 u116 116),Z6920,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨Z520,Z3799,Z520,Z520⟩,⟨Z1231,(R (R (R Z5220 u62 62) u91 91) u126 126),Z1231,Z1231⟩,⟨(R Z2055 u39 39),Z6156,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2783 117),Z7159,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4306 u62 62) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1444 u91 91),(R (R Z5410 u62 62) u126 126),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2238,Z6362,Z2238,Z2238⟩,⟨(R u121 Z2974 121),(R Z7435 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3385,Z7656,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u91 91),(R Z4923 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1744,(R Z5757 u106 106),Z1744,Z1744⟩,⟨Z2446,Z6737,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z335 4),Z3641,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,Z5059,Z1129,Z1129⟩,⟨Z1949,Z5954,Z1949,Z1949⟩,⟨(R u52 Z2673 52),Z6967,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u68 Z577 68),Z3840,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1300,Z5282,Z1300,Z1300⟩,⟨(R u57 Z2089 57),Z6220,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),Z7232,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z745,Z4480,Z745,Z745⟩,⟨Z1496,(R (R Z5468 u91 91) u106 106),Z1496,Z1496⟩,⟨Z2274,Z6454,Z2274,Z2274⟩,⟨(R u121 Z3028 121),(R Z7457 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3441,Z7723,(R u68 Z170 68)⟩,⟨(R u68 Z999 68),(R (R Z4957 u15 15) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1797 103),(R Z5783 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2485,Z6794,Z2485,Z2485⟩⟩,⟨⟨Z387,Z3708,Z387,Z387⟩,⟨Z1165,Z5114,Z1165,Z1165⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨(R u53 Z2727 53),(R Z7071 u16 16),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z626 78),Z3884,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1335,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1335,Z1335⟩,⟨Z2151,(R Z6302 u16 16),Z2151,Z2151⟩,⟨(R Z2908 u116 116),(R Z7303 u16 16),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u96 Z790 96),(R Z4586 u106 106),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2316,Z6518,Z2316,Z2316⟩,⟨(R u128 Z3097 128),(R Z7483 u16 16),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3307 128),Z7553,(R u1 Z18 1)⟩,⟨Z885,(R (R Z4686 u62 62) u126 126),Z885,Z885⟩,⟨(R u96 Z1638 96),(R (R Z5584 u62 62) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2350,Z6606,Z2350,Z2350⟩⟩,⟨⟨Z228,Z3545,Z7787,Z228⟩,⟨(R u117 Z1065 117),(R Z5021 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),Z5824,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6845,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z3758,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1207 u32 32),(R Z5193 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2026 103),(R Z6110 u16 16),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2750 117),Z7119,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4220,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1404,Z5390,Z1404,Z1404⟩,⟨Z2220,(R Z6332 u16 16),Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7418 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3353,Z7623,(R u4 (R u1 Z39 1) 4)⟩,⟨Z915,(R (R Z4729 u62 62) u126 126),Z915,Z915⟩,⟨(R u65 Z1692 65),Z5695,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,Z6664,Z2431,Z2431⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3595,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1113,(R Z5044 u15 15),Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R (R Z5852 u62 62) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2621 52),(R Z6934 u16 16),(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨Z541,Z3806,Z541,Z541⟩,⟨(R u57 Z1248 57),Z5231,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2059 103),Z6178,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2805 u126 126),(R Z7190 u16 16),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4340 u91 91),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1455,(R (R Z5417 u62 62) u126 126),Z1455,Z1455⟩,⟨Z2242,Z6382,Z2242,Z2242⟩,⟨(R u57 Z3000 57),(R Z7441 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3412,Z7678,(R u4 Z154 4)⟩,⟨(R Z969 u91 91),(R Z4933 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1762 u106 106),(R Z5765 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2455,Z6759,Z2455,Z2455⟩⟩,⟨⟨(R u4 Z347 4),Z3647,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,(R Z5078 u106 106),Z1146,Z1146⟩,⟨Z1962,(R Z5969 u16 16),Z1962,Z1962⟩,⟨(R u52 Z2678 52),Z6988,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z586 68),Z3859,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1310,Z5291,Z1310,Z1310⟩,⟨(R u57 Z2100 57),Z6246,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2847 117),Z7244,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z749,(R (R Z4508 u62 62) u126 126),Z749,Z749⟩,⟨Z1500,(R Z5477 u91 91),Z1500,Z1500⟩,⟨(R Z2290 u106 106),Z6462,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3050 u91 91),(R Z7463 u16 16),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3489,Z7736,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z4964 u15 15) u62 62) u91 91) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1805,Z1805⟩,⟨Z2489,Z6799,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z398 1),Z3716,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1172,(R Z5148 u106 106),Z1172,Z1172⟩,⟨(R u103 Z2007 103),Z6020,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2732 53),(R Z7076 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4082 u15 15) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1339,Z5334,Z1339,Z1339⟩,⟨Z2160,(R Z6308 u16 16),Z2160,Z2160⟩,⟨(R u57 Z2921 57),Z7366,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4612,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1566,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1566,Z1566⟩,⟨Z2321,Z6542,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7503,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R Z3311 u126 126) 128),Z7569,(R u65 Z25 65)⟩,⟨Z890,(R (R Z4702 u62 62) u126 126),Z890,Z890⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5665 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u78 Z2378 78),Z6618,(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨Z251,Z3563,Z7804,Z251⟩,⟨Z1076,(R Z5026 u15 15),Z1076,Z1076⟩,⟨Z1871,(R (R Z5833 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6875,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z478 78),Z3763,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1213 96),Z5207,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z7124,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4248 u62 62) u126 126),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1420 u32 32),Z5402,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2225,(R Z6337 u16 16),Z2225,Z2225⟩,⟨(R u121 Z2945 121),(R Z7424 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3372,Z7634,(R u68 (R u65 Z65 65) 68)⟩,⟨Z928,(R Z4904 u15 15),Z928,Z928⟩,⟨Z1706,(R (R Z5700 u62 62) u126 126),Z1706,Z1706⟩,⟨(R u103 Z2438 103),Z6678,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u103 Z316 103),Z3602,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1119,(R (R (R Z5049 u15 15) u62 62) u126 126),Z1119,Z1119⟩,⟨Z1928,(R (R Z5862 u62 62) u126 126),Z1928,Z1928⟩,⟨(R Z2661 u116 116),(R Z6939 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z546,Z3828,Z546,Z546⟩,⟨(R u121 Z1271 121),Z5257,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2066 103),Z6198,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2810 53),(R Z7197 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1471,(R Z5427 u91 91),Z1471,Z1471⟩,⟨Z2249,Z6414,Z2249,Z2249⟩,⟨(R u57 Z3010 57),(R Z7447 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3418,Z7691,(R u68 Z162 68)⟩,⟨(R u4 Z978 4),(R (R Z4937 u15 15) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1773,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1773,Z1773⟩,⟨(R Z2475 u64 64),(R Z6782 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3674,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1153,Z5083,Z1153,Z1153⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨(R u52 Z2684 52),Z7018,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z595,Z3863,Z595,Z595⟩,⟨Z1316,(R (R Z5301 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6273,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u52 Z2866 52),Z7260,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z754,(R Z4573 u106 106),Z754,Z754⟩,⟨(R u96 Z1527 96),(R (R (R Z5486 u62 62) u91 91) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2294 u106 106),Z6473,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u52 Z3066 52),(R Z7469 u16 16),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3498,Z7744,(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R Z4975 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),Z5796,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2494 128),Z6814,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3726,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1179,Z5162,Z1179,Z1179⟩,⟨(R u103 Z2011 103),(R Z6042 u16 16),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2737 117),Z7083,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4113 u15 15) u62 62) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1346,Z5358,Z1346,Z1346⟩,⟨Z2193,(R Z6314 u16 16),Z2193,Z2193⟩,⟨(R u57 Z2929 57),(R Z7400 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z833,(R (R Z4642 u62 62) u126 126),Z833,Z833⟩,⟨(R u96 Z1581 96),(R Z5545 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2326,Z6550,Z2326,Z2326⟩,⟨Z3211,Z7512,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3237,Z7518,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4658,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1589 96),(R (R Z5557 u62 62) u126 126),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2342,Z6581,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z208 65),Z3527,Z7763,(R u65 Z208 65)⟩,⟨(R u53 Z1043 53),(R Z4999 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5809 u62 62) u126 126),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u128 Z2499 128),Z6826,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3737,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,(R (R Z5176 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2018 103),Z6062,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2742 117),Z7091,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,⟨Z1363,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1363,Z1363⟩,⟨Z2206,(R Z6322 u16 16),Z2206,Z2206⟩,⟨(R u121 Z2934 121),(R Z7407 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7588,(R u65 Z31 65)⟩,⟨Z901,(R (R Z4715 u62 62) u126 126),Z901,Z901⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5675,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2402,Z6642,Z2402,Z2402⟩⟩,⟨⟨(R u78 Z268 78),Z3577,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1098,(R Z5032 u15 15),Z1098,Z1098⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5841 u62 62) u126 126),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2585,Z6910,Z2585,Z2585⟩⟩,⟨⟨(R Z515 u15 15),Z3787,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1223 96),(R Z5215 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2050,Z6146,Z2050,Z2050⟩,⟨(R u53 Z2763 53),Z7133,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z693 78),Z4292,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1436,Z5407,Z1436,Z1436⟩,⟨Z2235,Z6353,Z2235,Z2235⟩,⟨(R u57 Z2954 57),(R Z7430 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3380,Z7649,(R u4 (R u1 Z92 1) 4)⟩,⟨Z944,(R Z4920 u15 15),Z944,Z944⟩,⟨Z1738,(R Z5754 u106 106),Z1738,Z1738⟩,⟨Z2443,Z6721,Z2443,Z2443⟩⟩,⟨⟨(R u103 Z327 103),Z3621,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1126,(R Z5055 u15 15),Z1126,Z1126⟩,⟨Z1942,(R (R Z5871 u62 62) u126 126),Z1942,Z1942⟩,⟨(R u52 Z2668 52),Z6949,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u4 Z561 4),Z3835,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1289,Z5277,Z1289,Z1289⟩,⟨Z2082,Z6213,Z2082,Z2082⟩,⟨(R u117 Z2834 117),Z7220,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z742,(R (R Z4413 u62 62) u126 126),Z742,Z742⟩,⟨Z1487,(R Z5453 u91 91),Z1487,Z1487⟩,⟨Z2266,Z6431,Z2266,Z2266⟩,⟨(R u57 Z3015 57),(R Z7454 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3427,Z7707,(R u68 Z167 68)⟩,⟨(R u4 Z987 4),(R Z4951 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1791 u39 39),(R Z5779 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2481,(R Z6788 u16 16),Z2481,Z2481⟩⟩,⟨⟨(R u68 Z378 68),Z3691,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1160,(R Z5101 u91 91),Z1160,Z1160⟩,⟨Z1972,Z5998,Z1972,Z1972⟩,⟨(R u53 Z2724 53),Z7049,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3881,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1325,Z5311,Z1325,Z1325⟩,⟨Z2145,(R Z6298 u16 16),Z2145,Z2145⟩,⟨(R u128 Z2899 128),(R Z7295 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1534 78),(R Z5500 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2306,Z6502,Z2306,Z2306⟩,⟨(R u128 Z3085 128),(R Z7476 u16 16),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u96 Z3297 96) 128),Z7528,(R u1 Z15 1)⟩,⟨Z873,(R (R Z4668 u62 62) u126 126),Z873,Z873⟩,⟨(R Z1605 u91 91),(R (R Z5575 u62 62) u126 126),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2347,Z6589,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z218 65),Z3540,Z7778,(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),(R (R Z5018 u15 15) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R (R Z5816 u62 62) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6835,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z450,Z3750,Z450,Z450⟩,⟨(R Z1203 u32 32),(R (R Z5188 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2023 103),Z6082,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2747 117),Z7109,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4182 u62 62) u126 126),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1397,Z5384,Z1397,Z1397⟩,⟨Z2214,(R Z6328 u16 16),Z2214,Z2214⟩,⟨(R u121 Z2938 121),(R Z7414 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3341,Z7601,(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,(R (R Z4723 u62 62) u126 126),Z911,Z911⟩,⟨(R u1 Z1663 1),(R (R Z5691 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6658,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩⟩,⟨⟨Z281,Z3591,Z281,Z281⟩,⟨Z1103,(R (R (R Z5040 u15 15) u62 62) u126 126),Z1103,Z1103⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5848 u62 62) u126 126),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2610 u116 116),Z6923,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z526,Z3801,Z526,Z526⟩,⟨Z1235,(R Z5221 u91 91),Z1235,Z1235⟩,⟨Z2056,Z6160,Z2056,Z2056⟩,⟨(R u117 Z2785 117),Z7164,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4308 u62 62) u126 126),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1447,Z5412,Z1447,Z1447⟩,⟨Z2239,Z6365,Z2239,Z2239⟩,⟨(R u121 Z2976 121),(R Z7438 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3386,Z7657,(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R Z4925 u15 15),Z966,Z966⟩,⟨Z1750,(R Z5758 u106 106),Z1750,Z1750⟩,⟨(R u103 Z2447 103),Z6738,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u4 Z340 4),Z3642,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,(R (R Z5071 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u52 Z2674 52),Z6972,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u68 Z580 68),Z3841,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1301,(R (R Z5283 u62 62) u126 126),Z1301,Z1301⟩,⟨(R u57 Z2091 57),Z6222,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7234,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z746,Z4488,Z746,Z746⟩,⟨Z1497,(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),Z1497,Z1497⟩,⟨Z2276,Z6457,Z2276,Z2276⟩,⟨(R u121 Z3036 121),(R Z7458 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3445,Z7724,(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),(R (R Z4960 u15 15) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1799,Z1799⟩,⟨(R u128 Z2486 128),Z6795,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3710,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1166,(R Z5128 u106 106),Z1166,Z1166⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨(R u53 Z2728 53),(R Z7072 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z627 78),Z3885,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1336,(R Z5326 u91 91),Z1336,Z1336⟩,⟨Z2154,(R Z6304 u16 16),Z2154,Z2154⟩,⟨(R u57 Z2916 57),Z7320,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u96 Z794 96),Z4600,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u78 Z1543 78),(R Z5505 u91 91),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2318,Z6520,Z2318,Z2318⟩,⟨(R Z3102 u116 116),Z7491,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u96 Z3308 96) 128),Z7558,(R u65 Z20 65)⟩,⟨Z887,(R (R Z4687 u62 62) u126 126),Z887,Z887⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5585,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2353,Z6610,Z2353,Z2353⟩⟩,⟨⟨Z244,Z3546,Z7788,Z244⟩,⟨(R u117 Z1067 117),(R Z5022 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R (R Z5826 u62 62) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6850,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z466 u14 14),Z3759,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1208 u32 32),Z5194,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2027 103),(R Z6112 u16 16),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2751 117),Z7120,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4224,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1410,(R (R Z5395 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2221,(R Z6333 u16 16),Z2221,Z2221⟩,⟨(R u121 Z2942 121),(R Z7419 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3355,Z7624,(R u68 (R u65 Z62 65) 68)⟩,⟨Z916,(R (R Z4730 u62 62) u126 126),Z916,Z916⟩,⟨(R u65 Z1694 65),(R (R Z5696 u62 62) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2432 103),Z6673,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3596,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1114,(R (R (R Z5045 u15 15) u62 62) u126 126),Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R (R Z5855 u62 62) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u52 Z2623 52),(R Z6935 u16 16),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z543 u91 91),Z3823,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u57 Z1254 57),Z5232,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2060 103),Z6182,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2806,(R Z7191 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1459,(R Z5419 u91 91),Z1459,Z1459⟩,⟨Z2243,Z6386,Z2243,Z2243⟩,⟨(R u57 Z3001 57),(R Z7444 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3413,Z7682,(R u4 Z158 4)⟩,⟨Z970,(R Z4934 u15 15),Z970,Z970⟩,⟨(R Z1763 u106 106),(R (R (R Z5766 u62 62) u106 106) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2456,(R Z6779 u16 16),Z2456,Z2456⟩⟩,⟨⟨(R u4 Z353 4),Z3649,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1150,Z5079,Z1150,Z1150⟩,⟨Z1963,(R Z5970 u16 16),Z1963,Z1963⟩,⟨(R u52 Z2679 52),Z6992,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u68 Z587 68),Z3860,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1311,Z5293,Z1311,Z1311⟩,⟨(R u57 Z2102 57),Z6262,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7248,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z751,(R Z4556 u106 106),Z751,Z751⟩,⟨Z1505,(R Z5478 u91 91),Z1505,Z1505⟩,⟨(R Z2291 u106 106),Z6466,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R Z7464 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3491,Z7737,(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R (R Z4965 u15 15) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1808 103),Z5789,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2491,Z6801,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z405 1),Z3718,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1176,(R Z5154 u106 106),Z1176,Z1176⟩,⟨(R u103 Z2008 103),Z6030,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2733 53),(R Z7077 u16 16),(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4088 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1340,(R (R Z5338 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2161,(R Z6310 u16 16),Z2161,Z2161⟩,⟨(R u57 Z2926 57),Z7392,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4614 u62 62) u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1568,(R (R Z5530 u62 62) u126 126),Z1568,Z1568⟩,⟨Z2322,Z6546,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7507,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,Z7574,(R u65 Z26 65)⟩,⟨Z894,(R (R Z4703 u62 62) u126 126),Z894,Z894⟩,⟨(R u96 Z1646 96),(R Z5666 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u78 Z2383 78),Z6630,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R Z254 u14 14),Z3566,Z7809,(R Z254 u14 14)⟩,⟨Z1087,(R (R (R Z5027 u15 15) u62 62) u126 126),Z1087,Z1087⟩,⟨(R u53 Z1879 53),(R (R Z5835 u62 62) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2560,Z6878,Z2560,Z2560⟩⟩,⟨⟨(R Z490 u106 106),Z3775,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1216 96),(R Z5208 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2044,Z6126,Z2044,Z2044⟩,⟨(R u53 Z2756 53),Z7128,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4256 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1431 96),Z5403,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2228,(R Z6338 u16 16),Z2228,Z2228⟩,⟨Z2946,(R Z7425 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,Z3373,Z7637,Z88⟩,⟨Z935,(R (R Z4906 u15 15) u91 91),Z935,Z935⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨Z2439,Z6680,Z2439,Z2439⟩⟩,⟨⟨(R u103 Z317 103),Z3603,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1121,(R Z5050 u15 15),Z1121,Z1121⟩,⟨Z1931,(R (R Z5864 u62 62) u126 126),Z1931,Z1931⟩,⟨(R Z2662 u116 116),(R Z6940 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u4 Z548 4),Z3829,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),(R Z5268 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z6202,Z2067,Z2067⟩,⟨(R u53 Z2817 53),(R Z7198 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z732,(R Z4366 u91 91),Z732,Z732⟩,⟨Z1472,(R Z5428 u91 91),Z1472,Z1472⟩,⟨Z2253,Z6418,Z2253,Z2253⟩,⟨(R u57 Z3011 57),(R Z7448 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3420,Z7692,(R u68 Z163 68)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4938 u15 15),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1787 u39 39),(R Z5773 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6783 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z3675,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1154,(R (R Z5086 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R u52 Z2690 52),Z7023,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨Z1317,Z5303,Z1317,Z1317⟩,⟨(R u121 Z2126 121),Z6278,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z2878 52),Z7261,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z755,(R Z4575 u106 106),Z755,Z755⟩,⟨(R u96 Z1528 96),(R (R (R Z5492 u62 62) u91 91) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2295,Z6474,Z2295,Z2295⟩,⟨(R u52 Z3067 52),(R Z7470 u16 16),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3501,Z7745,(R u1 Z193 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4977 u15 15) u62 62) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R (R Z5800 u62 62) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2495,Z6819,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z422 65),Z3729,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1180,(R (R Z5163 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u103 Z2012 103),(R Z6044 u16 16),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2738 117),Z7084,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z637,(R (R (R Z4114 u15 15) u62 62) u126 126),Z637,Z637⟩,⟨Z1347,(R (R Z5361 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2194,(R Z6316 u16 16),Z2194,Z2194⟩,⟨(R u121 Z2930 121),(R Z7401 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4644 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1582 96),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2328,Z6554,Z2328,Z2328⟩,⟨(R Z3232 u64 64),Z7513,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3247 128),Z7522,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4665 u62 62) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1593,(R (R Z5564 u62 62) u126 126),Z1593,Z1593⟩,⟨Z2344,Z6585,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z212 65),Z3530,Z7769,(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5000 u15 15) u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R (R Z5812 u62 62) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2500 128),Z6829,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3738,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1189,(R (R Z5181 u62 62) u126 126),Z1189,Z1189⟩,⟨(R u103 Z2020 103),Z6070,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2743 117),Z7097,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z651,Z4172,Z651,Z651⟩,⟨Z1364,(R Z5381 u106 106),Z1364,Z1364⟩,⟨Z2207,(R Z6324 u16 16),Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R Z7408 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,Z7592,(R u65 Z32 65)⟩,⟨Z903,(R (R Z4716 u62 62) u126 126),Z903,Z903⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5677,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2404,Z6653,Z2404,Z2404⟩⟩,⟨⟨(R u78 Z269 78),Z3585,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1099,(R Z5033 u15 15),Z1099,Z1099⟩,⟨(R u117 Z1903 117),Z5842,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2607 u116 116),Z6913,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z517,Z3789,Z517,Z517⟩,⟨(R u96 Z1226 96),(R Z5218 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2052 u39 39),Z6150,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2780 117),Z7140,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z694 78),Z4296,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1438 96),Z5408,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2236,Z6354,Z2236,Z2236⟩,⟨(R u57 Z2955 57),(R Z7431 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3382,Z7654,(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,(R Z4921 u15 15),Z950,Z950⟩,⟨Z1739,(R Z5755 u106 106),Z1739,Z1739⟩,⟨(R u103 Z2444 103),(R Z6733 u16 16),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z328,Z3627,Z328,Z328⟩,⟨Z1127,(R (R (R Z5056 u15 15) u62 62) u126 126),Z1127,Z1127⟩,⟨Z1945,(R (R Z5872 u62 62) u126 126),Z1945,Z1945⟩,⟨(R u52 Z2671 52),Z6955,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u4 Z566 4),Z3837,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1294,Z5278,Z1294,Z1294⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7221,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z743,(R (R Z4414 u62 62) u126 126),Z743,Z743⟩,⟨Z1490,(R (R Z5466 u91 91) u106 106),Z1490,Z1490⟩,⟨Z2267,Z6434,Z2267,Z2267⟩,⟨(R u121 Z3026 121),(R Z7455 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3428,Z7708,(R u68 Z168 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z4952 u15 15) u91 91),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u103 Z1792 103),(R Z5780 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u128 Z2483 128),(R Z6789 u16 16),(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u68 Z379 68),Z3696,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1161,Z5111,Z1161,Z1161⟩,⟨Z1973,Z6002,Z1973,Z1973⟩,⟨(R u53 Z2725 53),(R Z7068 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3882,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1328,(R (R Z5312 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2147,(R Z6300 u16 16),Z2147,Z2147⟩,⟨(R u128 Z2900 128),(R Z7301 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1537 96),(R (R (R Z5501 u62 62) u91 91) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨(R u128 Z3090 128),(R Z7479 u16 16),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u96 Z3299 96) 128),Z7534,(R u1 Z16 1)⟩,⟨Z879,Z4680,Z879,Z879⟩,⟨(R u96 Z1635 96),(R (R Z5579 u62 62) u126 126),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2348,Z6592,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z219 65),Z3542,Z7783,(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5019 u15 15) u62 62) u106 106) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),Z5817,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6839,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z456,Z3753,Z456,Z456⟩,⟨Z1205,(R (R Z5190 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u103 Z2024 103),Z6086,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2748 117),Z7114,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4183 u62 62) u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1398,(R (R Z5388 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2216,(R Z6329 u16 16),Z2216,Z2216⟩,⟨(R u121 Z2939 121),(R Z7416 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3351,Z7618,(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,(R (R Z4724 u62 62) u126 126),Z913,Z913⟩,⟨Z1680,Z5693,Z1680,Z1680⟩,⟨Z2428,Z6660,Z2428,Z2428⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3593,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1105,(R Z5041 u15 15),Z1105,Z1105⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5850 u62 62) u126 126),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2611,(R Z6932 u16 16),Z2611,Z2611⟩⟩,⟨⟨Z532,Z3803,Z532,Z532⟩,⟨(R u57 Z1239 57),(R Z5225 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2057 103),(R Z6174 u16 16),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2786 117),Z7179,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z698 78),Z4310,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1450,(R (R Z5413 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2240,Z6370,Z2240,Z2240⟩,⟨(R u121 Z2981 121),(R Z7439 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3388,Z7662,(R u4 Z152 4)⟩,⟨(R Z967 u91 91),(R (R Z4927 u15 15) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1760 u106 106),(R (R (R Z5759 u62 62) u106 106) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2450,(R Z6749 u16 16),Z2450,Z2450⟩⟩,⟨⟨(R u4 Z341 4),Z3644,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,Z5072,Z1135,Z1135⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨(R u52 Z2675 52),Z6976,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u68 Z581 68),Z3854,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1302,Z5284,Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z6234 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z7238,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z747,(R (R Z4505 u62 62) u126 126),Z747,Z747⟩,⟨Z1498,(R (R Z5472 u91 91) u106 106),Z1498,Z1498⟩,⟨Z2278,Z6460,Z2278,Z2278⟩,⟨(R u121 Z3037 121),(R Z7461 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3446,Z7727,(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),(R (R Z4961 u15 15) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1802 103),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2487,Z6796,Z2487,Z2487⟩⟩,⟨⟨(R u1 Z392 1),Z3712,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1167,Z5129,Z1167,Z1167⟩,⟨(R u103 Z2004 103),Z6014,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2729 53),(R Z7073 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3886,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1337,Z5331,Z1337,Z1337⟩,⟨Z2157,(R Z6305 u16 16),Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z7323,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4602,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1553,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1553,Z1553⟩,⟨Z2319,Z6524,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7501,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u96 Z3309 96) 128),Z7567,(R u65 Z21 65)⟩,⟨Z888,Z4696,Z888,Z888⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5586 u62 62) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2359,Z6614,Z2359,Z2359⟩⟩,⟨⟨(R Z249 u14 14),Z3547,Z7791,(R Z249 u14 14)⟩,⟨(R u117 Z1069 117),(R Z5023 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),Z5827,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6857,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z467 78),Z3760,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 Z1210 96),Z5199,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2028 103),Z6114,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2752 117),Z7122,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4245 u62 62) u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1415 u32 32),Z5396,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2222,(R Z6334 u16 16),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z7420 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3357,Z7627,(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R (R Z4731 u62 62) u126 126),Z917,Z917⟩,⟨(R u65 Z1700 65),Z5698,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,Z6674,Z2434,Z2434⟩⟩,⟨⟨Z310,Z3598,Z310,Z310⟩,⟨Z1115,(R Z5046 u15 15),Z1115,Z1115⟩,⟨Z1924,(R (R Z5858 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2639,(R Z6936 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R Z544 u91 91),Z3826,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z5233 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2062 103),Z6186,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2807 53),(R Z7193 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1469,(R Z5423 u91 91),Z1469,Z1469⟩,⟨Z2245,Z6402,Z2245,Z2245⟩,⟨(R u57 Z3002 57),(R Z7445 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3415,Z7688,(R u68 Z160 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4935 u15 15) u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),(R Z5768 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2459,(R Z6780 u16 16),Z2459,Z2459⟩⟩,⟨⟨(R u68 Z361 68),Z3651,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1151,Z5080,Z1151,Z1151⟩,⟨Z1964,(R Z5972 u16 16),Z1964,Z1964⟩,⟨(R u52 Z2681 52),Z7005,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u68 Z590 68),Z3861,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1312,(R (R Z5296 u62 62) u126 126),Z1312,Z1312⟩,⟨(R u121 Z2121 121),Z6270,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z7252,Z2859,Z2859⟩⟩,⟨⟨Z752,(R Z4564 u106 106),Z752,Z752⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5479 u62 62) u91 91) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2292 u106 106),Z6470,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u52 Z3060 52),(R Z7465 u16 16),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3493,Z7738,(R u1 Z180 1)⟩,⟨(R Z1018 u116 116),(R Z4970 u15 15),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1815,Z5790,Z1815,Z1815⟩,⟨(R u128 Z2492 128),Z6803,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R (R (R Z5155 u62 62) u106 106) u126 126),Z1177,Z1177⟩,⟨(R u103 Z2009 103),Z6034,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2735 53),(R Z7078 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4092 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1342,Z5339,Z1342,Z1342⟩,⟨Z2162,(R Z6312 u16 16),Z2162,Z2162⟩,⟨(R u57 Z2927 57),(R Z7398 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z811,(R (R Z4616 u62 62) u126 126),Z811,Z811⟩,⟨Z1571,Z5531,Z1571,Z1571⟩,⟨Z2323,Z6548,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7508,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,Z7578,(R u65 Z28 65)⟩,⟨Z895,(R (R Z4704 u62 62) u126 126),Z895,Z895⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5667 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u78 Z2389 78),Z6634,(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R u78 Z262 78),Z3568,Z7824,(R u78 Z262 78)⟩,⟨Z1088,(R Z5028 u15 15),Z1088,Z1088⟩,⟨(R u53 Z1881 53),(R (R Z5837 u62 62) u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u52 Z2573 52),(R Z6886 u16 16),(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z493,Z3778,Z493,Z493⟩,⟨(R u96 Z1217 96),(R Z5210 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2045,Z6130,Z2045,Z2045⟩,⟨(R u53 Z2757 53),Z7129,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4276 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 Z1432 96),Z5404,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2232,(R Z6340 u16 16),Z2232,Z2232⟩,⟨(R u57 Z2948 57),(R Z7426 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3375,Z7639,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R Z4909 u15 15),Z938,Z938⟩,⟨Z1729,(R (R Z5703 u62 62) u126 126),Z1729,Z1729⟩,⟨Z2440,Z6692,Z2440,Z2440⟩⟩,⟨⟨Z321,Z3611,Z321,Z321⟩,⟨Z1123,(R (R (R Z5052 u15 15) u62 62) u126 126),Z1123,Z1123⟩,⟨Z1935,(R (R Z5866 u62 62) u126 126),Z1935,Z1935⟩,⟨(R Z2663 u116 116),(R Z6941 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u4 Z554 4),Z3830,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1280 121),(R Z5274 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2068,Z6206,Z2068,Z2068⟩,⟨(R u53 Z2819 53),(R Z7199 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z733,Z4385,Z733,Z733⟩,⟨Z1473,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1473,Z1473⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨(R u57 Z3012 57),(R Z7449 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3422,Z7693,(R u68 Z164 68)⟩,⟨(R u4 Z982 4),(R (R Z4942 u15 15) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1788 u39 39),(R Z5774 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6784 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3677,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1155,(R Z5088 u91 91),Z1155,Z1155⟩,⟨Z1969,Z5985,Z1969,Z1969⟩,⟨(R u52 Z2691 52),Z7027,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1319,(R (R Z5305 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z6284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z7279,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z756,(R Z4579 u106 106),Z756,Z756⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5493 u91 91),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2299,Z6478,Z2299,Z2299⟩,⟨(R u52 Z3072 52),(R Z7471 u16 16),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3503,Z7755,(R u65 Z202 65)⟩,⟨(R u53 Z1033 53),(R Z4978 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1827 4),Z5802,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2496 128),Z6820,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3732,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1181,Z5164,Z1181,Z1181⟩,⟨(R u103 Z2013 103),Z6046,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2739 117),Z7086,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z639,(R (R (R Z4116 u15 15) u62 62) u126 126),Z639,Z639⟩,⟨Z1348,(R Z5375 u106 106),Z1348,Z1348⟩,⟨Z2195,(R Z6317 u16 16),Z2195,Z2195⟩,⟨(R u121 Z2931 121),(R Z7402 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4646,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1583 96),(R Z5550 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2330,Z6560,Z2330,Z2330⟩,⟨(R Z3233 u64 64),Z7514,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3263,Z7525,(R u1 Z13 1)⟩,⟨Z859,(R (R Z4666 u62 62) u126 126),Z859,Z859⟩,⟨Z1594,(R (R Z5570 u62 62) u126 126),Z1594,Z1594⟩,⟨Z2345,Z6586,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z213 65),Z3531,Z7771,(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R (R Z5012 u15 15) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z5814 u62 62) u126 126),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2502,Z6831,Z2502,Z2502⟩⟩,⟨⟨Z436,Z3739,Z436,Z436⟩,⟨Z1192,Z5183,Z1192,Z1192⟩,⟨(R u103 Z2021 103),Z6074,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2744 117),Z7107,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4175,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1367,Z5382,Z1367,Z1367⟩,⟨Z2210,(R Z6325 u16 16),Z2210,Z2210⟩,⟨(R u121 Z2936 121),(R Z7411 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,Z7599,(R u65 Z33 65)⟩,⟨Z905,(R (R Z4721 u62 62) u126 126),Z905,Z905⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5678 u62 62) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2407,Z6654,Z2407,Z2407⟩⟩,⟨⟨(R u78 Z274 78),Z3586,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1100,(R (R (R Z5034 u15 15) u62 62) u126 126),Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z5843,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2608 u116 116),Z6919,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z518 u15 15),Z3793,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1228 96),(R Z5219 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2053 u39 39),Z6154,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2782 117),Z7141,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4305 u62 62) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1439 96),Z5409,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2237,Z6358,Z2237,Z2237⟩,⟨(R u57 Z2956 57),(R Z7434 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3384,Z7655,(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,(R (R Z4922 u15 15) u91 91),Z956,Z956⟩,⟨Z1741,(R Z5756 u106 106),Z1741,Z1741⟩,⟨(R u103 Z2445 103),Z6736,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨Z334,Z3633,Z334,Z334⟩,⟨Z1128,(R Z5058 u91 91),Z1128,Z1128⟩,⟨Z1948,Z5934,Z1948,Z1948⟩,⟨(R u52 Z2672 52),Z6961,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u68 Z574 68),Z3839,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1299,Z5281,Z1299,Z1299⟩,⟨(R u57 Z2086 57),Z6218,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2836 117),Z7223,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z744,(R (R Z4416 u62 62) u126 126),Z744,Z744⟩,⟨Z1495,(R (R Z5467 u91 91) u106 106),Z1495,Z1495⟩,⟨Z2268,Z6450,Z2268,Z2268⟩,⟨(R u121 Z3027 121),(R Z7456 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3430,Z7719,(R u68 Z169 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z4954 u15 15) u91 91),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u103 Z1796 103),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2484,(R Z6790 u16 16),Z2484,Z2484⟩⟩,⟨⟨Z384,Z3707,Z384,Z384⟩,⟨Z1163,(R (R Z5113 u62 62) u126 126),Z1163,Z1163⟩,⟨Z1974,Z6006,Z1974,Z1974⟩,⟨(R u53 Z2726 53),(R Z7070 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3883,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1330,(R Z5319 u91 91),Z1330,Z1330⟩,⟨Z2149,(R Z6301 u16 16),Z2149,Z2149⟩,⟨(R u128 Z2905 128),(R Z7302 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z788 78),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5502 u91 91),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2313,Z6513,Z2313,Z2313⟩,⟨(R u128 Z3091 128),(R Z7480 u16 16),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u96 Z3300 96) 128),Z7535,(R u1 Z17 1)⟩,⟨Z882,(R (R Z4685 u62 62) u126 126),Z882,Z882⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5582 u62 62) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2349,Z6602,Z2349,Z2349⟩⟩,⟨⟨Z225,Z3543,Z7784,Z225⟩,⟨(R u117 Z1064 117),(R (R Z5020 u15 15) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R (R Z5821 u62 62) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6843,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z3756,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1206 u32 32),(R (R Z5192 u62 62) u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2025 103),Z6102,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2749 117),Z7118,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4184 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1403,Z5389,Z1403,Z1403⟩,⟨Z2219,(R Z6330 u16 16),Z2219,Z2219⟩,⟨(R u121 Z2940 121),(R Z7417 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3352,Z7619,(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,Z4726,Z914,Z914⟩,⟨(R u65 Z1689 65),Z5694,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2429 103),Z6662,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R Z304 u39 39),Z3594,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1108,(R Z5042 u15 15),Z1108,Z1108⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5851,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2613,(R Z6933 u16 16),Z2613,Z2613⟩⟩,⟨⟨(R Z540 u91 91),Z3805,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1242 57),Z5228,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2058 103),(R Z6176 u16 16),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2789 117),(R Z7189 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4336 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1453,(R (R Z5415 u62 62) u126 126),Z1453,Z1453⟩,⟨Z2241,Z6374,Z2241,Z2241⟩,⟨Z2999,(R Z7440 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3390,Z7674,(R u4 Z153 4)⟩,⟨(R Z968 u91 91),(R Z4932 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1761,(R Z5760 u106 106),Z1761,Z1761⟩,⟨Z2454,Z6750,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z346 4),Z3645,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1137,Z5076,Z1137,Z1137⟩,⟨Z1961,Z5966,Z1961,Z1961⟩,⟨(R u52 Z2677 52),Z6978,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z583 68),Z3858,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1305,(R (R Z5290 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u57 Z2099 57),(R Z6236 u16 16),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7242,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z748,(R (R Z4506 u62 62) u126 126),Z748,Z748⟩,⟨Z1499,(R Z5476 u91 91),Z1499,Z1499⟩,⟨(R Z2289 u106 106),Z6461,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3039 121),(R Z7462 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3479,Z7733,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R (R Z4962 u15 15) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1803 103),(R Z5787 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u128 Z2488 128),Z6798,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u1 Z395 1),Z3713,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1169,(R (R Z5136 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u103 Z2005 103),Z6018,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2731 53),(R Z7074 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4058 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1338,Z5332,Z1338,Z1338⟩,⟨Z2159,(R Z6306 u16 16),Z2159,Z2159⟩,⟨(R u57 Z2920 57),Z7334,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4604,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1564,(R Z5507 u91 91),Z1564,Z1564⟩,⟨Z2320,Z6538,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7502,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u96 Z3310 96) 128),Z7568,(R u65 Z24 65)⟩,⟨Z889,(R (R Z4701 u62 62) u126 126),Z889,Z889⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5663 u106 106),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2376,Z6616,Z2376,Z2376⟩⟩,⟨⟨(R Z250 u14 14),Z3550,Z7803,(R Z250 u14 14)⟩,⟨Z1070,(R Z5025 u15 15),Z1070,Z1070⟩,⟨(R Z1865 u116 116),(R (R Z5830 u62 62) u126 126),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6865,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),Z3762,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1212,(R (R Z5206 u62 62) u126 126),Z1212,Z1212⟩,⟨(R u103 Z2029 103),Z6118,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2753,Z7123,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4246 u62 62) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1419 u32 32),(R (R Z5401 u62 62) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2224,(R Z6336 u16 16),Z2224,Z2224⟩,⟨(R u121 Z2944 121),(R Z7423 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3359,Z7633,(R u68 (R u65 Z64 65) 68)⟩,⟨Z922,(R (R Z4732 u62 62) u126 126),Z922,Z922⟩,⟨(R u65 Z1703 65),Z5699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u103 Z2436 103),Z6676,(R u103 Z2436 103),(R u103 Z2436 103)⟩⟩,⟨⟨Z315,Z3601,Z315,Z315⟩,⟨Z1118,(R Z5048 u15 15),Z1118,Z1118⟩,⟨Z1926,(R (R Z5860 u62 62) u126 126),Z1926,Z1926⟩,⟨(R Z2660 u116 116),(R Z6937 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z545 u91 91),Z3827,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1270 121),(R (R Z5256 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2064 103),Z6194,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2808 53),(R Z7196 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1470,(R Z5424 u91 91),Z1470,Z1470⟩,⟨Z2248,Z6406,Z2248,Z2248⟩,⟨(R u57 Z3003 57),(R Z7446 u16 16),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3417,Z7689,(R u68 Z161 68)⟩,⟨(R u4 Z976 4),(R Z4936 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5769 u106 106),Z1765,Z1765⟩,⟨Z2465,(R Z6781 u16 16),Z2465,Z2465⟩⟩,⟨⟨(R u68 Z365 68),Z3671,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1152,Z5082,Z1152,Z1152⟩,⟨Z1965,Z5974,Z1965,Z1965⟩,⟨(R u52 Z2683 52),Z7012,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u68 Z592 68),Z3862,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1313,Z5297,Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z6272,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u52 Z2865 52),Z7259,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z753,(R Z4568 u106 106),Z753,Z753⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5480 u91 91),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2293,Z6472,Z2293,Z2293⟩,⟨(R u52 Z3061 52),(R Z7468 u16 16),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3495,Z7743,(R u1 Z181 1)⟩,⟨Z1023,(R Z4972 u15 15),Z1023,Z1023⟩,⟨Z1818,(R (R Z5794 u62 62) u126 126),Z1818,Z1818⟩,⟨Z2493,Z6813,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z418 65),Z3725,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1178,Z5157,Z1178,Z1178⟩,⟨(R u103 Z2010 103),(R Z6041 u16 16),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2736 53),(R Z7079 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4108 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1344,Z5357,Z1344,Z1344⟩,⟨Z2189,(R Z6313 u16 16),Z2189,Z2189⟩,⟨(R u57 Z2928 57),(R Z7399 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4618,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5544 u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2325,Z6549,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7509,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3321,Z7582,(R u65 Z29 65)⟩,⟨Z897,(R (R Z4713 u62 62) u126 126),Z897,Z897⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5669 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6638,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z263 78),Z3574,Z7833,(R u78 Z263 78)⟩,⟨Z1090,(R Z5029 u15 15),Z1090,Z1090⟩,⟨(R u53 Z1888 53),Z5838,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u52 Z2574 52),Z6897,(R u52 Z2574 52),(R u52 Z2574 52)⟩⟩,⟨⟨Z503,Z3780,Z503,Z503⟩,⟨(R u96 Z1219 96),(R (R Z5212 u91 91) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2046,Z6138,Z2046,Z2046⟩,⟨(R u53 Z2759 53),Z7131,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4277,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1433 96),Z5405,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,⟨(R u57 Z2949 57),(R Z7428 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3376,Z7643,(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,(R (R Z4911 u15 15) u106 106),Z940,Z940⟩,⟨Z1734,(R (R Z5705 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u103 Z2441 103),(R Z6716 u16 16),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u103 Z322 103),Z3613,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1124,(R Z5053 u15 15),Z1124,Z1124⟩,⟨Z1937,(R (R Z5868 u62 62) u126 126),Z1937,Z1937⟩,⟨Z2665,(R Z6942 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z555 4),Z3831,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5275 u62 62) u106 106) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2071,Z6210,Z2071,Z2071⟩,⟨(R u53 Z2821 53),Z7205,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z736,Z4388,Z736,Z736⟩,⟨Z1479,(R Z5430 u91 91),Z1479,Z1479⟩,⟨Z2258,Z6429,Z2258,Z2258⟩,⟨(R u57 Z3013 57),(R Z7450 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3424,Z7699,(R u68 Z165 68)⟩,⟨(R u4 Z984 4),(R Z4948 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,(R Z5776 u106 106),Z1789,Z1789⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6786 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3689,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1156,(R Z5097 u91 91),Z1156,Z1156⟩,⟨Z1970,Z5986,Z1970,Z1970⟩,⟨(R u52 Z2692 52),Z7031,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨Z619,Z3875,Z619,Z619⟩,⟨Z1320,(R (R Z5308 u62 62) u126 126),Z1320,Z1320⟩,⟨(R Z2131 u106 106),(R Z6293 u16 16),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2893 128),Z7284,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z757,(R Z4580 u106 106),Z757,Z757⟩,⟨Z1531,(R Z5494 u91 91),Z1531,Z1531⟩,⟨Z2302,Z6494,Z2302,Z2302⟩,⟨(R Z3075 u64 64),(R Z7474 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3505,Z7759,(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),(R (R Z4992 u15 15) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z5805 u62 62) u126 126),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u128 Z2497 128),Z6821,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3733,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5170 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u103 Z2014 103),Z6050,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2740 117),Z7087,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z641,Z4126,Z641,Z641⟩,⟨Z1349,(R Z5376 u106 106),Z1349,Z1349⟩,⟨Z2196,(R Z6318 u16 16),Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R Z7405 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1587 96),Z5553,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2334,Z6570,Z2334,Z2334⟩,⟨(R Z3234 u64 64),Z7516,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36742 ok36742)
