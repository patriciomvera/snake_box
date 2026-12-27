import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s28171 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7516422149) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 117656200593436) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 102262903521338) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 8560172032700990390284) (lf 974947) (lf 974947))) (node (node (lf 1253521) (lf 95666572345390) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 86869874950174) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 126452293828710) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884832141374) (lf 990883187419037716) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11879456909) (lf 119855828140122) (lf 11879456909) (lf 11879456909)) (node (lf 3825639461) (lf 95661135921198) (lf 3825639461) (lf 3825639461)) (node (lf 122610245001371) (lf 1022424877887946778) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277113) (lf 999907979262738458) (lf 3277113) (lf 3277113))) (node (node (lf 50031738707979) (lf 102258474123292) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624729795) (lf 963882476215304244) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 124809469542470) (lf 909421) (lf 909421)) (node (lf 3375473) (lf 990910679236673616) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204357) (lf 963857187447488517) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 126452159528988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 954875278705459276) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 999881590177972238) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 102263507337270) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907620) (lf 1035914784170360862) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834291348) (lf 124809334849548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244301) (lf 990906277163565076) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 125353251962980) (lf 14161240211) (lf 14161240211)) (node (lf 1515689) (lf 95665967775790) (lf 1515689) (lf 1515689)) (node (lf 14967029918) (lf 1022435873675477028) (lf 14967029918) (lf 14967029918)) (node (lf 3391821) (lf 1044956070835716132) (lf 3391821) (lf 3391821))) (node (node (lf 981886983751221386) (lf 117653515976732) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840344261) (lf 116556688949300) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056431) (lf 14899970147) (lf 2056431) (lf 2056431)) (lf 3441021))) (node (node (node (lf 303109) (lf 94561624227845) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 918821190502875166) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551622) (lf 125352647884878) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023543) (lf 999900281875922958) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 9060728886) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155279) (lf 94566321913900) (lf 105015240155279) (lf 105015240155279)) (node (lf 8191327264458147414166) (lf 124809469083662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 990882088041611286) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279848181766) (lf 86865042718748) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959791645) (lf 7896161322331974303790) (lf 3959791645) (lf 3959791645)) (node (lf 130307766132933) (lf 1022425978875985968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178841) (lf 990906279042613296) (lf 3178841) (lf 3178841))) (node (node (lf 4228112399) (lf 102262098051100) (lf 4228112399) (lf 4228112399)) (node (lf 127007083520195) (lf 1035953265466703924) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693613) (lf 990873291277369356) (lf 7315693613) (lf 7315693613)) (lf 94566925828124))) (node (node (node (lf 335879) (lf 94566926499884) (lf 335879) (lf 335879)) (node (lf 12416589993) (lf 7822257243650597011486) (lf 12416589993) (lf 12416589993)) (node (lf 114912656949392) (lf 119855089713242) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007225) (lf 990874391325884436) (lf 2007225) (lf 2007225))) (node (node (lf 783713206245908614) (lf 126452763508814) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11216124826914795094032) (lf 94565516820524) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384969) (lf 1022407285433204758) (lf 14564384969) (lf 14564384969)) (node (lf 3162407) (lf 999903580947726358) (lf 3162407) (lf 3162407))) (node (node (lf 5972893717) (lf 981879282806915100) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672815) (lf 6442893364) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 1022424880303865918) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 999907981678657598) (lf 3375461) (lf 3375461))) (node (node (lf 999903581552459926) (lf 7516831772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047094345) (lf 7516979254) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 990876589812301836) (lf 8523735119) (lf 8523735119)) (lf 116557292929052)))) (node (node (node (node (lf 90119) (lf 8321728517) (lf 90119) (lf 90119)) (node (lf 12013887651) (lf 119855089664028) (lf 12013887651) (lf 12013887651)) (node (lf 14698504331) (lf 981886979791339578) (lf 14698504331) (lf 14698504331)) (node (lf 811059) (lf 990873291411587086) (lf 811059) (lf 811059))) (node (node (lf 1646745) (lf 9060335668) (lf 1646745) (lf 1646745)) (node (lf 3288703013) (lf 963857189998084126) (lf 3288703013) (lf 3288703013)) (node (lf 121510330785941) (lf 1022398488668962828) (lf 121510330785941) (lf 121510330785941)) (node (lf 3416479) (lf 7010591491709087449108) (lf 3416479) (lf 3416479))) (node (node (lf 1204243) (lf 126450683084807) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 954858784151732270) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224362949183415074970) (lf 1022435873004388378) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244349) (lf 8560036937906308562980) (lf 3244349) (lf 3244349))) (node (node (lf 85232590957989897477251082) (lf 117653515960348) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 112158642372660) (lf 55531042054213) (lf 55531042054213)) (node (lf 909411) (lf 120960238510160) (lf 909411) (lf 909411)) (node (lf 3506545) (lf 1044956073788506192) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1204359) (lf 1026907585519583262) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8456732700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 1026932873548824652) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 7010456380421731205134) (lf 1728691) (lf 1728691))) (node (node (lf 11476885643) (lf 116557158711350) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693858444) (lf 783720896652492844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104419557713788998) (lf 1022399588314824718) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211535) (lf 1044956069761974292) (lf 3211535) (lf 3211535))) (node (node (lf 83417800140907063963435012) (lf 126451354222599) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 8412553062806469427246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 1022418281623388198) (lf 827491) (lf 827491)) (node (lf 3408207) (lf 7674674288259443916838) (lf 3408207) (lf 3408207))) (node (node (lf 1946378261) (lf 126450682740764) (lf 1946378261) (lf 1946378261)) (node (lf 8412634141899923931268) (lf 117656066375732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 127558584336488) (lf 1859755) (lf 1859755)) (lf 3383707))) (node (node (node (lf 1351813) (lf 94566926106668) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 86867861471262) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 8456732750) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 999903580410855438) (lf 7986798679) (lf 7986798679))) (node (node (lf 918828891447050372) (lf 102263507779642) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 94566456148012) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 1022408384810631188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244315) (lf 7674593214670058078230) (lf 3244315) (lf 3244315))) (node (node (lf 711652314142883974) (lf 86867861291036) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389042221) (lf 1035923578652721198) (lf 8389042221) (lf 8389042221)) (node (lf 9003074085041039229124) (lf 138003474677808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359067) (lf 122060556075056) (lf 3359067) (lf 3359067))) (node (node (lf 87421577519247) (lf 963882476215304220) (lf 87421577519247) (lf 87421577519247)) (node (lf 1035937878814244998) (lf 126452293746740) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 6051207673089068548108) (lf 15906676941) (lf 15906676941)) (lf 9060122652))) (node (node (node (lf 598033) (lf 95661135872005) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 837756400431480862) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 119855089844314) (lf 6107619411) (lf 6107619411)) (node (lf 1777849) (lf 7010456383720266088468) (lf 1777849) (lf 1777849))) (node (node (lf 139279) (lf 9060712526) (lf 139279) (lf 139279)) (node (lf 11879702673) (lf 981879285088993324) (lf 11879702673) (lf 11879702673)) (node (lf 977398781112287384) (lf 1022424877619511318) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3457327) (lf 990906277297782806) (lf 3457327) (lf 3457327))) (node (node (lf 10268893333) (lf 94565516541980) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 918836583665713204) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 138003609010238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 999917877283455038) (lf 3506533) (lf 3506533))) (node (node (lf 6509813789) (lf 981901273039798300) (lf 6509813789) (lf 6509813789)) (node (lf 14564270279) (lf 125352647884854) (lf 14564270279) (lf 14564270279)) (node (lf 16040902830) (lf 7305649320498383061004) (lf 16040902830) (lf 16040902830)) (lf 117656804573212)))) (node (node (node (node (lf 155659) (lf 8926511132) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 7516979228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 102263037886522) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007267) (lf 6493929531958414721038) (lf 2007267) (lf 2007267))) (node (node (lf 1006739467) (lf 125353251864628) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 981871588507598878) (lf 97318390292645) (lf 97318390292645)) (node (lf 134704738771093) (lf 1022408384273760268) (lf 134704738771093) (lf 134704738771093)) (node (lf 3178761) (lf 8560117993903508357140) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 9060614240) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1026916379263402030) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832845004) (lf 1044959918455324698) (lf 14832845004) (lf 14832845004)) (node (lf 3260741) (lf 7010591500505180471332) (lf 3260741) (lf 3260741))) (node (node (lf 120407194820747) (lf 126450682724380) (lf 120407194820747) (lf 120407194820747)) (node (lf 97926681115941660810297348) (lf 7516831796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 614443) (lf 124809469624400) (lf 614443) (lf 614443)) (lf 3506547))) (node (node (node (lf 1335435) (lf 86870345089054) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 774706005782396958) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306960629901) (lf 112158642765900) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566549) (lf 990876589946519566) (lf 8389566549) (lf 8389566549))) (node (node (lf 42333143965709) (lf 8926265398) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 94561624293420) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881943) (lf 1022413881966198798) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178773) (lf 6789095455934860443670) (lf 3178773) (lf 3178773))) (node (node (lf 83572884127876) (lf 8926494832) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126004372998078634) (lf 918829986730311726) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1859779) (lf 1022431475763118118) (lf 1859779) (lf 1859779)) (node (lf 3244369) (lf 990896382766727206) (lf 3244369) (lf 3244369))) (node (node (lf 237581) (lf 918836583665713180) (lf 237581) (lf 237581)) (node (lf 1630279) (lf 119854284357684) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 7674485122781442850828) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506559))) (node (node (node (lf 188423) (lf 94566926254124) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 86869740519454) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192781) (lf 1026937270790029396) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023639) (lf 999913476015652878) (lf 2023639) (lf 2023639))) (node (node (lf 43433863667727) (lf 112159112429644) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 837764096207568940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348761) (lf 1022425976996937748) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277089) (lf 990888685111476246) (lf 3277089) (lf 3277089))) (node (node (lf 963857191810515078) (lf 86869874556956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 1026916381008625710) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1022425979412856888) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 990906279579484216) (lf 3490139) (lf 3490139))) (node (node (lf 122606218076303) (lf 112158508154908) (lf 122606218076303) (lf 122606218076303)) (node (lf 4899528773) (lf 102261024309302) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7969669056758351577100) (lf 1957999) (lf 1957999)) (lf 102263641554972))) (node (node (node (lf 1187975) (lf 918829990421299246) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 918821192918990878) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 126452159529056) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 999883789603913748) (lf 1040507) (lf 1040507))) (node (node (lf 3288473613) (lf 1026937272199315540) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 94566456492076) (lf 1466419) (lf 1466419)) (node (lf 1558312547387064346) (lf 124809334931478) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260721) (lf 122060555862038) (lf 3260721) (lf 3260721))) (node (node (lf 14563877013) (lf 95661135872028) (lf 14563877013) (lf 14563877013)) (node (lf 12819308721) (lf 981886979388424244) (lf 12819308721) (lf 12819308721)) (node (lf 13282128667113555558440) (lf 1022435875822960708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539303) (lf 990906280384790596) (lf 3539303) (lf 3539303))) (node (node (lf 6509797393) (lf 116555749425180) (lf 6509797393) (lf 6509797393)) (node (lf 15638012101) (lf 8456634422) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510795824) (lf 7674638245168773726220) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 6442680325)))) (node (node (node (node (lf 548883) (lf 86870344515614) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 125351842578460) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 102262903799866) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 7305586271203111387150) (lf 2023651) (lf 2023651))) (node (node (lf 1812062219) (lf 8926494772) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 86869875097630) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117540287063797563540) (lf 1022424876948422668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293449) (lf 999903580813508628) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 8926511200) (lf 10403111059) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 837765192095285294) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967062742) (lf 1022421580024102948) (lf 14967062742) (lf 14967062742)) (node (lf 3211591) (lf 990896382632509476) (lf 3211591) (lf 3211591))) (node (node (lf 837756402512576650) (lf 102258474139676) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289283) (lf 116554675683380) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056429) (lf 124809335472216) (lf 2056429) (lf 2056429)) (lf 3219847))) (node (node (node (lf 1597603) (lf 86869874556935) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487942) (lf 783713204902936606) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854109071898132620) (lf 117656066375758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 7674638246268285353998) (lf 7852433461) (lf 7852433461))) (node (node (lf 81000834017446539126980612) (lf 7516635143) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 963864884029063212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653068487) (lf 1022431474152505358) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293461) (lf 7674539171474529533974) (lf 3293461) (lf 3293461))) (node (node (lf 47832447049751) (lf 9060728944) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227823600260169882) (lf 95663954706478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 124809469280294) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 990893084902883376) (lf 3424597) (lf 3424597))) (node (node (lf 2080595983) (lf 981886979388424220) (lf 2080595983) (lf 2080595983)) (node (lf 98530627489893313900199942) (lf 126450683084852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 6051198665889813790732) (lf 7584194637) (lf 7584194637)) (lf 8926396423))) (node (node (node (lf 1237127) (lf 1035922479140667399) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 86867861487646) (lf 15637749927) (lf 15637749927)) (node (lf 114912656949392) (lf 117656066457686) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023609) (lf 6051207677487115059220) (lf 2023609) (lf 2023609))) (node (node (lf 96217938911371) (lf 116557158711374) (lf 96217938911371) (lf 96217938911371)) (node (lf 62125695672361) (lf 918828888426643500) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691792317210438467608) (lf 124809469132820) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227941) (lf 990893083158052886) (lf 3227941) (lf 3227941))) (node (node (lf 3825410071) (lf 918828887084204060) (lf 3825410071) (lf 3825410071)) (node (lf 34638576082975) (lf 95665968349230) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 138003474743352) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408225) (lf 1044956072177893432) (lf 3408225) (lf 3408225))) (node (node (lf 122608365592727) (lf 119852807864348) (lf 122608365592727) (lf 122608365592727)) (node (lf 5436416069) (lf 7516831798) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 6789095450437302304780) (lf 7584210991) (lf 7584210991)) (lf 9060335644))) (node (node (node (lf 1187973) (lf 1026916381478387758) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 1026907583170592798) (lf 12550791339) (lf 12550791339)) (node (lf 14698569923) (lf 8456732768) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 7674584206371291693076) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 117656670568534) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1035922480751755308) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 1044959918186889238) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522871) (lf 990893083426488346) (lf 3522871) (lf 3522871))) (node (node (lf 32437673631771) (lf 95665028186140) (lf 32437673631771) (lf 32437673631771)) (node (lf 12752191664) (lf 102262098051124) (lf 12752191664) (lf 12752191664)) (node (lf 15638257833) (lf 1044959921273897028) (lf 15638257833) (lf 15638257833)) (node (lf 3359083) (lf 999913479773749318) (lf 3359083) (lf 3359083))) (node (node (lf 1297089471254298640) (lf 1026938369496236060) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1663051) (lf 918836586081779770) (lf 1663051) (lf 1663051)) (node (lf 1007733) (lf 7969822179145682452492) (lf 1007733) (lf 1007733)) (lf 125351036682245))))) (node (node (node (node (node (lf 155653) (lf 8926396444) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 119853210615836) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 954865383100809274) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 990906276626694156) (lf 974931) (lf 974931))) (node (node (lf 1384593) (lf 8925921332) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 954849990743326750) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 126452293927014) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884832075838) (lf 6789194534027151147028) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14026940557) (lf 125353251864672) (lf 14026940557) (lf 14026940557)) (node (lf 3825639445) (lf 837765192095268910) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956933029675210) (lf 1022425977399590938) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309881) (lf 990906277566218266) (lf 3309881) (lf 3309881))) (node (node (lf 85231410240267290920763402) (lf 112155286732828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 112156629106740) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 138003609075782) (lf 893027) (lf 893027)) (node (lf 3408241) (lf 999917878491414608) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335429) (lf 963857187447488519) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102788) (lf 126452293746716) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912724033677) (lf 963882478765523020) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 6125012664882062114830) (lf 2056371) (lf 2056371))) (node (node (lf 10403045515) (lf 112159112134710) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 86869741010974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 124809469067276) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 999913476418306068) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 125351842578439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515673) (lf 7527109347266800336942) (lf 1515673) (lf 1515673)) (node (lf 6510288977) (lf 124809335046180) (lf 6510288977) (lf 6510288977)) (node (lf 3457357) (lf 6789194543922755797030) (lf 3457357) (lf 3457357))) (node (node (lf 1946378261) (lf 119852807667740) (lf 1946378261) (lf 1946378261)) (node (lf 125908377215173) (lf 981902372551442484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958091) (lf 15235530972) (lf 1958091) (lf 1958091)) (lf 3473789))) (node (node (node (lf 565253) (lf 94566925910060) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 86866653511710) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758551566) (lf 126452159529038) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800679) (lf 7674701296663068655630) (lf 8523800679) (lf 8523800679))) (node (node (lf 774698310208405636) (lf 102263641718842) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221903) (lf 94566456131628) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061571222) (lf 1044959917650018318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 999889287296352278) (lf 3277079) (lf 3277079))) (node (node (lf 118207768879251) (lf 837756396002066460) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389091373) (lf 981880382721572910) (lf 8389091373) (lf 8389091373)) (node (lf 130307766132901) (lf 1022431476434206768) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227993) (lf 999913478297354288) (lf 3227993) (lf 3227993))) (node (node (lf 17044242358287) (lf 102262903357468) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023060679) (lf 125351842578484) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501005) (lf 999880490532110348) (lf 8389501005) (lf 8389501005)) (lf 94567060045852))) (node (node (node (lf 598023) (lf 94566456066055) (lf 598023) (lf 598023)) (node (lf 15637815465) (lf 7896044219945569435678) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 8486529214475047567450) (lf 1728595) (lf 1728595)) (node (lf 16443580633) (lf 999881590580625428) (lf 16443580633) (lf 16443580633))) (node (node (lf 783713206178758790) (lf 8926396494) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124826914660876304) (lf 94566322126892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384921) (lf 1022408384944848918) (lf 14564384921) (lf 14564384921)) (node (lf 3211559) (lf 999906879482658838) (lf 3211559) (lf 3211559))) (node (node (lf 466969) (lf 94564442800156) (lf 466969) (lf 466969)) (node (lf 69823216672799) (lf 7516635188) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394310) (lf 1022431477373730878) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391845) (lf 990906279982137406) (lf 3391845) (lf 3391845))) (node (node (lf 999903581552459918) (lf 8322138140) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7047159881) (lf 8322285622) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 999883789067042828) (lf 8523735087) (lf 8523735087)) (lf 117653515763717)))) (node (node (node (node (lf 155655) (lf 8926494748) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 119855223881756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 981886981670387770) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 999880490666328078) (lf 679987) (lf 679987))) (node (node (lf 1646761) (lf 116557158711348) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 963857190132301854) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237829) (lf 1022399588180606988) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 7674674278363839266836) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 126452897726560) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 963865983540690990) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 124809334964250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 6789194542823244169252) (lf 3350935) (lf 3350935))) (node (node (lf 102815008776339) (lf 119852807651356) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 117653516173364) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 124809335406672) (lf 909387) (lf 909387)) (node (lf 3359091) (lf 122060556402776) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 1035914784774340638) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 774706000816341022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629957) (lf 1035940072803582028) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224480056518695862450) (lf 7231817309306648477710) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13624369291) (lf 117656670355510) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 783720896786710572) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 1022401787338113038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244303) (lf 1044957169273602068) (lf 3244303) (lf 3244303))) (node (node (lf 83418980732527781374738436) (lf 126452897808486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 8486340039101441851438) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 1022421580158320678) (lf 843875) (lf 843875)) (node (lf 3440975) (lf 990893084231794726) (lf 3440975) (lf 3440975))) (node (node (lf 1946378253) (lf 7516635164) (lf 1946378253) (lf 1946378253)) (node (lf 8412670170696942895236) (lf 117656200593460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056395) (lf 127558584352872) (lf 2056395) (lf 2056395)) (lf 3408255))) (node (node (node (lf 1613957) (lf 954857687928700972) (lf 1613957) (lf 1613957)) (node (lf 7046766629) (lf 1026907583170379806) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412365) (lf 981901275321548884) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 999907978457432078) (lf 7986798647) (lf 7986798647))) (node (node (lf 918828891648401540) (lf 102262098051079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 7527109346167288709164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 1022413882368851988) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 990883187553255446) (lf 3178785) (lf 3178785))) (node (node (lf 7895918115861830975622) (lf 1035914782559158300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389042205) (lf 95665028595758) (lf 8389042205) (lf 8389042205)) (node (lf 9003074085041039229092) (lf 1044959919931719728) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391835) (lf 7674701319752812838968) (lf 3391835) (lf 3391835))) (node (node (lf 105014032031895) (lf 981896874993221660) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466154191170060422) (lf 8322416692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676909) (lf 6124994649384040972300) (lf 15906676909) (lf 15906676909)) (lf 3624108037))) (node (node (node (lf 598041) (lf 95666437537838) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 837756400565698590) (lf 3959791659) (lf 3959791659)) (node (lf 14430150867) (lf 119855224160346) (lf 14430150867) (lf 14430150867)) (node (lf 15638143161) (lf 7231817312605183361044) (lf 15638143161) (lf 15638143161))) (node (node (lf 3288473615) (lf 8926511182) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 1035922479141093420) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 1022425977131155478) (lf 1794139) (lf 1794139)) (node (lf 3522863) (lf 999913476552523798) (lf 3522863) (lf 3522863))) (node (node (lf 12416393367) (lf 94566321848348) (lf 12416393367) (lf 12416393367)) (node (lf 12819226783) (lf 102259816349748) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1044959920871243838) (lf 1908841) (lf 1908841)) (node (lf 3408231) (lf 122060556189758) (lf 3408231) (lf 3408231))) (node (node (lf 6509813785) (lf 116554675683356) (lf 6509813785) (lf 6509813785)) (node (lf 15638012103) (lf 125352782102582) (lf 15638012103) (lf 15638012103)) (node (lf 62129454063665) (lf 999889286625263628) (lf 62129454063665) (lf 62129454063665)) (lf 119852807454725)))) (node (node (node (node (lf 286731) (lf 8455946247) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 8322285596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827885064449117683724) (lf 1026922977944174650) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007251) (lf 6789077437138304417806) (lf 2007251) (lf 2007251))) (node (node (lf 1812045835) (lf 125353386082356) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 981871588641816606) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 1022413881831981068) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 7231979442191768993812) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 8926494816) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 95665028235310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510666338508) (lf 1022408385884373028) (lf 121510666338508) (lf 121510666338508)) (node (lf 3293509) (lf 7674674287159932289060) (lf 3293509) (lf 3293509))) (node (node (lf 120409073901723) (lf 7516618780) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681115943860034904068) (lf 8322138164) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 109412288176133264657432618) (lf 122059750334544) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3252619))) (node (node (node (lf 1597579) (lf 86870479306782) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 783713200071098398) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854109071898132676) (lf 116555749425230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566517) (lf 999883789201260558) (lf 8389566517) (lf 8389566517))) (node (node (lf 42334217805837) (lf 9060483126) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994319) (lf 837764092583641132) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441649815) (lf 1022418280012775438) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 7010456384819777716246) (lf 3195157) (lf 3195157))) (node (node (lf 954846693886673028) (lf 9060712560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078618) (lf 918829987938271278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859747) (lf 1022435873809694758) (lf 1859747) (lf 1859747)) (node (lf 3342673) (lf 990906278371524646) (lf 3342673) (lf 3342673))) (node (node (lf 1946329101) (lf 102259816349724) (lf 1946329101) (lf 1946329101)) (node (lf 47834058006599) (lf 119855089664052) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 7969633027961332547596) (lf 1941613) (lf 1941613)) (lf 9060335621))) (node (node (node (lf 319495) (lf 94564442800135) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 86869874737182) (lf 11342766245) (lf 11342766245)) (node (lf 101553310987325458780586000) (lf 116556689178708) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 990910674807488526) (lf 16577781975) (lf 16577781975))) (node (node (lf 81604190059559036492267526) (lf 112157702848519) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 837764097012875308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287332425) (lf 1022431474555158548) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326241) (lf 999895884366217238) (lf 3326241) (lf 3326241))) (node (node (lf 1253401) (lf 94561490010140) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 1035923580263383086) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 1022431476971077688) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 999913478834225208) (lf 3539291) (lf 3539291))) (node (node (lf 122608365592731) (lf 112158642372636) (lf 122608365592731) (lf 122608365592731)) (node (lf 5436416071) (lf 102262903357494) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 990874390789013516) (lf 7584211047) (lf 7584211047)) (lf 112159246352412))) (node (node (node (lf 1253511) (lf 954858787440328750) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 918821193724297246) (lf 12550774955) (lf 12550774955)) (node (lf 14698602707) (lf 126452293746784) (lf 14698602707) (lf 14698602707)) (node (lf 1007707) (lf 8559982885914686996500) (lf 1007707) (lf 1007707))) (node (node (lf 5435957261) (lf 116557159039060) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1026915280557473836) (lf 3691421747) (lf 3691421747)) (node (lf 1558312547386998810) (lf 138003474464790) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309873) (lf 1044957169407819798) (lf 3309873) (lf 3309873))) (node (node (lf 14564139161) (lf 963865983540641820) (lf 14564139161) (lf 14564139161)) (node (lf 1564857) (lf 102261024309300) (lf 1564857) (lf 1564857)) (node (lf 13282160193960348811304) (lf 124809335308356) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3228009) (lf 8560226106682844512324) (lf 3228009) (lf 3228009))) (node (node (lf 1297053187236364304) (lf 116556554731548) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 14564335817) (lf 8456732726) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488242360368) (lf 7969786150348663422988) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 8926265372)))) (node (node (node (node (lf 548899) (lf 918821194462494750) (lf 548899) (lf 548899)) (node (lf 774711505958748292) (lf 125352647884828) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713566560397) (lf 102263038017594) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7674521152677973508110) (lf 2023635) (lf 2023635))) (node (node (lf 9597722763) (lf 9060712500) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 1026907584781385758) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406036) (lf 1022425976460066828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 9060728928) (lf 12013723795) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 918829986595913774) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610177982622) (lf 1022424878559035428) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260743) (lf 999903581887250468) (lf 3260743) (lf 3260743))) (node (node (lf 981871590588432522) (lf 112155286749212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 1026937269984591924) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941707) (lf 124809469689944) (lf 1941707) (lf 1941707)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 86870479323166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 783713205037154334) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 119855089664078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 990888684574605326) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098436) (lf 8321941509) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943849737030778894) (lf 94564442865708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609976533143) (lf 1022435872199081998) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326229) (lf 7969687076654419230742) (lf 3326229) (lf 3326229))) (node (node (lf 84022336846697872777953286) (lf 8926511228) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857197) (lf 1026916379263615022) (lf 3959857197) (lf 3959857197)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408215) (lf 999900284157624368) (lf 3408215) (lf 3408215))) (node (node (lf 4228112411) (lf 102261024309276) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821732469624815622) (lf 7516979252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 6493920523659648335884) (lf 7584194605) (lf 7584194605)) (lf 86863432089605))) (node (node (node (lf 1368199) (lf 94566926385196) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 86868935229470) (lf 11879653541) (lf 11879653541)) (node (lf 114912656949392) (lf 117656066588758) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577798361) (lf 6789077440436839301140) (lf 16577798361) (lf 16577798361))) (node (node (lf 6420178585566483398790) (lf 117656804573262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695672337) (lf 918828889500385324) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691792317210304249880) (lf 138003608666132) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260709) (lf 999900282412793878) (lf 3260709) (lf 3260709))) (node (node (lf 5972893719) (lf 94563234840604) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 102258474139700) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 124809469427768) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473761) (lf 1044957171689521208) (lf 3473761) (lf 3473761))) (node (node (lf 122608365592719) (lf 6443089948) (lf 122608365592719) (lf 122608365592719)) (node (lf 5973286981) (lf 116555749425206) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 7010456379322219577356) (lf 8523735143) (lf 8523735143)) (lf 116553869918213))) (node (node (node (lf 1253509) (lf 95666438012974) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 1035914782559551518) (lf 11745452171) (lf 11745452171)) (node (lf 14698569875) (lf 125352782200932) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756268) (lf 7969732111551181389844) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9731956877) (lf 117656670666838) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 94566322405420) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439131) (lf 1022407285701640218) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178809) (lf 7969849208440028119066) (lf 3178809) (lf 3178809))) (node (node (lf 50029859676187) (lf 95665833492508) (lf 50029859676187) (lf 50029859676187)) (node (lf 4765294659) (lf 102262903357492) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 1022431477910601798) (lf 15638241481) (lf 15638241481)) (node (lf 3391851) (lf 8560226107782356140102) (lf 3391851) (lf 3391851))) (node (node (lf 1297089471120080912) (lf 1035945568885194780) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 5302231115) (lf 918836586887086138) (lf 5302231115) (lf 5302231115)) (node (lf 958563) (lf 990896381021896716) (lf 958563) (lf 958563)) (lf 125351036682247))))) (node (node (node (node (node (lf 286725) (lf 7516422151) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1026940568519524380) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 954865383906115642) (lf 13758980235) (lf 13758980235)) (node (lf 974899) (lf 999913475881435148) (lf 974899) (lf 974899))) (node (node (lf 1646737) (lf 9060139060) (lf 1646737) (lf 1646737)) (node (lf 3288703019) (lf 8043744273325080887326) (lf 3288703019) (lf 3288703019)) (node (lf 12544308434414017740820) (lf 8456732784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 990888684977258516) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027202705) (lf 125351037239303) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 918829986595897390) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1022431474957811738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391803) (lf 122060555894810) (lf 3391803) (lf 3391803))) (node (node (lf 85232590831888008332066826) (lf 5234917404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 112157702848564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 1044959921408114758) (lf 893003) (lf 893003)) (node (lf 3457393) (lf 8560262142076933308496) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597573) (lf 963857190736281630) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8322416668) (lf 1368103) (lf 1368103)) (node (lf 130306960662733) (lf 981896877275037772) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859795) (lf 6493947546356924235790) (lf 1859795) (lf 1859795))) (node (node (lf 11476787339) (lf 8926117942) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907596) (lf 86869875228702) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 1044959917515800588) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 999917874464882708) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 125353386180708) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7896044228741662457902) (lf 1531963) (lf 1531963)) (node (lf 193520556769360) (lf 1044959919126413348) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490125) (lf 990888686185218086) (lf 3490125) (lf 3490125))) (node (node (lf 1946378253) (lf 6442893340) (lf 1946378253) (lf 1946378253)) (node (lf 125908377247941) (lf 117654187327540) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958059) (lf 14899970171) (lf 1958059) (lf 1958059)) (lf 3506557))) (node (node (node (lf 1155205) (lf 918828890909671468) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 954849988058710046) (lf 7046766631) (lf 7046766631)) (node (lf 12322920481182758518798) (lf 126452293746766) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523800663) (lf 7969849201842958352398) (lf 8523800663) (lf 8523800663))) (node (node (lf 918813498284261508) (lf 954865384510095418) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218744414351) (lf 837764092583657516) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 1022401787740766228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 6494001593950499291158) (lf 3326231) (lf 3326231))) (node (node (lf 118208171548823) (lf 918821190502694940) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389091357) (lf 981880384600621102) (lf 8389091357) (lf 8389091357)) (node (lf 134705812644005) (lf 1022435874480783408) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277145) (lf 990910677089189936) (lf 3277145) (lf 3277145))) (node (node (lf 34636696870935) (lf 102263037575196) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023044291) (lf 125352782102580) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 8559955859918876213260) (lf 8389500973) (lf 8389500973)) (lf 8925904924))) (node (node (node (lf 204817) (lf 95666437521454) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 837756398552432670) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 1026940570130219098) (lf 5839167571) (lf 5839167571)) (node (lf 1908953) (lf 6051225691885624573972) (lf 1908953) (lf 1908953))) (node (node (lf 1187857) (lf 7516831751) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 954857687324721196) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 1022418280549646358) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 990900779739562006) (lf 3227943) (lf 3227943))) (node (node (lf 729113) (lf 1026915279751708700) (lf 729113) (lf 729113)) (node (lf 69823216607263) (lf 8321941556) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266394278) (lf 1022435875420307518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424613) (lf 999913479236878398) (lf 3424613) (lf 3424613))) (node (node (lf 999903581552427150) (lf 8456355868) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13490512069) (lf 8456503350) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 8559982881516640485388) (lf 7449731119) (lf 7449731119)) (lf 117656670355484)))) (node (node (node (node (lf 286727) (lf 8321728519) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 125351037239324) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 102262098362426) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 5682272792713718054926) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7379454317793767374980) (lf 8926265396) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288702989) (lf 981871586628550686) (lf 3288702989) (lf 3288702989)) (node (lf 121510599237781) (lf 1022401787203895308) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 7969822183543728963604) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 7516979205) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 981880382318608430) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733455565) (lf 124809469181978) (lf 121510733455565) (lf 121510733455565)) (node (lf 3547567) (lf 999895885305741348) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 6442876956) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926090784102505085681668) (lf 119852807864372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909355) (lf 138003474939984) (lf 909355) (lf 909355)) (node (lf 3391859) (lf 1044956074325377112) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 86868935032839) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 6862963501421172195358) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 112158508449868) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 119855693643830) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 6862972516317008347180) (lf 26941189349391) (lf 26941189349391)) (node (lf 12618104419007622332438) (lf 1022407284896333838) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 6125012669280108625942) (lf 3260687) (lf 3260687))) (node (node (lf 83418980840616371656237060) (lf 126452763705446) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015911211163) (lf 837765196524503086) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 1022424878693253158) (lf 1876195) (lf 1876195)) (node (lf 3457359) (lf 8560118003799113007142) (lf 3457359) (lf 3457359))) (node (node (lf 1946329101) (lf 8321941532) (lf 1946329101) (lf 1946329101)) (node (lf 8412670172895966150788) (lf 119853210615860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056363) (lf 138004280361064) (lf 2056363) (lf 2056363)) (lf 3441023))) (node (node (node (lf 1105927) (lf 963864887183458348) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 1035914782559338526) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434573) (lf 116555749523540) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 7969930266636251168782) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 102263507877946) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 837764093925867564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 1022418280415428628) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211553) (lf 999890386807996438) (lf 3211553) (lf 3211553))) (node (node (lf 963853893275631750) (lf 86868935032860) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8388976669) (lf 95665833902126) (lf 8388976669) (lf 8388976669)) (node (lf 9003056068993060733092) (lf 1022421581366280248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440987) (lf 990896383974686776) (lf 3440987) (lf 3440987))) (node (node (lf 122606218076311) (lf 112156629106716) (lf 122606218076311) (lf 122606218076311)) (node (lf 1035945575395639430) (lf 8456634420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 7010438364923710062604) (lf 15906480301) (lf 15906480301)) (lf 8925921308))) (node (node (node (lf 598057) (lf 95666571755566) (lf 598057) (lf 598057)) (node (lf 3959808043) (lf 918821190637289502) (lf 3959808043) (lf 3959808043)) (node (lf 14698586323) (lf 125352647884896) (lf 14698586323) (lf 14698586323)) (node (lf 1108019664322756792) (lf 7674539170375017906196) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 5435957263) (lf 9060728910) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 94565516967980) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1022431474689376278) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 990910675344359446) (lf 3211569) (lf 3211569))) (node (node (lf 14563877015) (lf 94566456066076) (lf 14563877015) (lf 14563877015)) (node (lf 105015911243935) (lf 954865381221548084) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243941) (lf 1022425980218163268) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424615) (lf 990900782826569796) (lf 3424615) (lf 3424615))) (node (node (lf 6509813777) (lf 1026937269984591900) (lf 6509813777) (lf 6509813777)) (node (lf 14027399365) (lf 126452293746742) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510992464) (lf 7969741114352389636108) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 119852807454727)))) (node (node (node (node (lf 548875) (lf 9060728860) (lf 548875) (lf 548875)) (node (lf 88255274414891845003001860) (lf 8456503324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386380) (lf 1026922978078392378) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007219) (lf 7010438366023221690382) (lf 2007219) (lf 2007219))) (node (node (lf 2885787659) (lf 126452897726516) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 86868935573534) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206549) (lf 1022418279878557708) (lf 134705007206549) (lf 134705007206549)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 8322285575) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 95665833541678) (lf 1515577) (lf 1515577)) (node (lf 14832795852) (lf 1022413883442593828) (lf 14832795852) (lf 14832795852)) (node (lf 3342661) (lf 990893084097576996) (lf 3342661) (lf 3342661))) (node (node (lf 120409073868947) (lf 8321925148) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 8456355892) (lf 112713432342723) (lf 112713432342723)) (node (lf 1958125) (lf 138003609157712) (lf 1958125) (lf 1958125)) (lf 3449251))) (node (node (node (lf 1335443) (lf 86869874556933) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 783713200205316126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8117504253868195217548) (lf 116556554731598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564565) (lf 990883187016384526) (lf 7852564565) (lf 7852564565))) (node (node (lf 80999653353768227677749252) (lf 125353251864630) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 94563234906156) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415255) (lf 1022424877082640398) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227925) (lf 7231817313704694988822) (lf 3227925) (lf 3227925))) (node (node (lf 116558232961156) (lf 8926511216) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126004372998013082) (lf 918829989817319470) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 124809335062566) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 999913477626265638) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 954865381221548060) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 119855223881780) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194661) (lf 999877191997177868) (lf 7584194661) (lf 7584194661)) (lf 126452897726469))) (node (node (node (lf 581639) (lf 1026915281966759980) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 837756396002263070) (lf 11879653543) (lf 11879653543)) (node (lf 101553901350691461164236816) (lf 116556689277012) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023657) (lf 999917874062229518) (lf 2023657) (lf 2023657))) (node (node (lf 81605370651179753903570950) (lf 112159112527948) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 837764097147093036) (lf 1450033) (lf 1450033)) (node (lf 103971162662587912732344344) (lf 1022435872601735188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178789) (lf 7674674279463350894614) (lf 3178789) (lf 3178789))) (node (node (lf 1677910037) (lf 94561624227868) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 95665834033198) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798918) (lf 1022435875017654328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 999917876880801848) (lf 3318163) (lf 3318163))) (node (node (lf 105014031999119) (lf 116553870327836) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973286983) (lf 102263037575222) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 999881590043754508) (lf 8523751535) (lf 8523751535)) (lf 5234720773))) (node (node (node (lf 1384583) (lf 963865986695086126) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 918821193858514974) (lf 11611234443) (lf 11611234443)) (node (lf 14430134467) (lf 8322416736) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 7010501419716539875348) (lf 1007675) (lf 1007675))) (node (node (lf 401425) (lf 117654187327493) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 1026915281362780204) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 124809469149206) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424567) (lf 7969741122048971030554) (lf 3424567) (lf 3424567))) (node (node (lf 972878684850667668) (lf 95663954444316) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564849) (lf 1026922976333217844) (lf 1564849) (lf 1564849)) (node (lf 15638257893) (lf 124809469526084) (lf 15638257893) (lf 15638257893)) (node (lf 3309929) (lf 8560262135479863541828) (lf 3309929) (lf 3309929))) (node (node (lf 10625756948515482959888) (lf 116556688949276) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 15638077641) (lf 918836583800078394) (lf 15638077641) (lf 15638077641)) (node (lf 13577312604388730732592) (lf 990888684440387596) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 6442680327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870478929950) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 125352782102556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121509793849485) (lf 102263038115898) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 7969669057857863204878) (lf 2023603) (lf 2023603))) (node (node (lf 10403029131) (lf 8926511156) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 1026907584915603486) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 1022431474018287628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178765) (lf 990899680093700116) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 1035953267547095140) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423445192728) (lf 95663954509870) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610177982622) (lf 1022425978070679588) (lf 122610177982622) (lf 122610177982622)) (node (lf 3342663) (lf 999913477492047908) (lf 3342663) (lf 3342663))) (node (node (lf 981886983952621714) (lf 5234933788) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125908377182403) (lf 116555749425204) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941675) (lf 138003609223256) (lf 1941675) (lf 1941675)) (lf 3391869))) (node (node (node (lf 106501) (lf 94566925893676) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 86865042898974) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 8322285646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007253) (lf 7674674275065304383502) (lf 2007253) (lf 2007253))) (node (node (lf 95117487743115) (lf 8926494774) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510351) (lf 1026915279751774252) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804653068439) (lf 124809334865934) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162391) (lf 990876590483390486) (lf 3162391) (lf 3162391))) (node (node (lf 84023517438318590189256710) (lf 774706000279355420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857181) (lf 95665028448302) (lf 3959857181) (lf 3959857181)) (node (lf 107598678076773038304280612) (lf 1022418282294476848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424599) (lf 8560118009296671146032) (lf 3424599) (lf 3424599))) (node (node (lf 2080563215) (lf 1026922976333217820) (lf 2080563215) (lf 2080563215)) (node (lf 98531217821735768226848774) (lf 8322285620) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501029) (lf 7010429357724455305228) (lf 8389501029) (lf 8389501029)) (lf 86870344319004))) (node (node (node (lf 1630343) (lf 94565516541959) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 86869740535838) (lf 12416524453) (lf 12416524453)) (node (lf 14027423888) (lf 117656200904790) (lf 14027423888) (lf 14027423888)) (node (lf 2007273) (lf 7674521155976508391444) (lf 2007273) (lf 2007273))) (node (node (lf 711647915559436422) (lf 9060483150) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11215841098488869093392) (lf 918828890305691692) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441764553) (lf 1044959918052671508) (lf 119311441764553) (lf 119311441764553)) (node (lf 3309861) (lf 7674701301061115166742) (lf 3309861) (lf 3309861))) (node (node (lf 204821) (lf 954857684640038940) (lf 204821) (lf 204821)) (node (lf 69823216705567) (lf 5234933812) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 138003608961080) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 990899682912272446) (lf 3490145) (lf 3490145))) (node (node (lf 855771350710796430) (lf 125351037091868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047028805) (lf 1035945568885194806) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 7674539165976971395084) (lf 7449927759) (lf 7449927759)) (lf 116557158711324))) (node (node (node (lf 1384581) (lf 95666438111278) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 86868935426078) (lf 12550758563) (lf 12550758563)) (node (lf 1744981) (lf 125352782299236) (lf 1744981) (lf 1744981)) (node (lf 1720444884832141422) (lf 990882087907393556) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11879456911) (lf 119855827910746) (lf 11879456911) (lf 11879456911)) (node (lf 102266595197074) (lf 94566456623148) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733373595) (lf 1022413882771505178) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211577) (lf 990896381961420826) (lf 3211577) (lf 3211577))) (node (node (lf 50031738724379) (lf 95665967710236) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 102263037575220) (lf 13356277955) (lf 13356277955)) (node (lf 15638241449) (lf 1022435875957178438) (lf 15638241449) (lf 15638241449)) (node (lf 3457387) (lf 999917877820325958) (lf 3457387) (lf 3457387))) (node (node (lf 2617548835) (lf 117655261069340) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 102261024473146) (lf 6107537483) (lf 6107537483)) (node (lf 958547) (lf 999903580276637708) (lf 958547) (lf 958547)) (lf 125353386082332))))) (node (node (node (node (node (lf 548869) (lf 9060614172) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 119854284357660) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 963872583160873018) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 122060555780108) (lf 811091) (lf 811091))) (node (node (lf 1384601) (lf 112159112134708) (lf 1384601) (lf 1384601)) (node (lf 26941055131661) (lf 963857188119035934) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 1022395190134030348) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195139) (lf 999895884231999508) (lf 3195139) (lf 3195139))) (node (node (lf 936845489248256140) (lf 125353386082400) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3557072917) (lf 95662746533934) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029609626) (lf 1130517866014703642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522875) (lf 1044956070164627482) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897477251090) (lf 116553870114844) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1613893) (lf 112158508154932) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 1022435876628267088) (lf 892971) (lf 892971)) (node (lf 3482023) (lf 122060556337232) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138823) (lf 86870479077406) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 8456634396) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 112158508318796) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 6789095451536813932558) (lf 1859763) (lf 1859763))) (node (node (lf 13624270987) (lf 9060335670) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 86869875327006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 47834326425623) (lf 1022398488803180558) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 122060555845652) (lf 3162383) (lf 3162383))) (node (node (lf 46732801187861) (lf 125353252061284) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341787) (lf 837765194645454894) (lf 4228341787) (lf 4228341787)) (node (lf 1859683) (lf 1022413883576811558) (lf 1859683) (lf 1859683)) (node (lf 3359055) (lf 8560081975002093977638) (lf 3359055) (lf 3359055))) (node (node (lf 237595) (lf 125351036895260) (lf 237595) (lf 237595)) (node (lf 7822338331541218279556) (lf 117655261069364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859787) (lf 16846143708) (lf 1859787) (lf 1859787)) (lf 3359103))) (node (node (node (lf 1220741) (lf 918828887084204039) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 981871586225586206) (lf 3288670245) (lf 3288670245)) (node (lf 12322920480632667160590) (lf 8322416718) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523800631) (lf 990896381156114446) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046280383705464964) (lf 1026922976333217799) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 94566321930284) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061472918) (lf 1022407285298987028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162395) (lf 6789149499130388987926) (lf 3162395) (lf 3162395))) (node (node (lf 118208171532435) (lf 963857187447488540) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557138461) (lf 1026916379263762478) (lf 3557138461) (lf 3557138461)) (node (lf 128108474179749) (lf 124809335144496) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342681) (lf 999917876343930928) (lf 3342681) (lf 3342681))) (node (node (lf 34636696838159) (lf 112155421147164) (lf 34636696838159) (lf 34636696838159)) (node (lf 963880284776317062) (lf 126451354222644) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 5682272791614206427148) (lf 7315497005) (lf 7315497005)) (lf 3489890311))) (node (node (node (lf 335889) (lf 95666571739182) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 837756399626174494) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1035947769384976474) (lf 6107603027) (lf 6107603027)) (node (lf 1908921) (lf 6493947549655459119124) (lf 1908921) (lf 1908921))) (node (node (lf 1140973581) (lf 8926494798) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 963864886579478572) (lf 11879702697) (lf 11879702697)) (node (lf 14564368537) (lf 1022421579084578838) (lf 14564368537) (lf 14564368537)) (node (lf 3260711) (lf 999907978994302998) (lf 3260711) (lf 3260711))) (node (node (lf 5973155865) (lf 1035922479140667420) (lf 5973155865) (lf 5973155865)) (node (lf 12819325103) (lf 8456159284) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 124809335259198) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 990910678028714046) (lf 3457381) (lf 3457381))) (node (node (lf 8191210140077751713934) (lf 963886874261880860) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14027399367) (lf 1035953265466703926) (lf 14027399367) (lf 14027399367)) (node (lf 16040911023) (lf 7231862344203410636812) (lf 16040911023) (lf 16040911023)) (lf 117653515763719)))) (node (node (node (node (lf 548871) (lf 9060712476) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 126450683084828) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386436) (lf 102262903668794) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023669) (lf 6124994650483552600078) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 6442876935) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 8412697169198452523038) (lf 3020201997) (lf 3020201997)) (node (lf 119311307415701) (lf 1022407284762116108) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 990893083023835156) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 7516979207) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 95663954493486) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832845012) (lf 138003608715290) (lf 14832845012) (lf 14832845012)) (node (lf 3195205) (lf 8560081973902582349860) (lf 3195205) (lf 3195205))) (node (node (lf 102815008776331) (lf 125351036878876) (lf 102815008776331) (lf 102815008776331)) (node (lf 97926681079912863791333380) (lf 6443089972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 122059750137936) (lf 811083) (lf 811083)) (node (lf 3424627) (lf 127558248792168) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 86870479208478) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 774706005648179230) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 112158642667596) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566565) (lf 7674539167076483022862) (lf 8389566565) (lf 8389566565))) (node (node (lf 1155085) (lf 6442893317) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 783720901618548780) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110881991) (lf 1022408384407977998) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 6493947550754970746902) (lf 3293455) (lf 3293455))) (node (node (lf 117108257235091) (lf 126452897923174) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816351084699) (lf 837765196658720814) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 1022425978204897318) (lf 1892579) (lf 1892579)) (node (lf 3490127) (lf 7674701309857208188966) (lf 3490127) (lf 3490127))) (node (node (lf 237589) (lf 8456159260) (lf 237589) (lf 237589)) (node (lf 8412670172896167501956) (lf 1026940568519524404) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1663147) (lf 6493893502061884063756) (lf 1663147) (lf 1663147)) (lf 3473791))) (node (node (node (lf 122887) (lf 981879285692973100) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 86868935213086) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192783) (lf 116556554829908) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023655) (lf 990906276760911886) (lf 2023655) (lf 2023655))) (node (node (lf 25840603766799) (lf 954875280114745420) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651726) (lf 837764095133827116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348809) (lf 1022424877485293588) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244321) (lf 8560036930209727168534) (lf 3244321) (lf 3244321))) (node (node (lf 963857191877664902) (lf 86869740339228) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1423169371576303644) (lf 95665968119854) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 9003074083391570215076) (lf 1022424879901212728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473755) (lf 999903583229427768) (lf 3473755) (lf 3473755))) (node (node (lf 105014032031887) (lf 112157702848540) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 8456732724) (lf 1646665) (lf 1646665)) (node (lf 130307430383788) (lf 7674521151578461880332) (lf 130307430383788) (lf 130307430383788)) (lf 9060139036))) (node (node (node (lf 79791760605869320014184452) (lf 837765197128482862) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 918821191845249054) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 125352782102624) (lf 14295916739) (lf 14295916739)) (node (lf 1024123) (lf 990876590349172756) (lf 1024123) (lf 1024123))) (node (node (lf 139277) (lf 116557293027412) (lf 139277) (lf 139277)) (node (lf 797232803100295312) (lf 94566322274348) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1558312547387064394) (lf 1022435872735952918) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244337) (lf 999917874599100438) (lf 3244337) (lf 3244337))) (node (node (lf 12416393365) (lf 95661001654300) (lf 12416393365) (lf 12416393365)) (node (lf 105015844126878) (lf 963872580610506804) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273498665) (lf 1022431477776384068) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457383) (lf 7969930296323065118788) (lf 3457383) (lf 3457383))) (node (node (lf 6509797401) (lf 1035944469373550620) (lf 6509797401) (lf 6509797401)) (node (lf 14564270277) (lf 8322416694) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992432) (lf 7231916387398939181068) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 119855827861532)))) (node (node (node (node (lf 286739) (lf 86870478716958) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 1035953265466703900) (lf 95119098552483) (lf 95119098552483)) (node (lf 12249124497688531337228) (lf 1035930177198932026) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056439) (lf 7231799294908138962958) (lf 2056439) (lf 2056439))) (node (node (lf 5033271307) (lf 8926396468) (lf 5033271307) (lf 5033271307)) (node (lf 97318390243469) (lf 86869740879902) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 1022421578413490188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 990896381558767636) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 9060712544) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 95665967759406) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245099679) (lf 1022418281489170468) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162439) (lf 8560118002699601379364) (lf 3162439) (lf 3162439))) (node (node (lf 120409073868939) (lf 8456142876) (lf 120409073868939) (lf 120409073868939)) (node (lf 117111478853827) (lf 981901273039798324) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941731) (lf 1044959922079203408) (lf 1941731) (lf 1941731)) (lf 3187075))) (node (node (node (lf 1597587) (lf 86870345105438) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 6862972508620426952734) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 117654187327566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 999890386271125518) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000833945388945089052676) (lf 8926396470) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 954857684640104492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976631495) (lf 1022425976594284558) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277077) (lf 7305604289999667413014) (lf 3277077) (lf 3277077))) (node (node (lf 116558434312324) (lf 8456634375) (lf 116558434312324) (lf 116558434312324)) (node (lf 1126002723126591642) (lf 954858784151945262) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 64328477483077) (lf 138003474595878) (lf 64328477483077) (lf 64328477483077)) (node (lf 3391829) (lf 122060555993126) (lf 3391829) (lf 3391829))) (node (node (lf 2080595991) (lf 963872580610506780) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 125351037239348) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 5682263784414951669772) (lf 8389533805) (lf 8389533805)) (lf 9060614149))) (node (node (node (lf 1171591) (lf 1026915279751708679) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 86866653528094) (lf 12416524455) (lf 12416524455)) (node (lf 14027423944) (lf 981902374833176662) (lf 14027423944) (lf 14027423944)) (node (lf 2023641) (lf 122060555796494) (lf 2023641) (lf 2023641))) (node (node (lf 96217938927759) (lf 112159112544332) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688749) (lf 918828887218683948) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691760790363645214744) (lf 124809334915092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195173) (lf 7969822184643240591382) (lf 3195173) (lf 3195173))) (node (node (lf 204823) (lf 837764092583575580) (lf 204823) (lf 204823)) (node (lf 69823216705591) (lf 95665968250926) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 124809335210040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 122060556140600) (lf 3375457) (lf 3375457))) (node (node (lf 122606218043535) (lf 117653516173340) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047028807) (lf 112158508154934) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 6493947545257412608012) (lf 7584211023) (lf 7584211023)) (lf 5234720775))) (node (node (node (lf 1646727) (lf 95666437881902) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 86867861684254) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 8456634464) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 7231862348601457147924) (lf 2056411) (lf 2056411))) (node (node (lf 663569) (lf 117656804655190) (lf 663569) (lf 663569)) (node (lf 3959873587) (lf 1035922480617537580) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350227) (lf 138003608682518) (lf 122610379350227) (lf 122610379350227)) (node (lf 3473719) (lf 990888685379911706) (lf 3473719) (lf 3473719))) (node (node (lf 1269787) (lf 1035923578652311580) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 1035930175722176564) (lf 1515697) (lf 1515697)) (node (lf 15638257865) (lf 138003609059396) (lf 15638257865) (lf 15638257865)) (node (lf 3342697) (lf 122060556238916) (lf 3342697) (lf 3342697))) (node (node (lf 1297089471254331416) (lf 117654187327516) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8560262142083443769540) (lf 918836585008037946) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974965) (lf 999895883695128588) (lf 974965) (lf 974965)) (lf 9060483100)))) (node (node (node (node (lf 1138821) (lf 954849991481524254) (lf 1138821) (lf 1138821)) (node (lf 1026913085091496068) (lf 126451354222620) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510062301381) (lf 112158508171340) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 990874390923231246) (lf 2056419) (lf 2056419))) (node (node (lf 11476770955) (lf 9060728884) (lf 11476770955) (lf 11476770955)) (node (lf 792728653582860428) (lf 1035914784036143134) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 1022435872064864268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 999906879348441108) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 1035953267681312868) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423310975000) (lf 95665833558062) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14967062686) (lf 1022431475628900388) (lf 14967062686) (lf 14967062686)) (node (lf 3375437) (lf 122060555976740) (lf 3375437) (lf 3375437))) (node (node (lf 981886983952621706) (lf 116553870131228) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117111747322053) (lf 116556554731572) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115)) (lf 3416479))) (node (node (node (lf 172037) (lf 94561490010119) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 837756396002246686) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 8456503374) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443547861) (lf 990893082621181966) (lf 16443547861) (lf 16443547861))) (node (node (lf 112711552835723) (lf 8926511158) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 94565516607532) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571270) (lf 138003474399246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 999883789738131478) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546404981246148614) (lf 86864908501020) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389091381) (lf 95665967972398) (lf 8389091381) (lf 8389091381)) (node (lf 107598678076771388835266596) (lf 1022424879364341808) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473751) (lf 990896383437815856) (lf 3473751) (lf 3473751))) (node (node (lf 4228112407) (lf 1035930175722176540) (lf 4228112407) (lf 4228112407)) (node (lf 118210990497987) (lf 8456503348) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645)) (lf 86870478536732))) (node (node (node (lf 139271) (lf 94566926483500) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 86869874753566) (lf 15637749925) (lf 15637749925)) (node (lf 14027391120) (lf 119854284406874) (lf 14027391120) (lf 14027391120)) (node (lf 2007257) (lf 7969669061156398088212) (lf 2007257) (lf 2007257))) (node (node (lf 783705509597364358) (lf 125353386082382) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91882494582086001678942224) (lf 94564443078700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384981) (lf 1022401787874983958) (lf 14564384981) (lf 14564384981)) (node (lf 3326245) (lf 990896381692985366) (lf 3326245) (lf 3326245))) (node (node (lf 3825410069) (lf 963864884028997660) (lf 3825410069) (lf 3825410069)) (node (lf 34638307647519) (lf 119852807667764) (lf 34638307647519) (lf 34638307647519)) (node (lf 128108608413863) (lf 1044959920468590648) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 990900782423916606) (lf 3514795) (lf 3514795))) (node (node (lf 999886538786652302) (lf 126450682937372) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5973352521) (lf 117656066375734) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 7969687071156861091852) (lf 7449927727) (lf 7449927727)) (lf 116553869918215))) (node (node (node (lf 1646725) (lf 95666438127662) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 86869740732446) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369477) (lf 126452159610982) (lf 48933972369477) (lf 48933972369477)) (node (lf 14093884496544902529086) (lf 999889287162134548) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14026940559) (lf 119855693922394) (lf 14026940559) (lf 14026940559)) (node (lf 3557187605) (lf 94566456721452) (lf 3557187605) (lf 3557187605)) (node (lf 122610245066907) (lf 1022421579353014298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227961) (lf 999903581216161818) (lf 3227961) (lf 3227961))) (node (node (lf 50031738740763) (lf 3624304668) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 112155421147188) (lf 14161584323) (lf 14161584323)) (node (lf 1049465172316979368) (lf 124809335324742) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3285391) (lf 122060556255302) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 117656066375708) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 102262098214970) (lf 6107553867) (lf 6107553867)) (node (lf 958515) (lf 7674728317161321299980) (lf 958515) (lf 958515)) (lf 126452897726492))))))
set_option maxRecDepth 524288 in
private def p28171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc83f505180b641427cfc04b1f3d43560f489aaa1a7029c2d850d189f206721c1c3cb0a620e0c31550cf8b5209fc13e862b1f3711d423b803a8e5f16a42d380ad2079155e2ed85568d0b19c42f084430d0a3e6c39750cd87020f22809c5e301a23f4c80982baa19714cc2d4821f054543261fd844b0885431e235849ca18b11dc86050c3834606b46f050c189c6131285fc63d08da18aa015c0750056087a85ec0270052066a843c52b0bbe192c85e479da10e1e7285ec2270aad42ee1ff8fa0a17311a4278472d8f0e1cb285bc2fd0c5542d611f8d3aa14f429c03750b3857a0b0419c50b180de429c05d476d808e012c24e84cb0a491cae3b687950e5542be26f84be8ecf1e1c3b345558bb6155234ac7930d2a01ba369c73303ea1c2c36947658eca1e543d0509d83f2427426c50ad8e821af63cb86bc8f1b1e7c3c6860ca15707d484dd09b0d811ace3cc86b2959f0cfc56750a995860cfc56a50a7a1321a4a852c6cf03f5428e085813ca00305b40a4469fa0021a7a37ac7950de9428631b878f8f2a1e3c30647438f261d0a84fc6cb0d4f1e5c353509d8e86426e3c986cea04b192425490250aa942663cc869e920f0c3c80549039206241c046509789b61a5e03786970e891b663a187930e6119ee3c986d8833f05cc046419d833e00bc0ce44a19f4218c42c2867a8933126430984a0a12b41fc28485b108f611e413a82710075424e1c1837d092d424617d82f92085423e33a83570eb941f6326907c8e7b1e5439e508d8ebe1cba845c10501191c1e38687068edf1e1c3b750898cea05fc27950878f3e1d62842c79b0e4f1ea439350278a56409a841c6430bb619f2840c0fd01b941fe2d386250a1141f609c8312a0f70edc2aa503f8e9640fa83cc61505f2125c1cc803aa0ef171c0598fbca0eb0e9421d5073835e3a5a824c3f101193e66201846d0a1a14227cbc6791f2e0cdc7cc82f905f64122363c7970d8d41c6368906f8d2e01ba7cbc6790b5e09f413f8f96a0db1b3c37fc7930dfd1c0e3aa8702a0d71754347477d8baa19f22c9c77d0b25411633c862905f20bec822850a8d131a243ce5069889a17c2816c67307fa170c81650678cf209e41b38334a03709e42d84749874a10ca347c6730e9640fc3a4867d0d1e17dc80d50658f521d2281fc67309e613c42c5903e8d0719c434150638cf209fc0cb8336a0c317843414fbf9f7e1c9a3d3c1391dc11d7632386808e9719bc3d387ab0d1e1a243cd874b20c11a2e345875ca01301bc804831ea0c313cc27885850bfa19ea82fc11902a141762ea86470cf9416e26684aaa0b306ac6fe505788de11c401d44c78cf2064c81d44c1898e186c260467f8bc619c432383610cfd4156338867b0dd619c432185db0cfd15662958558a0a70964129854aa0a314bc29982348ef71dec33e47798d1e1de42c947518d161d42827c5c31f6719c4826867b0f361a3c3a487a71f6541361ff85e10ce217dc2fe867d08ba13ba825c79f0e9541262049044a08f02ac0ca9045880e00ea821c405080200ea22ec45d0e95410601b819aa05340a43d6503f8c0619f281ec5310a6600ea81dc4730a2e142a81cc6450cf940de3d187238f0e1c8a81ac5ef20671e743cf8782a0633e743c04fed8b9a3fb2817c3fd0ce240b63d586890e961e9c347879b0cf617f4277502b8ce219fa80ac52d0b963fb2375d0150f4d1a3634686eaa0531e543b642b784d20b5c15b5027876e1562812c76f0f0e1cfa811c5930e9e1e1c3be50218b0e16442f882ad0885407e2db901d8cde19ea33ec6710cf9406e3cd867aa03313bc20a871f8e921ea438f50178e9240563d4879a8dd31e1c37450138dd21e1c3d7501181c6038401780810295403e11985e7046d403602d82330bce3f62805c31d00de402638086978efe1a5a803c37d07914016024825303fe087a0fbc15d021a04a40fb90038d6640063cc86cc831311cc2824187831200440c34fff81de07ca7fec117022a18aa7fdc0470c7a04da7fcc3e708b53fde30e8629097d3fd629785610b613fce0ff821c9fe3095412982a09fdf17242bf4fed8cf209cc2d84feb8a0216c27f4c11302de04c27f3c26f0b9a100c2d844b9897212dc3154fe587ce117a7f1c05d07d602327f0c0451fb93f7e236819a9fbb044c0984fdb818603142e682a08187011406146d78f321b5a011c05b00453f66129805b03fe08da011c237004602327ebc0150012000403783b90d221c5e3cb87169fab0c84191808c9fa719c432383630d093f461fa808c9f9f064c7e6c3691f713f2e08881349f93119426684a89f8f06340c8803a9f8b11cc33b850b080e0f227e1c67105ee191c1948fab0cfd3f067d885249f7f1ea43ab445d8d121eaa22bc457010a11727dec44b1f770fec20a4f959f2a142a7dcc67904e60cd27d6cfad18fd3ea629486370b823ea27dbc4cd0a49152629685489f6b19dc20185089f6719c42f083ff0cfa180c2774fb19f3a1d5a7d7c52d074a153a7d6cbc70696287a7d5c7ab0e0b1e7c3824fa9841e14fa7d3c44b0a493e9633887490e961a3c344879b0f5619ec2c0867c8ef7164c3d5879f0ef53e8e17c82369f4319cc23384ee9f3f0df41f2863b0c7a0eaa7cec7a90f4d3e6e34587b09f33142431483369f2f14247cac47908f600ea7c9c38107993e461fd83b70881) (ReplayFast.packedGroup 6 0x45ca8c2c1b50a3d1d7610786370a7918161b1875c8b1b0d7434186810b1a1814194518386ca178c34151818cba158a8bfc26f059d45f613785b0a2d3170c8b44af38b7a1714579517b871614fa8bcc22720f945de37f831ea2eb407437586808e6f1cdc3d5517381a2111a8b8d0cf066d414e31d9052a2df163c277473b8e6e1cea8b6c64f0ad12cf67e9916d0bc62cf28b6c5e11fa53e963198fa5207d45ae0b48148a2d3171456d5167a052421a8b2c52b0c961e3a8b1c34b179945861aa8c1aa2bf05ec3a58680a2bb09fc19a508982fe0ca42c89088a2b703442f282b88e13160c80e46b58e121ad4094515982a2417c08d8332a0e341c40f951578d2a1aaa8aac0d10bca4322326c1390c9a416e232905aa2a716bc152515187fe03442f28442a29f05b40a7514da29a2f2c19e8c18a29b0d2c1a28b78a297452c1a5834715f5452e5e5834d157d452604283a8a28f162433e514588d6126a8a1c399092d450677781bd1ca944fe2f090610382432289ec5cb0a9d43562368f990a1a065c8094be184e60cc252dca5b21aa2f8289dc5bd0c5e407289cc0a501c544de13f9056a26b027c061512b88ce44aa829c64f20a544ce2ba90da86ff0dfc1d3513186ce43f2892cfa509de16142c59124a25718c42508fa509de1eac89547598eb21d5c3448f9d225f40742c0867ca25b3e74277912b8b1619f2894c03105f9449e2b583b10ac5414e2ba9052a24b19f488ec7ab0d124072829c5630ace16542f39053223a08ca891c46d092d44862f38562a23f080c10d511d83fe152a88dc37d078d431686f844b218a1e9288cc46b092d445e370838ea22b09641195113a09613ba888c63121bd443e1c6870b00dd4436344873a874317241d08548a2171e343d5460d8ea21832884c0a301b5441e08c910582d60522881c2650afd44063798692a1ff05bc09850fd84f20cc287dc0a301c543e62ca8548a1b7172486d50f79ffa04c287ac6930de60b82879c1ed201543c612882430aad43be236850d074a125a250d04b0d121282876c6bd0d0d1d262e48748a1d7028c84050e981460372873c11903310ba617482e70119439628690e388da140a870c2f50651437e2e1901ca1bb172431f90db874a15223c5c44b0f15436680b901ca19703fc07050c58d161492860c3fd09dd42fe126900aa173098c2bf50b387fe13ba858c2ed05d60232851c1190291425634986f305c541ee2e19054a0f311cc281502f84da0ca2812c0fd01c140861be83caa033058c8054fa187fa3e82809c2fb20f1404601e90b09fb719dc84a4fc58bca40827e1c67320313e5629690ca9f2314ac81244a18cde12820fbc1a303ed1ea633b8f948f3f01147ed479986be404a3cbc64920f51e562db902e8f2701747e2479186ae3f0a3c5c5dd1f21155e29585568f0f050c86247858cee42fa3bfc67921651dde02890a28aab14ac2aa47758ce242e23b9c65121810ade2ec82b68ec70164808475d8ce21d7229dc5290a7504a601f812884270104109421580820852108c04104210e3e021838e871b010c1c6439180860e4205cc03d017102d601e80b4816f00f405b40bb807a02ea09fc051027d04f6028813c828301440a0413b80a204ea069c04f01a5035602780d48457014c115422980a608a2096c03f02590e4e0218392845b014c116412b807e04aa1ddc05507750ee602a83b8877b01541de46818ce21a02390c79f0e411cde3cf87368ebf1e7c3b146998f521a62388c77f0e211b9e3bf86e68db71dfc36d46a38efe1a8a378c77f0de11ab63bf86ac8e371dfc38d470d8f261dca372c7930dc91b063c986c08d6b1e4c35a46f98e1a1be2392c75f0e49164e3c385928e731e1c3c247158f2a1ce2385c70b0e291d5638587768e8f1c2c3a347338e161cca38ec70b0e391c3e3aa87748de71d5437946dd8eaa1b7200ec79900391b863cc870e8d371e5c370460d8f22183234cc78b0c1901be34d806e8d271a6403746918d2601ba343c69100dd0076343801ca0c319c483043298cea0ca2279c67309e513be33984ee89e319cc27844f58ce613d229ec5290a7914fe294853ea19b0174866500180b24002840c05721014036129900ca01f016c80750538a5a414a803c05d200d417e02c905ea1af178481c503b8cee40ea0c4c67703113fce1298ff29fd3011c7f44fdd808e3f727f0c16f1fc108ce02d8232846b016c11a423780b608da11dc05b04750f2e02e83ca879b01741e643c980ba0f221e3c05d078d3e4e02e8f928473016c11c421d809208727d1c05b1f45141e33b85068a0b19dc28243398cf20ce2285c6770a15140e33b85028a1319dc28440c9808a0322062c0450189082e299820a870b14c41c24135808e04d2098c0470261037e02b80de81c7015c07145698a5e15a27e5c0471f95052e02c814a829b01640a6415180b205420a7c059029d038602b80e081b7015c06d40dd80ae0372063c045018d032e02280ca8267011c099414980b2052209bc047026d152e296854a8a9b14b42a645678a5e159a2b2c52f0ac9158e29785628437012410d42238092088a10fc049043d088602482208753012c1d443a780960e9a1d6c04b07590eae02583aa875f012c1d743318cf20cc2199c67906650cd633c8334866f19e419b454f8a5a153a7ccc6771f3100ae024802aa0ff)) (q (ReplayFast.packedGroup 6 0x15b44f652778a5a14bc4c989910ada263a8e9c3ed23a549d61828cd6a4e701cc7ee5271994206b466b526fa4be19b2487cd170a72353a484cca1035a069466b92371a152416296852f120a24242b6890ea3cf040c8f35101a2020b72936d005059911660818458a4d706440c6903ca4d3097410f526782ba09148fa52659b02366c2528cf4a4c7044c930c09d2079497e296852f24bb0224043857e89e70ffc279525b87ea4966082845e8d2f1a5c26a52578b2a16741675255840e0bf2929d005248e49462e58548a49f0444098524d86fa0eaa925c257046d492608881690299491e0ff821aa48b0404061524385f209f419852418a9e097c2a4523f8292131c0a64b3188a2113c59850d59f32143486a523d8b920e6c2a7523b8b9a0a9a91cc19722b9435601286290c2a43541cc849f246f05c47ee51818c9e460431552358cb2198431541e780b2015c0f344a9895225e2918c193208a48c2919d22f066d48c60c9922f067141163149044a45f16bc13e827f0f5148b609c8ef08e4b0e2c392522b8c8e40aa914c4030a05489e24e842d0935449632284692249489627a87510f62435a911c46924411e5e2958796a443407480b90b2a43f113c1ff85d70b6e40743d1879b0e5a419422181b909e512a6254897ca43b05ac0a750458a161024822521b88e612fa852c695214948662e582a4895312a44ba4b09898e064c2d7833889532c242ea867d0f561a24254897aa42f064c1995213889e0ffc220520f880640ea7d7c63f1f5d483607882dd016a1da684c86ec8e4b14ec20787250ed146be12f8222a26f0fc41d450db8aea19b259bc3b721ae1ebc595c72d08812ca61c3840e964717542dc84510bd92c6e2b582d50bdd2c3e2b590dc961b0a8415382ed01892c2e3149201226e0cda583c39907092c1632785e895530d2c587496f8ebe1e0a3cacf9d205512a625490df0bee1e54319896f068a2c0c1a68b0d15523f3c0f48a328f2b17543ca867c90cb1724219843b0a92040c2be857b011912a625485b710ca18f480e862f0c662c4458290ef161a3ecc5834b098c8e25c2433c61b0cd921962db920e895316dc37c8b09166e483426585d509522194433901f0bfa17dc317863316160d144b74b0b8c7a132c5928b292266436c33e8b2b0ad61ebc3d6876f0e7a155c25583111631219e59183571635219686f85f70baa2192254d20d09962cec25485d516162c143228865a35e3ec433e44a9966e0d4459d920d099616dc2ea92130d1e40740bb85fd0bee18bc9008335066619f42d7827f0c520bec3d6886716162194588803b0e7a12a41d283b10709484e59d921303d22c34519921583263e62909cb3b12dd4846818867c967716dc319901c966f132c59b85d50d061ec434591af0c7a16dc80e85250c5e18cc2278b051676199486d51af88a214925a0c3a5093d2cde90684cb0b6e1be45a085b70df246bc3d8868b0a4a113c59b520f8df22c22906c5b70df2137c584d01d0c662c22905d0310bd91be6318901c8cc7421c11387710df20c4a32dc6630cb618aa0a1c035005e050c8d2520981d206e40f95207829a481608e811b0c55480e13b82310bce0b328b6c5950b4610da21ed16d0afd10d621e859b08691076218841d0b611b4e07b86d308a5480617c827d066d47fe38186b8a3bf0f441bd812b23be0e328fec2c922f908ae2a9822aa3f7172c2a551f981ee1b3c0fa81b5236d47de35e869b027608a40da82ab01b547d6077803d00a2042c34886b323e706b409551f1821a068c095406d87d601b28f7c71d0d8947b604080c4a3d701540288ee685bf1a4c37982dea3d3041423051e7884e11828f2c10308bd478e09d80170451439620190e4a3c316542d18438a2fb17348be51df8e161aea8eec08b0106117a8edc48d100140d62db9034a3b30f5c34a4429883210a42d851d784920104028815920dd47560b0810b094a04fa8e9c103084611628e8c5470755473e08f862aa39b042c09546dd8406087a2a2c545043d1a96129823280db157c1e4406b80d601a403682110dba1ae435291cb8252004405a51c98c76152a8e3c55f0afd47160898132a38703fc22d51c1813a03128dfd0990d5146f6040845ea37704a48cc813ca373123409946c9821e061409e86c10d9146de04d80fb01b946d612d821ea06b40d480e51b384ba0872824c04b209146c623984c2a35f191434051ad8b0240aa8d5c6c1027546a601f8043008239da8d3c3df1b2d3d167a285231e8146967cd84c2a0430f9481051a383fa08428d0c297043946161d58432a2e718bc82a515b86c6191c8ba46858d0a455663a8a1106962eea342d18509f206d48338a5b0d0a2cf60f48a26900305c409b479985f60cda342cb3d0f561a243d7872d0dd2191c1b181e903da07ac5128801100a27844bc915501a2273c28689f10c6240742c385850b8a456c3cc91730d0a09041e99094a33f1334093919d88ca120a8cdc12923331acc35f5197813a066a8cac0a30335464e07d80caa323178c815516585e645928c7c33905f605428c6c24b20dd45ee2df917aa3171a8c35b5189a0de1d1426b50cfa19e0cc25ffc11902952fe6301858b09dd1e96134915a8ea71ec43d286830d0216042fb901c8e0f2ffc2258bf88b1b1d4c3a887070f6216328c3c081026545ce4f089790bc2) (ReplayFast.packedGroup 6 0x4e92855c10f215548262cb92d4828701ec0a151f582ae47d28b5c16324112cde088916a8cc7178459b464b8c96198a0fbc03f03ed48ae2ea922aa60f057c983536981da4da2982c0f126094c560769314a613056c98451a3847e468a94ec165253949860229260a5fb03f497e51f382ba47ca115c24504554d6e12f935a8a8b097c2a24405880a4de298cc3f126314d4e12c93529f2b165c7ca4d4d8b2e3532969c1a525a54c460b781328f2f17743cb51a184b64682878c64321e145a62db9168a26718ec8994af38b6e2bca877c63f21dd155e32185568f0f19443c3477782aa1dda2aac6430aa94bfe04d9310a55b03f497f524d87ca4932940c0fb255944761f79280a01b07fc806500787ca401a7f9c0491fe539060de8e4084c34474915419f84c2067a9d8c25b04354ebe900833704f208ca9bac3a726ea0eaa9d6c63f0a99194e3298566a197075c86550d381fa037c97f90d284f709ec16490d2a7573e6428f53a981fe4e9e0e890e8a74b09440b38694a74704049bd53a181fa44220c2c001000606129cfd09926ed4e76081842723814e6e0dc92faa73316542d282a08de31bc436853978ca213229cac0ff01bd3f461318fd0a72702ac05485b0a72307fc352538f8f52065401d538d87f6103a9c5c3e707914e267ee849885a31a9c35e80d5002204ea165c2d10b4a0b2a9c3c52b0ba61de29c2c5070a1211cc29051cfa39e10ca9c1c21904154e0681e8f9f06fa18ac17c803aa6ff1e8c3b3853ea6fb14c429683aaa6f702740615379817e09d40564f7d84da1e4272ace551f0610fc7be51cf8b9a030c21a4f91876e15b47c850798a2e41e28ccc10b233147360aa91cc824304848e7537781224dda7d7c5c91f5d4dde07380b6a6eb17242a55373852a16c29b8c37b26754dbe0fe8228a6db010c1ec906ea6d70fa4046536981324c529b3c1a5007a03dc991c15726454d960eb91b6a6c741bc3a284d8a6b34d6409552c582064b129b0c0ff01b94d7e32f865724094d76182831e85531c0c18f429f853e1674154535b8a8e087a9acc6bb0e8e135a9abd1b722fd4d5601780c2a6a7157c11b535187ce0f1a9a7c4f90a1d4d361f883aaa6970fac1e553498436494410f5347885a031294ad29503e54d160949343a00607ca9a0c37d07ca0e9a99fc0f3081a02da99ec093016d4cee1e983b8a157055c0db90ab02794ce6132808ca5bf11b4284519982aa466496f506d83e641b418e533783a246da99ac11902994cce04d80fb01894cc6088814c906f20ec41b808ca65f02743cf532d822646e28ecc05523b14cae10182fca653007c013808ca63f4c7c09953279ffa04ca5ffc1cd17fd472e84c91caa64b47fc096532380a206dc838532182624c7e7fd8ffca63b194432783caa21f01541bd910ea6370fd423051f182ba47c204fc09f014216c25ffc4b117fd4c662a383a8a3a30fc48e85317856a034a923c253248d4c5621f80d4a5b700fc96d5313937a263c19f8a1a97ff05b45ff531181f6030a987c3f308c14c361c686e10e310af615e82c30b614c2e0e68bfea613129409e5307821a0c140945305851602e2961c24325854c0e1f5855f21994636020815b00a20f8c8c651b982e246e210ac23f03fa0852980c46b09be18f424e5199a33204aa003c71b20de001c1dc52ff814a0af406f511b87ca446a7e8c1051fa14bf615f82350062037a97dc09901a54be624a92789b6f06bc0d38db6a5ef06c40d38c8ca5ab16a429685331a9a0314041810125a94bd62528cf88ebf14f43af876aa5e732742918c9e9acb35942918d62a5e3028c81e52ef9a12148c68252e9834e3442930d2b324c135362d492e899cf35ac64b8d4d1a56339c128803d01de058c48352ed9aa6148c6aa52cba596345c1838ccca5d703a465c52e9854e4b3c15252e78c4a18441c38481093a27b2972c40d01e602ea971c30302be04a2970c15525bf042c09d52c386160c6295fd2bf1af20f646cb50b5a58642d469251a3860e468a96ec16502ba335296dd06f0d6e04aa96cc0fb0136036a96bc049008a0a9a96ac21f05414b4e07792d1812602d2967c52d0a6646d2966c30f19d14b2e1818301198d4b261818cc8a58f021c09b52c5884e0312961c24b048a344a960c0430082346a95fc3e107ba35ba95ec1af034e331295cd2b90d214aee07780f71939472e35991caa5731acc09652b7892610b41d652b5884e115a955c1af25554ace013807101894ac66cb85231b3d4abe029804f195d4ab604d80dea55706c464442df8bd60b7a954d2a91a96090469d52a9849e0914693490580a6241469d44af87d212ba953cd910a46366a952ccd50a46334a951c1a31a194a860d18d00a53f362c2f58d46a53b055c0ae8cef249e335294dc11302694a663a284daa52f3f740399262a49f05a492752958d961af409d52938a5a14cc93452919aa6353c2068c94a51f00bc062528d82ae04f2945c05500a233aa944c0c5005e04c2943c6190c4a14bc29883c909894a166c585231b314a0e296853304be087a8f6c09d23d94a06296853109160eaa7cac0790106040c0828f94895f14bc29884af07950b7e15882dea4ff426405a47c58f8a1f24046527d883e0fb41d45263808e498a93dcd2519ba0c146af527982de04da4f6c52d0a5e27b44f8439380de1c2c1c949ed93de))) (q (q (ReplayFast.packedGroup 6 0x5366322912aa9af175434154d588ce4882a69c56d0f2d1e7622786f90f3a3eda81bd0372821522e2b6948aa81f503c3a7534582ba4d12a68c361289d405e0bb9016a99f16dc37c53ed8806142a80bd3ed202e444290bc369242d533651c82d7145d2cfe2eb85d9167d40c6818902aa1cf028c87354cb87d20f2aa64c6510cd9482e2ea920b0ef9531e1c38496a183170c30185f721b243023a9d02d0ea61a043a8860321814ce61fa9338a98b112c7db54c38c6645d260bc44f0b6e14943ce901c96ef0ffc2f09112937f305c5bb89bea98318fc2a5478d85e618e43c644a18d0612843d554bf8a223e1aa5ec3dd01e252ee0b2824f20e12dde1a58b76a97311ac26f84c28bfb17f480e51e3806200d40d046e58e5a111a360c6c10dca478aa5bc09101a552d6315812109f60682a59c14f0292194490254b187de012c02b80fd033d52be0178081026152b623490b2a9574ef4a54c7652275529e37982dc82fb05f427954a5a14e4b4aa51c10b25b552861fe8592871f0f741c754098b9250229e8c27d27a1435601690d4828701cc0a1516b834e45aaa33c64528cd45ee31a917a8ab3190c2ac4c298b6e30a23aec5c10eb9527e1019268a70301749c0549d82ba4b6aa19d43301fa0792a48c5bf292128ee1aa8a3aa937168c281549986aa0d4c51d54978ad65232a48c38b292152563d187232921524e9e480c9081240eaa48c44b2719523e39c948d8bae113c2f6548b8ba617b2a44c353162d46ee08591baa0d316e4834548786fa0ea2a42c63f24a1520e22785f0a90317542f64add8b722b72a3fc76905b93f9e33b852f0bce3f9aa3ec44f185951ee1ab944ea8f306bc730547783fe4d6aa0dc5c3283551d633a85e304da164a276c60709da19d413585bb0b252b862258ae0a8e711445bf547181ea41c2a37c3ef093d50d6a1a9466a8db0e1c24f4abfa8da2afc19e8968a8db0cec1a089929f7709bc15045c78166171c7dd54698baa51a2a35c44f0a4951a62f08b90a8cf17848154b15867a2c52148c291053216c2a32c6ef05b93df62f18f7ca8833e6c821944100751e9616b87a4a43309cc90c458388ce160aa31c44d13b52a360be8a8ca8c31eac8d6c68922751e5617b83288b13046c0a84583a35a160c2c487952039517e2ca945ea32b07448ca545fa3c210ec1f6845ea8bb07348ac545b81020bbaa2cc2fb032a0ccaa2bc30d1ead515602c805703b9514e2908502a7b30b949ec53cd806a06625fec44d17f9449e1fd85ed224e110258dd20502a11cfe9e6873e831311cc2859453031109de13b8b1aa8a7100c28a545182d60532a27c5d504c1513694d813505f60cca584c1930a2e411458451ad8cde1e343c787ab0f4246b2a25c5e10cf951263ba903988ba40e2a23c5d5207145be339867d0f5a45bc3d55393a7260662a22c1b920e150661ff9418a887169415251ada35a4072a20d3e3287f0e6c1c245598bb6156297ec5b50b2530f612a92fc984f09541774b8f984e30f42268c7497072e0c5dd844d171d50f606493c901421422a1dc193286d50e64e6838b141950de28b8188a77f05a49df458d82fe1634278516f8f1e412c8b754318bc650c23cac7950f3550d622e90b2a86707940f080a301bd50c62f08b38a337042c0aa919aa1db43b409e542f8e721d6aa16c04b0092153a04fc09f019150ae2d3862aa8530f8c9b1452b88ca14aa58dc23116350e3e29c838ea84f18ec92048678c26219aa12c38b2719508e0c98334a84309e41b68334a83f193c2b1541d8c2a1874336541b87f6164aa0cc5e50b2515a602d805d0ad1505e2d782a28dcf08a437386c2846b022c11a42b7844e0ada15cc1b909de164415c53ffa13e07d28cdd19b027514ae29593fea51f020494754159ffa04d2a09c037007242daa08c44d2719503e3b78796a81b14ac2ee8592a81711cc315540980720e6c92054018bae5002a03c09d034150162068ea0a80703dc8555401889a17b29edc96f0bd93be677c929b1d1d4f6613793db27b2403415053ff8c921e3a9fac46727e94ff62cd85af054d4fee0248045053d30a62dc85b518514fe671d81bd1da1031e08080c69c83390476d53f782de47129fac3ff09e941a62eb9068a7e709e419a522fa45e411419b441b883610bc2d853ed88ce4fb29f8c65109854fbe0d781b11b894fb61fe84f4a7d7027c06253e992de17ba9f3c5650b2a168c21953e58c9e1592820c03320811d563aa8570a7c701741e2803aa7c3040c9bd53df8ada320a9eed0e905954ed69da8502a7b70a9499982caa7b30a94999917ea7af016402b81e4a7ab0b3484082d2a7a73fdc80084c8a7a30be49bc8338a79f48bc8228338a483153c920821aa1f343e42b153cd8ede15629e5c27906da0ce2889d03908d2444c3d553c9813a03229e3c6e90ded4f160b5814a9637179c1668b1b0ac94f0e2b585eea467064c91953c1814a0cda9dfc11102954ef62de862f0a794eee282850708f6102401d53b988f2101c28153b788063fb29dac6250b614ece13982a0a74b4de490051b58b9a48ec8da82a4a6f300c401a819a8ebf16d42b6875f26b315b484352e789964b9a432c63b10c945c633c9170a19f19e486750138c52404a130c5b704c105860b09358a21f0f4488751818a5e4602003c055000d0e0e02e83829f870ff47e152d587c6) (ReplayFast.packedGroup 6 0x55a463948bf917e4b04aa1955b03e24764a324aa18a5a192c346927526fe0d44640852f27be294c5508a6b2932349c9ab8a31041e2fac2b68aa4a6af192c1a8868d24ea4f7c53594991a4e167c2d4859726ad4f7e325868d24ea0d442cf85a90b2e0d541af8b2f1a4e4f7c9abc2e526ae0a8a9efc64b06a249d4346835f06aa2cbc693852f137e2df4296937f19022b5410793df17d54dfe60a835515394ba69f48b16a4f754e45e652758c4e192c1a885a9066140d62cf85a900ae016c1694d278b3e16a42978fd9259e0b323b8cd270d1a192c1a9835f056629ac65781d71a711d7e106868d0c9614b429795290ee20d4c60e89bf182a306c317875e97e3357c93d830d2ad52fb66af830b1a752fae68b8d2506164ef4689468d97d61a34aa94beb97e22fcc2978bed0a5a2fac2b694f69183174c81a48bf870e123c88e927526fd192e297864b17da14b45f58c810c3218445f8856d117e19b497489ae917f14bc3258bed17e214b45f5856d17ca2fcc45f88c10cca497ca7b83751fa23592a7bd4f70b52165cab754f78a5a53dc5f5556f85422b241a48b66aa7b14bc2998255046d54ee02385330a62028c089803a8247075409153e996a2083c55753bd8a5e14cc12c8236a2ef057c8bb464b8c9634ae3138d2b2262421e6a58bcf16fa0d144cb4d4b9a960d2c19e8c1c9a9728a419f89c49a572d6458b834b12f92d4e6718cf90aa633aa3b8c52d0a5e0b541728b5116b22d5c5a985bd2a764fa49de476b89be2002325c64b0a5e14cc155823b0a5a1dac1138d2b06ea1dc460a8c1d2a7a18bc106875f18351dc669385a90c4e0da419b8d4b0ee2324414681b112d91dc66408d290a5a14cc3b8822115860a246894d4b8c4e16a419b8c811a52165c1528771132e06bc6648b3724c6338c02b883b037a32ba3b8d29725911dae2978c8314460d2c5e4468d8b52189c1ba83308c9755bc6a5826d05ee0c942978533055608ec64085df044e192c8438d3b1a5234ac3b5877106ea0dbc382868d1a4e06d419482bb01ea043c8b580990d961a9c35e80d5251a0edca7a8d2eaadf14bc641852f068a288aa9ecd130b5214b42cb82a12a79352eab683452a6d3206aaf83732ae6352cab78353190234aa6a5cd4b0c4e16a41b983310a5a14bc60a89bf27bf15b460d4c81aade55cc113852f0b3e0ddc2d4955f06e60b3431383312aae352c64093df067e54e2ab9cd4b0a5a14bc5f58bed0ada2fc2ab8c3532aad55be6a5859f06ee16a4aaf8373059a2d4aaabc9bf044e2cba6a5c6270b520dcc198859f06ee557c16686670a5e34ec6a58d6b11020abc5978b2110fe0c9c1888d1119f2046481e809d2aae25f2aa8d55112d955b69ef8c8496a714b42978b5316ae15b45a8556ba49e33e2637cc6f2ad315b463b5567aac635ea8d3d1a707c60f846c351a7a34e367aab2c3d707aa367a93ec52d0a6249f2ab1cd970aa634c29bfc5bd0c5e4dfc89d556187ba0f8c6b8555f8a5e14cc925555d8a5e14c41e4555b9ada14e468e55598a7234842408cc6925f326464f848119112206460892f044e2202a9bd537144d4f7e296852f27bd555e0d88ca4aaab062c0c7903caa6754cc6a25489a9122df2aa9cbf316ce0cfc5ea50a9aaa242a457f5551aaa230741a689c4aaa30d0c1a08a28a6534ca4061554f835a069466255298a5a14cca94553daa9e54f45e7554fa1520d241a18b7caa9b489c1d4554b99be06f4655554999f633f41458c8caa8f09241268d14aa8b0e1c24e42e3849a03d417155439a2a14e469f554188460ea2259c52f0a6212cc1e5553f9a2614e4696448f891e54aa9efd3df18f954f663e820f15fd54e6296852f2a7154ee2ec85d316a554e65e2856d179154de296852f144615b450e52e9835e4ba466e932d1b5131162e985d7188954d607d808caa67332c2408d3eaa6314b4297952f810a020c2bf54f58a5e14c4a7a552d8c5e40d2a95c3ef26f954a612d821ca53f4a7c6d455279a4614e46b954a599323404077815d2949549600891f2a5e30464978552387e6117aa90cbcf1452049c62a551f81de05740d681f2aa0f541c3d5551d8b6e3eca2acd08320521562a8dc349069a1f12a8cc5cb0aea4722a8bc27f01be07727bfcf871cae10fc7bf522988e648a29cbc473272d54561fd8662a91f16f4841856d291e1ebaa89c3ff2225544621f8e1ea7774ee47e393baaa1f4234220550d80b201742645117a22e1a429e9c61d27a54dae02e936aa78f41f49e382baaa17047c0cd550982ee5122a83d04b09e5541606d910922b9540e0dc8e48a04f1924813542b8cee50ac28552fd8a524bf220bc1032635104620b858508211d96888876522f554061ab922aa9ff097c10e427d85f209f419c54fd873a127a813c5dd204d49061ce92408f3304d494d8798a817027401d51738b7a45ca395c6772815111e2ac872b088d53ee0f080a303c93fc67f88238a9f3003410851ada35a1e0aa7bc20d295553d61f583c8a9ab16f4a6a54a98b7a52a429d54f386b628e2a78cf9d0cfd44b6832912c88bb42ec22e944a87fb0ff488954ef86ca2972a76c36506c22502a75c341158d53a62e68432a9cf0d341a189b4a9cb16d4a4654e38b7a1be28cec4cd233953861ad8682a9bf04048e054dd8f5e460a39fc73f0959536e2b68554a06f16d41c590372221)) (q (ReplayFast.packedGroup 6 0x88480282831f2a34b416e82ab0562442465a46ff803645dc6a741738036353c36781731a36006c6a792cf1a7e09340af803f0a5a14bc29985312506087c6bc808b23b222fa116c15f063d05ce36786ff0247057c124935c8037048c116801b1a7e057438c88810d9e05cc397488181ea07cc1b98d6110d30704169cd75275232d20b9c01b1a7e093c07a815d02e600fc16986948037006c38cc22d024606b464c81c5a73a35ca00dc22d00361acc2968533038a3264022809d2342346c183815d02520424085903d00b233a20e2c01b213203bc0e28cb5012202d41419529051e346a0e2c1c5045a006c3598057014605740948109021640f467483b580f607240a442d391020ed20b9c05302e508b6680810d00361acc950815d0252071694983071a3505ceaaf8d2c8247006c36b8125007e189431385330a6235bc169955f1a5a014c06781731a7e09040ae822d1ac21c6415582b1196a015c43481c5008a03ec04d803b0246036a0e2c8692abe34b40b98d3f0482014c169803f19320714a52486982e634fcaaf8d2d007e014c00d86d7019e09040ae8d6f05a608b46b08719056232d41558771839e43ea38ccd6f17e20b4c87a422d8482014c1578bf121e90716296853305060a2c8d98d1a82e705cc65a81c51932024400d86d72abe34b4067805305a635bc84c803f02ba2d440d68d1b26ee08fc34a86cf0d5608b40e08c14845b035422581f4838b14cc29691a11a36557c696801b0dae1acc18391a30506491404e8d01021a06a40ae812882e7006c35980572526346c0ae8173008a026c81e8109060e06bc0944173aabe34b400d86d72526346c64c828f2345033e6b7852d0a6603e407680f31a7e32d464c91a1045a346c14191a28037557c01f8d2d00a62fac674815510d20ed4348801b01ee35ba00dc01b1a5a2fac674815510d200fc02983b50d22042c06781730ee1033e15580e50d7e0fcc1f38d711ada4c240da80cf01c232d200dcd2d17d633a40aa8869007e014c1da869101ee35bc0e28c9917d60ed46748d2d0dc61c640b983f307ce0fd46b88d6d1af21294115855300360eea0b9cd2d17d633a40aa8869007e014c35f83b50d221864313861f0a5e18440b98d71250e0e0c6b68c8123a905ce6968beb19d20554434803f00a61afc1da8691024a189430881731992128c27491e7093d33260858155027e32061888d6106e203d469f43b58a5e14c41e783b50cd635e41eb88bf879235b21dac3cf0c32189c30f852f0c2222fc6b841c59a5a2fac674815510d2014c01f83b5038922fe1ea9287117d0ed635480e50d220b4c07f8cb5037a52da169cc811add07166968beb19d20554434810b00a61afc01f859f0b520ddc69f8cc9196a0b4c6b082cd06224b840da81c522123402169ccc9196a03c434883cf0d7e1864313861f0a5e1844169813d09460e0c6ba8d6d03b60ed41d98a7a999303c435494b705a70b4c6ba4c8187be4afc3358d70982b0dc46b04bf18bd61cba5f5cd2d06ee34fc1208053007e199c6bc888102ba03d4348492d89760f32434c2450e5f199c6bc42d385a606f465a42d3836e4e9c680422980a609143484005999e54f4696852f000a4b3c1138d1b060a2642002c16304520014674422980b208a40238111207a24b45f5824300a62cdc39782d310d203a465a486981361dc60778c9885a72cdc0da8059008e044481e808f0486014c169953b013603646808c9910d2069483842d39ac20894029859f0b5232d4169877110d2455a397c1b500b214b429981d5039632d43978d0101d246845f8492d97d608a4023824300a6169c2d4852d0a660c3c1858ce91ac201640888b37207a06d40ea81cb015a32d468091a102c624b45f8d2fb2582455a5f5c52d0a5e0f3c85c83cf24b24afa496c0e901de32d464c81d50582026c07280da84534b3c114830b06ea3582440c3cf2ac20f5c37dc4b31ad908a6667815f0486346c0fe830504521a6c37d8318845b026c9224005800a0c3c121831c800b0c3c12180530c32189c30f852f0c221bec38086bd0d3622041168005002e04fc09d84a3037a06dc6ba8cb51a024ea46b780f720de0f3c4964b51aa520a0c550c1b1016924b61da88bf870635b2440c243061e08a23b8c52f0a66034c98b82ab047634b23afc0e901ea32c2346c1b7037232a2325c1a320e10c5e18b82ab1a550c5e299852d062e0884346864b0a5e08ec3b88d130ebe0c941a993e929111dc6299852d062e0884346864b19020c2c68b92e90a5e2204550868d0c960d442d486272ae2089c19c892d2aa91d7e2978533047614b418b822115421a343258351190216a43138d291a260c3467180590ebe0ce4927955519920c1444e475fa91222fc1078ad4862f1a3432583511902189c297853317c20c5c11d948916a22cbcaab8d29061a338c3b8875f0602344a5a8c64b0d1a0c5c1a983510c4e2f84a44833f16b122fe60a835316a10c5e325835105062a842cf85a90a5a165c29785330a62349c81a82e522fe0b3415180d9046e4ef4022803b01160f2445f831718fa0d2c50e48bf95421a343258c810a5e2f245ca927b1abe361418683b719f2051c5d543178a5e14cc2cf864b06a216a41668237047a4ef469382ab0d1a320430c861117e254dcab6866d17d60c5c487911d1aad0c5e18b88be97d7) (ReplayFast.packedGroup 6 0x1c660d78cd681db35d43648005125a340400b91c505be498c23e805d01da4acc2058719198633a464088da8e33017416f8d41234e4a1438c87330e8e136c6c38cbb1afa10fc229471980ba016c02682df1a82469c942852f0e324aa403787b30f6e1ed465895668e330b7c6a0852d0a66468438c4d019aea001449686c9234e4a146bc9293253a04dc927847d20a2340481a8d109a03001449691a71a0242b43a184db19de3484028804104961a52856c6cf03ea06dc34691f919d9414694e91a7250a00146d481a7206b14bc6848cfb19be010412580510d2e128c25290211a05349e0d38d0a827f016409f4d01800a24b48d3804b0a6614c46cf8d0102ca01640888d270076026c6614d798d92333a680c0050a5e33e468090ab094640826bac005125a1b248d392850c4a14b429986110112021c0a9937d08fa126c927821f1b521c666cc8d230e3233c2364c0050a5e401c36446d987be114c36c84d48d9335fc6cc83d500aa05942968531000a0fc49a6847d0d9224b494292831a460104664823d20de1a5c36884a317e207e40da93be999314b46644d7383724da26b8c3d5214935be07a80ef192535b66a08691213202dc6504d61aaca35f41f18d849a8305940ab8cee996317ac658843f1a81353e02a80531a5d34fe5f88d7e9a5b05940b18d549a57010401e8c8e9a4f013c002852f0372349c0fa82ab0d961b4435390071a5641bc0208d1f26d23472695c23d20a242d2693c1b927fe4e6a68dc0f725d51b4e21f86d2998f00fc0208cc69a0334446cb8cf9280633a66cf92f51b09333e30886190cd93326297857e996b102c1d64c9984820a34158920c9903365c21f8d84982b401c6bd415582aa528a5f8cd99094a33c25f5c6250a5a14c430883ad07520fbc24d4b51885a1442496c52d0a620fb4aa048bf9b2210fc6c048818c5e52a2434c52d0a6202742169149268d0b7e02c811905bd1cbe1f2955c8dff14b429790b88d93189429685310c220fc4aa6934c87ef2cdc262422da6fa02240994173a37e02d207cd39f0d9903b630c862500b2017426240059aea03b40028ccf01f233a40b4811102e6001466780f9249233a20b9c517029103e637f8d7102ca35d40768d7309f2340407c84eb02e60fdc116955d1ada12944fb86c90a46023c0498d6f258a32621fbc4eb094621a43648099196908b637f80f907ee0fd411643f7879e1bfc6b88d7501da35cc27c8d010a5e14c46b785230e5e0f341fb486989d6128c28b86c9236e024c64c46ff800a333c8ed8d7281f335cc07c80ed1aea001466786190c2213e468086ff2372069464c8427020643fc98d866c8dff35d407684f91a0203e401792c5034a32621dac48d0a2903e66b98d7501da13e468083b51ade03dc0028ccf0dfe35c40b283df01f21cbc9278ce88e5f05940b9810f0e5e20fe26c90ad25191cbe2978531094612949a58d6c81f335c40028ccf0c3218446bc866d01f24a4c93c8ce91a3611f438cd18d25311bfe00291db199d0ed66b78005199e148c8ed8d708637109c28a4173800a333c0db81bd1a02005c65a413f822240f2076c0ed062e04fc0028ccf02e608b60028ccf0c3216a431386110cda557c1b98fe9249e34b419b8d611a0233a40e2c3270622266209fc52f0cca199c6b88d4f02ce033c6b783df01ee148c3fa87f1214a283c8789029210503b6076813f0c3218443368005199e05ce0058d72827f0014667816f1fba069c68040f9800a493c66740ed9aea001466786190c4a14b429786650cce35c46a78167019e35bc1ef80ed1a7e42e41f58519249e1312076cd6f1aea14bc298824d01f204fc076805500a235b44968ce8827f4a0c96040ed800a333c80593bd1a5a493c96640cfaa6201ae1fa845e8037109c288401780ae54ea005c48d0a1d001600581af0009002e00d8d4f049a092469f92cf1a3500160358d6f0036353c0af800519d2042c0e281290d6e002c36d80ce8017042c0288d6f0036353c0af803f0a5e14c435886b70d7a41bc1e792bf07a635b41e584a3027e0c3c9de8d2c800b01ac6b7801b1a9e057c092803f00b205cc07687010d6e03dc0058cb5009e1a4436b822d1a360c1498381291a02042400b821105be32641458d3f000a0c6a16fc5330a620114a05422d80d635bc07b8173001632d400d92cf1a7e013c6a7815f007e14b42999005250608846968d7905060b7a005c0ed0d6e016400d8d4f02be002c68d804925e2340408683030251002e07686b7045a34fc0358d6f01ee05cc02c801b1a9e057c01f8305260e04a4680800b002e4bc434880450dae32641458210845b016400d8d4f02be4b3c68d8305260e04a46808109076a4bc2076c06b1ade1b6c11680cf81f203b40678d3f196a34b437dc255057e4142116c03f00d635bc0b9801b1a9e057c83780531a5a006c6a7852d200a346c18287c682e70f3c1ef83d30df635c2035c06b1a02043400d8d4f02be071409486b90e0605cc00d822d1a9d0b4e04980f10169071600d83031a9d01ae03580e905a501ae00d8d4f02e60c0c03541738a5a14bc11e82511af20fd42bf406b8036353c0af817303e621a46b081b50dfe1a84377871906ea006c68d8d4f02be34fc0e2806b27c23262035c03f051602d48e5883f002601ac34841c58b52165c0e282a28e3314b429992cf1a7e)))) (q (q (q (ReplayFast.packedGroup 6 0xc5435386d309b6114c348806f21321ccc34e845519a2340c24993f688ab49f436c849302de095c8e284550bd60ddc67e46d999a6331422a843f0bd6329c66c8ccb01fa4e9a229c3cf02ca0c5426d806f0e66114a369c00524fa14b429892b7085a334c668843f2666329a353c0d9000a49f48d38ccf045a1cbc1e781650a5a14c401f806f0d2a1ccc36781fb08a610b41d6847d212d114e002927d193a11542f58377192507ee0d681fa800f0f3c0b28315000a49f4025852d0a62001c23e937d075a01dc044842d2576136c348806f21321ccc2298d7b193a1a7412b8d05035a02dc9bb8fd7197212949788cec8d3b069499e44db808200f43db43cfaabe353a003c165000a49f400383cf015a114c39884d58e86136a056c4a302ca001493e804b0b4e16a429685311af601542528d9119da05ac9858d0504ca334c95b813f0da602b2132c1a304c90f3e002927d077b039468d92bb01364d1a003c16509aa1d0438b800701ee03d468d8d7b1a860ef437d9562800f13543a286d9000e35ea116c0050a5e401c00280d924fa365c07b92b102ca469c29685311b0a01541e78ca5007a08b4348869521321b3c0fa81b50d3a4df41d68085081602dc9bb808f01ba330a34ec165000a036493e92b1079e32941168d9701ee469c6c28055007a1a5436781f5036a1a443598ccf08fa124c34b8cdd094633a48f9816b0212052a1e7cd8500aa001406c927d1b2e03dc9588165234e14b429892b7085a33741d6803f08fa1a5c3488ce90d660b7c8f88d1084cb043496d422d800a06b40d28cdd1a22124c089822c84af334c8e28d0481db06b400280d924fa03bc29792ef182a0434049803d0a5a14c402a91d925b61a8423e8cb5016d036600286250c2203b41e783ed26fa126c06c8ca1034a342c7f4826501b2095c0f781f10c4a184400283cf07da4df424d847d0a5e00f40d28d991b52355c68583e304a2005c65e804f00de1d1c26b9007249e34fa12bc0d90c4a184400283cf07da4df424d847d04ae00f407781a51b32342c0b280171fd232f46ab804f04ca36a41f18251212d099606c86250c2200141e783ed26fa126c0d28d0b002e32f40488fe91aae03bc29685310752102c37f93bd2506351c69a95471a460ac4145947f2609095e0768ca081b30f3c00283ed01b214b429791dd0afd044634f80ba81b3095c0b2852d0a6200141e783ed0752102c312861126fa126c076852f0a66236c6b789d5046e08f46508d4701b24a1c8108d6125161ed400b869c81b303b41e7852d0a6200141f683a904ae18444ea8ca10a5e3f646958533046e08f4043823b11b635bc0b2840b0c4a4df424d804b022204fc0a4808f01b202dc353826493ab236c0768ca1255203b46b7825702ca14b42988005079e0fb41d4840b0c4a18449be849b009614bc299803d13aa4a1c8108d611a9e1a448089099050602dc9bb808f012627bc81e8113044255224f7c0571979236ea9e80ed11b63284a9e825702ca14b42988005079e0fb41d4840b0c4a18449be849b0a5e00f407789d5250e40846b08d4f0d22426405b9377012632f400b8d0a93ab03bc01e8165000a012c09f808f016e42646d48d3507c608a2132c265214d236e2968533047a087c85a47b5807a14b4808869505060a2c3508ff3267a33ea353c52f00aa013c8038cb68d3b00f4296869520221a84141828b26ee3fcc6564265800a14bc8038d6084af14b42988005079e0fb41d4840b0c4a18449be849b01da327c07787b50d3a1a9c12b86ff1a8a099465d80ef277a34cc15894b7036a06f446d4265879e00141f682570c4a18449be849b0a5a14c41d4840b01da327c07787b521321b3402b80ff002e34244ea8fff02a634b4132904893ab06d40db88db966e33ba12bc6250c2200141e783ed26fa126c29685310752102c0768c9f01de1ed484c872f007a367c12b8d611a664a7411447b5816e4ddc0498cbb002e342212bc3cf01da327c3978d611b3e35f402a80ef007a14b4298800507da0ea420586250c224df424d82571976005c37d8d091a8a024c127924f1ad9095e077803d0a5e14cc9bb86a1046e08f412b8d2d23b11cbe3978004879f36646c580f7000a14b4298859701da169c21c83a907ca0f3c1d6847d17d64a140b287b509aa1d143a186cf11b627546508d7f007a069402a8d0b20de3fa41288d5693ab03dc0fd48db800a14b429885970b4e10e41d483f11b511ed66c580050a5a14c42cb80ed0b4e10e41d483e507e20f3c0458089075a11f45f58da90f6a09446ab852f0a664a4c11b90b48f6f323c9498c948f6b128c3db852d0a661ed410f8d2a8f6f4cc494547b582ca03dc94290968da7128c2528ced1b22075c9df40ed800a24b407686c981ee362a076c6c901da36a22b7c9e713de0edc4ea40ed8f6a14b400286250c2203b424d924d25ba24b436491a7250a18646cc8cd71afe00fc02a86d31a160b7c2628bf10add1b4e29680050c4a1844076849b249a35fc4968d8b0f6a2fac20592dd1aea1b248d392850f6e236c2518da30da632f40eb814e8da706e436948db800a24b494286c9234e03b496e87b51b1614b43128611093649346bf88db09b2366246dc7410e861a9c8fc8d73197915be296852f13f615bc4fc47b799e22fc485547b581da1c623d9cd0b0346335a2b7c56f26c5) (ReplayFast.packedGroup 6 0x350c04d92c51a8d001600280ed000e07ec6b74007800a001c88e952b08fa123c5f5840b03ea0364650822d1a1601bc6788bff1b4501be0028007223a08746d4806f01b232840fa952b08fa47d41eb80b680df0014003911d01da351c03782290cd636a2037c24f04a2092c0378d3c816f03640fa8005000e44742478beb081654ac23e80b7045a328c2578c9a816f0014003848f223a036493880b70d7e165c5f585a7087207d4205952b08fa14bc0968257021647340de86b7251a1a8c25193772042326a12bc005000e0fbc12b8d81096633d212bc4af19d62ffc68140d9800a001ca95847d03ea24b412b82df062a47c435b80d9016e1aa488e83ef096635fc02a816d00b2057401f804b1b160f4c6b9906f197a08f4a9a4257800a24b40fa815d007e03b4003911d075a1adc6c58d4719e201446d184af1afe0f4c12b906e875b07d400280072a5611f488e8cf1035e473212bc52d0a6608f4123821f1a4502de00280072a5611f40fa86b323e244742478beb081602dc8e68257062a0b7c6784315800a001c88e8d0a84af0014003911d194102de84c86b32a4a02da114c23d000a001ca95824d0482357c694953100b6139c824421d8cca001a096c007000a14bc10e9007025a340a10eccb7095e3302096c52f200e4ea46c040ed825a0014003911d091e2fac205952b08fa07d465080ef0e5e35fc076821d1a1503b60028007223a04b465080ef07de123c5f586ff1b5207d40ae803f01da102c1eb8257197a4ddc350909923b208a41288d352abe355a12bc005000e44741f7812d0dfe36a465081f52a5611f402580570df64bc469a926719e108b6077821da3e2462c34e412d820214cc29691a1000a24b4076800707de012c0fa812d2962067c02e805b009a016468d815d000a001c88e852f1afe087468f8cb919da0c1c0de91bb112a0edc444421d800a001ca95847d223a0f4c6918cf11a6a08fc0aa412d83ea05740028007091e14cc29691a1198e03b4a95847d223a4b2c09686b7043a08b46918d571b4609242578d7f00aa0f4c837422d800a001c496911d1b15087600281fb925a001c88e86c883eb0014003848f223a335a076c005000e4474247871881b30014003911d091e1eca003c005000e0fc4297852d2172001400383f10a5a14bc88181f5000a036493e852d0a62001c1f883a9085a4aec9a6840b092615ac29781fb1b0e335464f8d551a66351401f81ad049a014c10e80ed07a6401c6be421d941a220450941fb800a036493e800707e207d42968531075210b495d934d09264b7423e81fb043a08b41ef8cc9047a097c3978cc71a9e425a116cc9d035a334a10ec523254a06b464e41fb800a036493e80070ad614b410e8881141a07ec116421d800a036493e8a13043a08b62918d4283f7001406c927d0a5a14c400383f1075210b495d840b269a14bc3fd8a0d0ff207ea10ec00501b249f42968531000e0fc41d4842d2576102c9a6852f101a202450981fb8a46354c64e824d01da0f5460a41f5a77a001a056c52d0a664aa48d090b480df4a4c68a4019aabe4aa2003c007199e4a4caaf90b4800f333c00280d924fa469c2968531000e361c00c8493256e05bc64f91c51a124d9c7e58cee8033001c3978d7d0032001406c927d1b0e03dc6cf852d0a624b7466a803f23b21b3c037847d075a10b40fd8c9e80df001c66a92dd199e1cbc1e7800501b249f46c380f7234e0994684806f10d2327a037c007000a036493e91a725ba33546c380f7199e1cbc1e7803f0d221acc6cf8d7d23b21b3c00c81ad23ea47cc0fa8cef021206d48824019800e001406c927d234e14b429792a7015a327c00c9021249a12ec23e849319de47d49524019999e0c5405684db000e327c00280d924fa361c07b91a7079e35f400c840b01da4df40378d0926ce1a7467786a10d2a3f2c96e40ed800a036493e847d09264b749528691035a426405b801125b501be00280d924fa469c00380ad193e333c18a84db079e35f400c840b1b0e03dc29685330112022c1cf91c525ba4a9434881ad213202ec141821d051e348200cc00501b249f49538d8701ee14b429883ad075211f4249808925ba4a94348806f035a47d413290990e3a4b6c67792ef0022006498580b70946112c99d40ad800a036493e80071b0e03dc66791a70a5a14c495b842d25ba4a941d683a908fa02141f283cf04ca47049774007800a036493e83bd000e148c667800501b249f48d3872f079e08b40b2852d0a62095c01f869100de42643a380ed075a11f405684d681db001406c927d0e5e148c953816500961864312840b085a32740d680ed26ee13e465c805725e20744262851a84af001c2918ccf000a036493e91a70e5e0f3c0b283150a5a14c49528493256e05bc1d6825709b6327420584538d22426434e4007999e001406c927d234e1cbc2968531000e102c1d6845308aa0f3c0b2847d062a136c84b445581b2001493e91a7199e1cbc298852d000e102c1d6847d0926114c22a83a9011202141e7816510d24ccc062802f011e135401f82650d2a1a5c6818cab0d56128c252931519be06d40a544d582ca33446628ca71ae613543554455879e0594002927d015a334c01f869688a7001493e8d1b26664aea003c00501b249f41de80d9000a49f48d38ccf045a1cbc00383cf02ca)) (q (ReplayFast.packedGroup 6 0x24ea114c529214108761468f0c842b16cc2de85b7285a2482108c5b70f3907f631d913c83f7058c74641738ad6153447840638122039c0b994b680bf0f24264400d85ca4fea004c053009e47ac7668e21001a017c0fd8dd503fa018c2e48ff3014a3b0c77982111da60a2c42e8857001214e477584211dc5084607e8c2680c7013c71091eb00c63bac07f8ff880c7018c77980090421018e03181fd03f6375402f800d009e38840298ecd04b215042a18ee31d861034423828b1da603f4177421183fa07ec6ea885d11a602cc402406383fa07ec6ea80531d9a47ac7f980a51d863bcc004892311a614e403194871dc507f60fd8dd5001a014c76691eb0b9a172c0528ef303fa0f9c0318eeb0012234a0fec00d0b9617340278e2123d6521c77181fd23863baa0fed1eb00a63b3400685cb014a3bcc2e681fb1baa002420688d283f7017c02792811c41029612c83eb238d018e1f383e51dd61034771405f809e38840298ecd057e00342ce805f1fb2018c14f80fb01361e7a031c0531d9a017c7ec8ec3009e388415f8ed300c60a2c97f8dd480c7017c42c886300a601542ac406187ca521a02fd1eb00a63b342af8ef3009e38842a882bf1da6003402f85eb1dd603fc1f3845b084a3bc202fc2ab00be018c03082e10dde1c342b9400d809e38840298ecd23d633dc67a800d01fe3bac05282c5058e0b2406b8ee10b624c0c779800914b624dc1b1882c814b013c710800d01fe3bac07d8dd501fa3b4c04180531d9a47ac1198239272208142af8ec305463bcc145800910b900360278e2100a63b348f58cf7001a0292004c0090bd63b4a052c0df006600c405280a71fea08d41e4400d809e38840298ecd23d633dc67a82c5057e0b1c164827b1da63b842d880dd26063bcc00691eb07020fe402687b911ca07ec0fe8f93046222e401d893706ae232c0c582fb279507f6027805300aa0f0c49489370bba111a0fdc7b9070243341e3823127c622e449b835703c2062c465400da3d617ac7f28eea8013014c766804f1c4233d467b91eb03f6014c766804f1c420afc12a80fd05de00241bb8eda80130a6c6ea804f1c420a0c004805f00c2003433d86a1154100360298ecd23d6003467b8cf503f60a0c14c8ec3060208420fdc2bf187a158486941f785620b720fac1b702ae4a520ebd09b03e5075624384910c55067e0cf89b2838b0a4c89a419f938a178431e863b138626d44de94e30f363e7433e813b8c8e2662096c5bf0e4903b628a93ed0a1d02de014813080d312048cc401d8c32189400e84c480cb00141c385392a7e243c1878ce0803b0f9c943400780d2039400280ef01d2001c00e92bb190e036437d8ca51922060464d837b0aa6019464580b7191a043c0db80ed077647bc94640ed8302326c2529523193d02de9d48ca280cb03bc00e80072576036465280e9190e1bec64881811936154c05b805725e2019205bc0050a5a14bc024891d0a72323a032c0ef003a001c0748c872576323437d8c9101b232942d48627066e019464b82c12196328a032c52f064e26fc2a981811935007600380f700ca039400285a90c4e14b429980452342007468d8d1f00ae026c37d903d1a62042405b85391b2e04ec0e28d05066e067c09f80ed025a334c6b186b9060e0c9c0dd870303ee28fc96181d71aa619ac95341c58a6614b48d08d1f24c6334c8d182832745067e07b801d19da001c68d86fb1a6216a43138d05066e069c0cf81c51ac5067e1609280827703dc00e8533000e14b48d08d1f1a361bec69881fd00ae011404d903d0212019403380e50daa1b6c35b812d19da47dc09d830f1ac60dc46a9412d808a067a05bc0f70a66001c29691a1003a347c68d86fb1a6207f402b8045013640f40848065016e358c09686d50db61adc09d8ced033f0b7c09f92bd19a60c1c094413b80ca019c072831123ed04b60fe806704260a0c92240b7800e0dc400e80f7000e346c37d8d310a6614b48d08d1f00ca019c2978d5306022f0410a86d70dfa0c6496182271ac60b04588401d803a001c06c8377199d0076074801d030232dc002800701b2330c299852d234232b429c804501ca14bc1f980b7195254f46578553123e067c659830f17cd02de1f9800501d200740c08cb706f6001c06c8cc30a6614b48d08cad0a720114072805902da023412a8caf0aa602dc389838f0816116205bc06900ce1c3c2b8401d803a001c04d80e501be0b949d1401d80ae011404d903d000e1bec06c85330a5a468402f80e50c4e14bc05b80df05560b043bf812d0302007409d8d1319f6347468c8553064e26fa00ec109000a169c312852f19be33846718ceb16a64b140fe837b045626fc284801d0dc506062978531271504ee096809b000e011409f9365257a336404d80050a72015c022903d02121bec183806502521adc36d82151a7104b6003809b01ca037c16082ab016e015c022903d02121bec06c85330a5a4684032806719f234ec6888d251ad604fc66e81a3025a04a4358869b26de0ddc5f6412d99ba14cc29691a1060e3492076c1d50582036a00ec005008614b429781fd0a7200740c08c6281b30fd437f40b7800e026c02b8045207a14cc29691a102124b1400386fb00ca019c0728d231a6a342c0fe81b701be0aac1608d67062201be373813a800f03d407b875f1ade) (ReplayFast.packedGroup 6 0xb5416b88610b9a008204bc5af086d01f600f800d10fe0b5416b93fb10c1011e00f889c804b524438f90ba80470ffc81190ba803f003403c8045009201f404b82d505de4ff400f89310046178c022804b004a244c49380470b6a1e042f8844908a223542e68436812f007c4988023012e0b5c9fd885e812f007c49880230bc6011c3c08097124e18ec024804b285a15342d993c2808f007c0238022812f16d448985f1089e239a023d4f11179008e00f800d10f90086a0b8436803f011c0108023012e007c006817310de51ec4354173808e05ca04bc62d0c6218bc10a88f0808f008c023827b04ae20f2023c045009209cc91d40238042011c011809706a20d841b288a9114620640fe88431f9e3ee480b88ac83fb0d244414097812e18cc00f944f06961f32011c00d004621da023c021003e00340b9887110e621bc888879b1f3a011a0b9c021003e05cc46288a10c6253420b9c35b068a00843ee801f0baa18c413087cc812f008400f8883111618c4a274047aa0221aa011c01f0baa008401185b70092012c3d787ab0e721a24a6788cf08a2437c16385ed0c5a05ca011c01f001a008c82e886a8047007c01085d50cfe16dc0228049114622a404b91110f461ce42f882d505ae0a7c4214021808e008c3cd8f9d003e00843be404780461e6c7ce801f288e19fc455804700964c02011c023003e012480f913b0c66221c7d788908167407c2fb877c804702cc00f85d503fa511c006804700964c0401141fd88a216dc006804900961ebc3d587390d1217b42f882c70ad60b549d693fb10f20b5c42a40b38fe60d2c446402390ea19fc455401f912e18cc00f90df0f363e74006887b0cfe22da010c00d008e012c322930110e9007e17088d1112e216c2e6833f119209cc96b400d8042007c011822b016600340fe912b109d07f600680b30456191c42140f38efa02e6375901e812b17541b182608043007c01186310456025480f879b1f3a008482e87cd024e220a04bc8b108a2228a04ac02103fa008a010c0b3001a216c059800d00f20114025807f041e2114201802108be10da010c0b3004200341078845012a011c02580b90a723a742128851012e3a6a05cc01f004618c411580b3203e1e8c39c800d0b6e52044288097889e212204ac01f046a16dc11580210cee008c318847d0556011c022804b203e1e8c3cd8739012a32246e085150806025c05c8dc529021974224821522da45f442a40b9808a011c11a807900fe17ac22f8dbe812f007c11a85b70456175402380450092012c6dd85ef05ca15ac42a863b0a9902567ce85d50ce20afc2f785f107c2092c079809501721a8438690830ae102561258013012a025c10993870eaa1b7a15fc24701e20b7437786ed0cf642641098013017108d618c863b1241083e011847d00f201fc205851508c208d2059c27b003d01ee2918ea48043008c23e807b008e012403f820f057e008428b84e91cf61f9426687f28043083c03d8047004201240598e650f7a06dc0a48e58841f011c0248e7d041e399427c82bf808e012473f420f808e012402281a51b7102ce02380491cfa13e473f401f804608ac0238049003e0d9c006889910be02cc493820f057e202c0938e750582064c418836311790b060598927001a217c011880b1132083c0238049024e01146dc81a51cc90afe006885f113202cc493820f004611f402380491016049c2878e7c816718ec10a88d5001a217c44c802308fa011c022880b024e02cc28a8dc0803f233400f88bc85331ebc39c9480803f08ac1ab801f10be01ec03c807d00fe0d0419d87c4803f008c02380450042007c024804b04de0b94012892710160a8c44c81270b9a23541c58e9306d620c40cc81791cd50856024804b0b92153a0fec897024e200a012c049009607f2011c2990582008c31e804b008e4c041158049116a22f445593ad1f5e15ac45188b7042a1754a2387af0e7217b422888b0804701ec010804b008e0b04980814d0c7a0a641158079004a012403e807f057e249c9d6854f0ad615d449885950b3a16cc2e580230796175442f82d9119a0d9c16682d505b50b662ea95010f5e0d0439c82d90bdd0afe160863d05320c5418c82bf001a215215fc22b0baa18f40258047260201249d68faf0a9e15d42e5884d108a0ff4427846d057e21443d884510d161db218cc049009624842a785cb10b50c5618a85c500f60084025804705824c040a6829904560094024807f0baa0d241a68891275a15d42b583cb05b20b6e2f787811f3a0afa16cc047008a012402582d905b60a241468de71b9236e46f483d100a20552160c2990092012c478863b11e6153c2e5884b0692222a14cc29905820c6489d88bc86330c6489d891286330c643d587b10d1644ec31e804700960e3c47f846d093e127428684cb11aa3e9c473438f8096011c98088fb209652b447343198456191c33e877d0bc2238a18ac93105c30d2444b42c78c5e437a160c299227623ca14cc22b0f363e7414c88a90c8e19f42f088d8853308ac14c86470096011c980879b1f3a1df4115879b1f3a23e486b88e2857f08ac323867d2106178447042998096011c980879b1f3a08ac45590d7114909ee03d807900fa01fca8d425786961f0211ac047008a012c6e094051d3908b624e846d0a2108ae408889d0696))) (q (q (ReplayFast.packedGroup 6 0x87610e8289051e37da10ec21d1bd51f9674c8f1b0fca217240fc1af103d21965a5844d1671218e228844b13c1218650894631399217e1b084a890ab113456f404980920d7442a485d860e254a42dc33b0682265c1ab897e90b30a3c29c883090af113c4c247078ca252e2023c0470e0e3032023c04717ee113c5fa485597ca0d54608485190a22c041b28a3c90a30d841b18a32907f2ab41b08ac4907b20f441f484f8086010401e8de6909b21346088be506a62d3a426c84d164e0d845e8484d86b60d5c58e484b86b22f541b28a5490932cbc51b83631631211e1ab8a3a86b30d6c1a9835914bd03e607c951e896f12dc1e494f5282500e601b803905f9211675f81bd1c65022e045808709d1210e5168365155921065818365147d20fe5648353155d20f61ad8357155520ee37594d690632bd455e834b12c920b63158497070e0012415cb2b0e9d1d762b6875c90530bec0c58332904f3a8c1838f1c903f06c46de4397872e139424e481b86ce4f6205cc0b9288d206617a8228893751bc24d481184e24e0a405c28b25a52016a44835706c22c0a401c10b25c51fee0ad883e8f9b175c22787cc8ff326f41a18a1a8d8314b431d862a80df1fcc34086830ea22fe2009c5cb2391004612086c10d56034c008801300dd1e3609c905a8b1f09e41b382ce8b17191c3f987510ce2119c277858b0b1e40ac3c687aa8fe71ec434087b10d06178432387b129ae2f623f2cdfd051e3c6a3eec64f09be0f1426281cd04c11f36292942f0bd91f2e33994a08f83041492d83a108bd1ef6200838483eb0c3c0fa47b98192032c01791868f6f172433c85b11fda09fca04803a8f6b00f40208043007e39f46dc842d1ced1ea63e5834d10811e761d29426882300f402184108f2f02740cc4413807a010c1fd85b9089a104a3c4c7972052435a177c10105dd1a6e1b0869a88231144208477f8c6e14fa11dc0f503e904fe11c823b011600e41e4400d801a04fa3b6c00d26d51d7e00693ce8eab00349dd4749801a51023a2c00d24611d0e006922e8e8300347e34733801a2c22398c00d27c51cbe00692328e4b00349c7471f801a4e0238ec00d1fa11c6e006926a8e270034585470f801a2192386c00d20891c0e00691708dfb00348d246fb801a433a377c00d1f350ba600682e88ddb003485846e7801a4242371c00d1fb51b7e00690128db300347cb46d7801a411a36ac00d20851b4e00690568d93003481e46bf801a1ea2358c00d1fc500ee006803a811b003404646ad8cf219dc0ce469b844e1a6a354c28d21291a9e5668ae3068a256a350c2a504ea09cc0cc469d8c4a51b4002469ba04e40a4a3346218c4a186c310861316351a562f086450cfa3ec4a62467b801a0fcc84541f781d607da0fac10f03e919aeaac80048c9718a49e945bf8b7e5092311c63529a915662ac8004841f1134107460f87ea33220d4c10d035116ce2ea8b3e8b07039ca5b445588d61152004c05100110ae60dd82b88ae718c42c145718b46517a2acc12525cd1546337941a8a3719cca0c44db8cee4ed226bc043221d13562dc9410897b0a5c9d144af869a127e1a48996891f18e48cf43cb8372387a1dcc46b09be08aa04ac095107612bc04a891b11da113c49c4095891e02541e5802d00ee127c25e882909aa206c1d4844b09ae207c23683b908aa148226bc38b1ee1135624784bd1052127c04a83cb106616f4417948f10561354290882521ca1e7440f44d58806017402d802d00ea01dc2398653087a165422a9184897b025424f84af091e113c25e81bf20c21eac34489332276249225ec05d00ae0164a888ee48967183c30984c4895f015c02c84b2893f123c40e88df11d25184257448f891e127c444834b0fb112be30288a6893f127c04a805700b212bc259cee9037a393a257c1e9089e201a24fc49f012a0f2c03980291036100c3a48133103e12bc227882e895f205c75081270f7d127e04a848f0796015c02c844b07723ba47278521037a205c31990c50996116a247c833012a07a4407445b80ba01642398452812b0f2c46e83b90a4211cc04a88ef08ab017402c84df08a719442624095922e24443188827012a22ca223c05d00b24e5a1e5c51f07951086773843f1dd50fe602b805907df07040df8e2087970ee402b8059103a0ef672b81bd1de10ee602e80571efd0eb6a6786eb288d0e4607a81bf055e0e44a3241a983524b8a1c8c2af04821b021c7c03f01ea06ec32543198cc21964902431582d605240a784bd24090b86846878885a70a340d582d285bb00347ea42db801a4ce20eac1d510010b6601e8452827b06dc09e40158d5a1c6c06a801507710b062da85b717d10afe1bd83d1072109ee04e84f9033509862358651215d095e7af8e47087e3d8a11ac6590cc20482115c63d093508561f991e88427175c39c872d089a449a107c3fb0bae11020fec2b305623cc20b9ce3b1c6a0abc723407f88e23f7a03ec2e522fe0b2c806939880f3003431190912035012e01980370341012654c8a5906ae299200fc1a5003d011e2288bfc808b0a7c1528201043d00861b98be0803f00f40779322801b011c00f800d00f201fc43f893b126a23ac2ec86330b6e246422f844f0042235c86f87a30e7201f42f84021803e24ec2db800d10fe176402280490096407c3d187390be2) (ReplayFast.packedGroup 6 0x28ac1a18a3e8d1b1a34aa54107820e0b72622c5cd054930f62e6827105452fb62198103087529667a08a5901d6393a008c0eb002123c65f681b911e12fb671781b71c3529665ff8f40910f097488f487d94b206e40db8e168797221c0dc81b71c210ad65f6887d079507f62bc808c82e707f40b982b51e7d309e78281b71de130560989321005e030c566493d9286253c1a1893c981b06bc0d88dba98134ee48204bff9dd23d447998e4f02b22fd204bc59d012d2f160d38bc497fb068c0d68ddc97f3165c2d38432959b165c2d3843a917b1b5445e8acc91a7490c41488d290af215c4c64a778362380a15ac2b51e4929be27c8510914b22943e1444d923229bc2268a7697ef0ac47274bf5861e00425f8c1712389249e021803d124d2fb643e8ebc92cb13ec2874937926e2594785824b1e792fae8618e6f034a37025f4c1af036236fa5f3c33d06962f4a5eec86112692f660028cd1199a058c26b4bd5aa9e32240d18c8c978b06c46f0411182223ffa5e0c98d14260cfc4dd41fd83fa05ca5c1c0bf0182473a03fc09d00fd2cfe0b19008854f165c2d482a6966316a4150429b85260a6c2d84b2f8b2e16a41524b2ba39e0312593c1af1d512c862cd915296371654a214af58da62bd2588c1b1035e3702430c86110c6113c4e34b0b82e243da21cc5cd08712c2699a81e4960717546224af58c7e53f401d4adf889e2d8214ec29d26e52b7641f862a95ab28b419f8a2e959b00ec3698384872705740b18392855b05740b18e8a80c70a1c1568062959323b480191f0957b05b499a4aaf8dda0de249ac93506060c0473c4aad8b6e16ec56e4aab82c641b249acf13060e3a2a36ed3490dba24d2550c1bf037a390a537c91914dd24e65c1844f28e524de4b28936924f24e46f7491b81ea246a492c925124d1a76308869c95332a647a58edd061e3cba54cca991daa0c2c7644a99861a0c447944a8d861a0c447954a6d8a62504a52fd247290a4012494c0511251296671581bd1d6928ee70d81c11db917d607a85f493df06dc0df8efe9227057448949d581464d824b2c24f048e09344998f16927702440de8fff01a61b3416b927e927338042f58dfe926f24cc49849358a6618aa499c23d24a6237a498c24904a23c3a496c28910610e4e74185eb1d210106020853907ba0e4a494c053009e383a493cf1504963d62492c24904a23c8235dc5d31f21095602d82550119056e028815b0d75248e2918f4691b323642624921807e4ae235dc2510d7507ee0b281fa923f3a540df8e5c919715a4174417f80ae05fa464c8c9119607040df8e0c923b211c590491b81de03dc6f8491988a2113c536491781de03dc0748db09227058c0ab8e5a9223015c07d808c8beb03a407b8e388be703bc0748dae8b0317d42c085f2921f1754a40887b206123fe1f8837d00c215d41e448fb8e620e1247cc5990b5610e20afc24d02bd15a62f3856891e715042e7415f82be4c9418f48659662219459948f1837a3ae2476c15d03e523ae7c485231f19239e0b5933491cb06f47314711837a3752385c15702ca397a35dc3e32011122e0e5905e87d3479c8e983f309390e362e582658c761522025c8e502ba19dc2d585990cf236542918d9d1b4e143c288847d0916102c6bb843707b2012c6c1837b071a1c2c35d91f11a1e02740d08109035e477a025cd9507b2102c23e80f70cee19e402586650cd236b46ae8251001e343c08c9406801f05748f882650d6e003c388838c8097365423e80f70cee19e44738d0f00960fa430b94b9078d239e67b815d034647c40db934291cb19dc6ca8cdb0a4636740058da691c7165c2d3843691c30a5c06348df91be238412782411e59238646f8f23048a3cf246fc24304a2093479348db86060c1c78840d383e6427c06948d9839a12fa46bc2550465235607d92ff04e21e7a469d15d0075234679d8f530bd63d6a325c2fb0c95233e0d88db6919b490c1b493a491973acc0de8e28919306ec0dc81b71c2900461588010918b06e40db8e20917b0e6401d45e5844e0edc2f248b9828a05d245bc9c1116b18c407948b38b8a3ecc4d948b1889e175c1ff8441210a407a456c9ad06a625ea455c14d03b922a67d9899c914f0d544d748a58fa20d0c40748a38daa3fb2450c63320f5227613788998a5a172c2d840798c4e01e237bd1670cfd137623584dd09391b9608991968bcb03442f2907d278e1bdc2c886e4912f0a54100c2010435224630a8629092d0356244850e8153028c05482ce8003014416880d500021a1a446c1052635222e08c93c482c3129408581609113021ca2d48879c4a06f47574737a88e1cdc8ce4883899a3f04a2343059e323d341828e9690eb39a40d68dda907f00c443a483d907a20fa11bc207046d22064cd89d306ae26c243fc353135d21f60db81bd1c61126e0448131093521ee32386430c8a2f7242ac45110a920fe41f8ad482ff03f4046417982f225245468a6482f305e44dd817b181105e60bc817f140512de26f846b0ca252e425b84c490f3137c2358651249e4c84a7a84c490ef0e1c89b800528250a06104828110eb00bc17e487385e6191c8b7425980b6096404648719f82535a437c1210c5644a40d0479584d61e523f2ce991bfa06cc3f2486b81fe073c8848367033921a6980806104c1217631a86391789)) (q (ReplayFast.packedGroup 6 0x1cf4344878d299e35aa160c49f145109661ba835104e21124023825906ce148428188670ad60b0212cc36f065a065c655848b04e2011c29093b90a06438c392886725360fd48d781750416096408180ff162208746588968860b3eb450c8a2522e6289a160c75519260a4685482990ea909c62018456808f19dc350837905ca1f0469b850109fe011c2908fcf031a0a442ba8db10bd2226413882fc852318ec1488012808f1a843e08d370a022cb41bc82e505da0b5433b8b151f9e0734023856b0cba195416085cd087210cc149838707e2106c85c85d10aba1d54182853b153220142278857869616ce19e8c008a77554c5f38db906b62c02182d3130b6a17bc4b7853a858334dc27f91c10ad619dc3aa88770b6630a46a285ef25361e0c5888689262622041638694808f34dc2808b2d05aa05dc33b941d0eaa011c2e6843908660a4c14b841b0bd2193c33687850c5a4a6c16083052aa6352c40242c18b66067c16088ad067e215a023d1c1008d0a463368b050521011e47587550b66360c336864f008e30a498988610ada326c5114d8382ee18f494d8b1110c20b0258ac7c11ae525ee6c18b151a95011e53b8047067a24e229dd3130a7618dc31789948f831a841bc897b0c761f0422b497b8d420de422b840312f62c96281925b10cd25ee350837908ae1734201844905ca0bb416a81770cee14847e7806b08be02241f6843b1a8a0a4c14b91c50b6217442f4864f0cda18b43aa82c1060a161e6a58b7d068a2f3a182c30512f60d1405c8b24860b161c6dc864706c203cc1828b7a9b732f9c5ad4587868a0cf47be8b648583067c16089e513ea28a41088a00858336e43d787390be2161c3c882c09b7354046dbd44713411a863508d6f9ade34da5fbcf450bd62fdc7994db18cba19543154dad8bd632023aad14d1326289419f89c08d431a841ba845703a61d5413881cb080635242e68503054a0a84433929b0206097c1fa817501191a8622b83750b9a36b423d88670d4236be1fa91e49b5b115c20194529b4f11b4115478d93e627fc3c689ac85330a64a6b4c1b8206470258cc87b0cf92bf66428afd0686306a58acb15108e0cfc58c4aa594b645845524a6794b60d5c5334b1990962c62533c36314cd367e6498c9a9b3b37e46e8830f1bd924760df81c11c39212648e88489b0721444028b668d0321ec3404b9b8c6218bc3198b9a9af325441af89ae9aef35842904d758a4243926b9c5211a6d35be0e985209adb270c4b5833b132935aea73895c9ad3352c4cb4695945227fc4f189f30d2a2742559c34d1565210e1a183491301210658a8d6910820d244214d69867e0d0c1ae8a2a965b3d9c2918f62962b2c54534836516592c561ae94f292f725ec58a8b2c9acf482404e8d4c9ac7175481c84f49ac3064c36c48198cea20626aec5d528913566a97931a9a933e640e990e49a8b18f48914d4184e200ea69bcf870a463e2a282c5210a0934768269124997f06c4662937b1c0d0106002804109ae3472476c0bf11791bc67538f491eae23b437882e297eb35646a48d37197e2fd4679486390c6273a157cf431e6a0abc7b24d3f849e091c1208f0897c72f8c73881a51b852f8e0d681a31bc52d365f18c710dee2d321ebc3d707ba3db269cceb1037a389a69acd35037e06f47234d359dbe070470f4d339a6606fc0db8efc9a673af40dd8ede9a633bac0df8f649a5703d40778df49a4b00141ee83d11b09346e2d3871b207505660028043000e33c40288159021e43b22b9c2f30ae52f2672b81b91e092be66418af906922f2268cc6710c86442c841449f893e25b268ac0312799344e323912b140d344674b86851d3129c6538844b14f92fbe60c835717dd0b0e16190249a1f16dc8354847908e0d8442445ab8b3216ac21b4d0181fe4c3a462c8c51c5a06f475b48c5837206dc70c4845918a211200ac777002a1b0a125c24b04a2237c8028f0a99fb055c0f94cfb8232465a67cc4731f6933de2f58d8a99d3122ca2e4c89831632220fdc15d03f5211e1a98846872f11bc1cb413d82ae04f2670c5b7291907de12081f692630934498470b82ba1c2a66fc401287d0b6607782d88e3f19e438f4cdb9ad206ec6874cd5937e15b46094cd386ca0d744244937834a32822afc64712fd12c60ee84b103c5132632886131f3e132209fc55f027d24ce499893699a30c341858eca8a7b4f6c29e4b418c7e2d021c9cf871c0e10347bb42ad87260ab24a2c9451e05332e2ca859d0599332607b80f51e8504ae0ae812a998f3b4c77585eb1de533160d38f04998706bc0d38e6e996b3a1c75585eb1d4532ce0b181571db132c62f98e571e92381c7ab8ef102c624ea657c30d155532b665681a71e0532b60d3894492974cac17e82090541251677b85eb1e0d22864a2894f127e2544450894a99570cac1b74ca984b6088a653d3a31621329674783011cf928de0ae8e8e946b28dc4238a34993b14647cc84569937175443d8c95a42217c2649c5b50b7620c25a3c82902612bae5a382d715d5081601882050f3d324608981a0991f1bb49224c8d8a221454285c46d0a15322e607833d17792ff662183ff18cd17ce07a85f296932d245fe8e6c96932ff40d28dbe95d720c42b68aea968f2d242b68b469913063c643c2f9007517961af85e4990306bc7504c6394a2) (ReplayFast.packedGroup 6 0x3e472b415f822e057a171d3350112479208bc1cd0a3902d6023811706e234dc0aa82e3081602d47b58fe91c0e06c46598ef11eae06fc0778caf0222092412182831e3e491c79b42e386e2057e22b8d36816b381c69b811306e60dd44358cb31a563d240af828d071e0da40d0808f036234ac65880b51eae1da4171438f9de2395c0d8893b12990556089809d0dca4f8460d81a106d22f8436f929a822f011c1b881171622381c7788f8b1d4e055c0aa8f6b037e3ffc36586cd0d7a1acc3bb84cd2399055670380ef1a6e0dcc1ba886b19623d241de828d0de1045e1b88d371836108c081811707da3dac0aa8d36822f0dcc1ba83ed022d0dc602385188533148c727415580d63a9c7bb80091f163bc41ed8481037e05548cc837728ad0a461ff922482bf06d49df83bc822303bc08841559e923e2c7c78ea71eee3bc407a8481049e055208bcf491f163d5c7538f77060612040af409986b640ba023c099008e19dc08b8cc3178a0a441d387b8852311b47cc943c822f026402386d92aa2157408b8d6d1ad618c405c89b712be0cec4c44117822e011c36c80991a6e19dc236852125be3e641158d450c7a166c2d1818522361d5492782990522150c1b98b2c853355442ea856b0a860dc2148d5510baa2ab40da8d37283a46042a1853b19362cb42a580f503b6491c5ff4117808e19dc13892df0a12184c30d8117071e330a08bc04704e2142423c861b08c6184c96f80990db219dc22b8117270a0c8c903875508920dcc33381dd01fe4bfc9a882dd0ae20e842b18b030a76279450089f5143a2be426686ba822f09c4284861b0c26112436c866d0ad60fd492c837906a21d5421d829081a70d7414c409981a6011c04c8cc30cee045c1d3cfb50c26186ca0a4117808e026466180d30cee04d409b8037006a00bc08b81150112021c04085091b620e9c06293fd071a087a069c0470132330c2198d370db2148496f8f991a8a034c2cd85af0812101c58688e1263232b43aa44338cee09c496f85090c26186c1c7d327060b02248de4099808e1b6433b830501320ddc1b986590cc2199c1918f45165a1d5447592072642093c2f589451dd23a847c0870b00a20f8c1c74099860a011c04c84031f6a3e642e684330dc611e4433934d23a254649cc818785ca17a20c2c86110c50266023847b036a0c1414186d90eaa218404c8f031ea2380c0b18fff0d3e4b4a069c67708da4b7c115859b0b46493c590837505ca434c0ee40998db235a40da84eb2666122c34a85b71e063d447c08e4f02c6013c074809922d6034c36586cf0d8e061c0c2835b25aa0a62245d333036a11b496f822b0b3616bc204924f161a23840ee836b2722296223dc3051ae50dc634187af0e722c8c4e889b1067e260a182c0470db2112413885090c3611ec283848b08ae173437185a50ba20dc41508b1b23a6040c33382651fca40142b383050a7635a22beca29067e265a29dcb190f5e1ce498985b5290215b44df8a21067e2642182c53b06090dc622b8371020a0b942b8928128a20772283c2710a12115c2e686e310ce0fd492d91e51635122e13885210a0d082e31980b880d30d8c1ae8998808f011c0348d3706ee0dcc33383211e8a3fa4475820b162236b499b8755229601f4921823302e62d541a58b12841701a469b804706e62cb41058d770a85082e0348d3709fe19dc0238d770cce23ac32c86610c5608d41b983771a6e15f43aa932b05fa1f040e893990026081c92b931317ee15942b6897680d3011c03493e10d42122c6b08195032e0dcc10546a19fd22c42245c069008e1a841b9955109163daa350c04700d23fa46d393a909fe112433b837706e61964330857d14da18ac3a08207059655443aa8d6d1ad6220c0b9897280d3011c13880691aee140c314802080d3011c33b80691fd22c4460d85cd046a1f0427f83ed835e3a9a034c271008e19dc1b98323266a3fa435081b510b601f422b81d101fe47f47b582dd07da3e2c7788ea71eee3cdc188806890b7011c1b986a103220c8c99a885b272a079242dc04706e61a840c6867709fe115c2e687c186ee1e5632c86610f1b252c31546a18cee1a84196807d014608d40cc46a18cee3dac27f857d846a19643308add0331157655f89c088732afc568834716f1082e921803b0a424ee2023c20b1a6e35dc023432d895253b46bc4047808e0cb41bc93a304162cb421c854314ee113c3538341069a30022a1d5510917122c42d89810692270a245c95706ae255221ccafd0a762fbc1a6834515a10cb66b7820b808e09c41058379065a2c946b08379020a0b549f08271089219dc27f8fe508ae01ac22f8571283a02241f6918127121c3c8e28ca7091610e429dc9ab13820d5c513448b860a10e66cf9550865b082c1bc82710a422c9212cca671549082e02393e104e211240bb835104160da40e9836b0a06438c433856b0872554419682590aea243c21dc5b70b7625aa21ccb11238a020465f432daaa20964649829884b326ac4bc8f7d1381082e12c848b06a2011c9f0827102ee148428190e310ce15d42be820b06ce01ac21c8081238a2c42105c3f504e2140c31490e327720d441b78239032e0cb4392820b0a86151c94d845f08762c4407f83bd114110e649e955110f61a0421c87ab14b627044b487050f2910e6a6b87ad0f56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab4a3585ed099615ac33690ff169117761a58fcf0f39174642585d10696320c62483b70bba312408e8c85089e21ec63583ff105652b22e8c84b0696312408e836910f6146463583ff295a1d3c3a690650e5a1ce438a8757091e315431e8c850c9e175c22784430a4a033426585d10cda1b8c2b594e518f921ee7e784ae8e77123c39d8fc890ef0d145594875a27620c2435c34715d1218e1a38ae490b743746324813a892312a388d4cf0e211dd69e487748f73233410f476990261da22bcc57b0af22dea2bdc347067a0d2c56944af8f7212bc1a58ac2874318ec2bd83a090ab0da40f343a38af60e8c1c6484b98ba0d2c5d540cb88d2358a064c0c9295e032a416c1a70362375a40dc3fd183d204e1a5834d15711fc6892863316fe51a41fe40798bce01e2397c1930e1a1cba3e0c56b0f77179ca0f42778c9e179c13b88a28f732f3c1a38afe8f3b2e4c1a38ae28eeb032406592ff005e0204455476997520d1c5734609a44e49cc1c741ab86b61ebc3d5872328ea1c1420a8609035640ba2bcc33d06822b02117c22f0af24f920b5c16b240d1d162dc85b5184a44cc6324711868a2db235cc34b068a2daa148c34b068a2dc209ec5c90f39047608e86b90279047608e89f7027a064c501846902ee285414889da827b2f0408ec11d02791c3e2379142823b1eec0d4811d05a61c3c63a8c4d29b23f3c62f470f85a617547e786b92a121dd208ec11d0351079e0c981e70e8904761698679023a0da45f0861d0c4e18a438882d306d22f8431486151f9a05dc3878273023a14443b487750f721eee62c834b17491ee6a1894488eeb31841a58bac8ed3173417282a5244e3f841bc471184564c8403980468e1f3f3c169412d8c6a04b2378c64f0bce084e2dc82128a13186428446e38c9e18ec86d46df834e06bc73946d18cf22c2a367c9371a151aee14b8436823b047416986b99f9a06a208ec11d0a32064c169413d827a31e2355c3b111791aa61d2870e81333eac04c46a199b206b4651469590ea06940d18dbc8c1b06c40d78dc286730404050411d823a0da416942a99612078a08ec60d27ae1a540f081e302da053492480fd255a00bc08e811b0672037c172869f25fe0aa40768bea8d3f139c27282e88d2b183455e943305ca06a2306c66906f117460f188e703c9028687291c1018a0284285457198de31ca125c93104963c5c1238f3c8ac719dc2cd85a308064faa048c0911931150e30886252a8a0012125c24f049514ee002838711c5142630886270c4a20b210dc25d0435141e75083031ea113be9f9950489b7246453844ad913a09bc936448b849a1aa215cc2b918c511ee1af884a88c7014c0278e3687db0904880437186e206eca8143719dfe070471942e385c627bc75f430d805e4e5217fcb9f099a2ea2171c1bb036e3b82074c0f701d2393215ccad506760d24534423b91ca382a0aac04702aa14646d14155808e16a42d385970b3e136c298853320fe1d04290404785c60dc402381550db2419c6628a1513ee1fd43f889a5140612a432284690bc60d8481587af0f5a1eac374873d20963c147c58f6b09de05941b48591129204e40dc82b9095a0aec07a82411ae105561718371008e0c3417f811303524a6c13990e5119a1b5411d809d02aa23b401d837d17050bfe6d28da102ee3a9c1f68a13142a27dc4c681a90c8a18cc17f830304e63d5c4d2846306d2508c50184690c1a1dd2186c1a9061a3f7404091c11c0e0fd40d884a91422284c50a89f7139a26344d283610b721914a61430d83523a9c1f68a13131a269418183071eae3c7c12e846306d2490c7b5821f061a172c40d446393ee222c9168948871f1b4c8a1803a8477173483a91b4835306a41c7823a88671c446da44239c9206f477043f58cf20d9c172913106f20a7c5908b1b113a527a1d3c09d19210e3e0d4834b069a2aea1b8c52105c6358428c430d861a0dc41b0813d14290dc65548974861b26941a58b6085c7011c169cbc119162f041a2834b16e50b4656c885515d90aa65098963068626ea024c049182229941b18bd08533020c10f415f82be31e211dc98d0692258a0d4caef14260d1c5de415f98ea31c45a6856d18d904f61a58bbe81f345248e040b581f202d41a48ace81f32ef45b98343157502d6577833b181d000e14b8ca880030b4400086870d56000c8d5406b860e466a033c16302ae3b5a023c0b501f20dc4023837506ee01ac0da924919863c147ab8ea703f6043418181a9268a1ae403382a880d73dac9df8cc51e0a3d5c75381bb060624fa023c3711a6e02d4023813d036a33147a48f051f1603d40b281f30d9a1b4484c82d31c0e040c8e9806b1eee3e3c02183db049e41bc3f38813101a1fb468e87d6827b02d41b880f9243a33149df8f491e0a3a9c7ab80f5021a06a418186b7268a1a8c0dc82d31cae46dc70341178532394a07cc0b501f20dc41ba83771ed607846628d331de23d5c186894081f302d41b880f91ed607846628d331e923c147788951064e08ec4a1836127e612a207cc371016a0dcc7a480f906d633146598c271e0a3e2c7788f5701ea043c0fa81f31e6e1b2c36893910d7a3c7c09e84cf23ad03e66138cc51e0a3e2c7788f57128e1eec07a84cf049a4c8a05ac047016a045c69b82e320be06d40e4815f081649245888e071d4e) (ReplayFast.packedGroup 6 0xfae052842d0e22011a052c511008e12e4467924f06ea077407e841d23b651541bb812f0a1e1944235863d092619b4262826324b60ec42d983eb011a16ac39b81531b624cac7d780a50b5a2a645b38b5d16be2d8c5b286ff16c116b607b8047094606d435585ad0a460f7c84e45ad9b3a069477d8ef506223aea25cc12f008e143c328846b09be18f435d836903b213141d884b90b3216b4152871a8973011c2d983b1119e19447fe84b905fa4cac61e871b8b0e0b4c0e28277229a15e437fd04d11611aee023850f0c7a137c3288379008e11ac467924f092643fc0ee84c50e6e03fc7f2412f825e14422e8c5d117c104be09781d3008e1944287846b09be18f422a88d90dfe2334414818f0df6322437384110e620efc3888fe91fba0de43368087060a42e47f78faf0d7604f237fc0470a1e137c328812f08d6115431e81cd03a2074c2128711244e0e7c20f857b020e1bb41bb8174884b143c31e8fe91fba044c24983790cda022418281a10dfe02742d5886e820f041c1bc412f8e36476c097837303b20dd41b480470ca2143c235863d098a19b4a7a8425084e10c42bd873b05a6453419e834b1802113c0d38d068e773ff43c644b782ca4272212c047025e0dcc38d91db0ca2143c31e866d03b2124c1ba8369096e0c1421288790b5a0a942bd44b7808e194431e866d08d613141f585ab10f212dc0439133008a15ea097c0470e36493c8ed812f060a04c423b8651098a3f9407f81dc825f1c6c927804703ba476c328850f092a124c39d8379025e1d1697f82e5250104be92781dd06f203f4023865108d6131433682630d6204bc20e94f5255a16ac6d8932b247615ea39dc493092a0c841bb866721fe437401a821f0e6e10c497f8fbb25011cde29d85ab1ff91c6e02388cf085a1c46980850e8d73236c73a83011d111aae5ae8adf16c5198e0d381b11bb908160ff82048c5b49e409b880124de50522eec6510cca497435884c48ba3527c9d945b3830214ea2b0c55b0bd113ce0d381af1cd91076a1095170669104626f846b0ca223641fec18f0e3d0bfe04e833103410a4692791db0985050e09b81351002050a13ed24323c509de35c8b92838b0a445d941ab8202071420e40458b9a01120bec44f1105011e13b8047035605f45d441ab84ee011c5d38277008e2e2c5d58ba90b6e3ecc13e8ba282fb0d145b7404784ee13cc5e5827709e62e4c08e81ab07fa2dec5e790d70f56412c0be8bb30f621a2c44d946b09960bfc7cc850d0e36011a1fecbcf21ae1eac3d8904b0d1652b45d9921505fe51ac5e541ab84ee13cc5c98bcf023a0ff45bd8b93170e0fec22590d7179616e40d5841087fb2e1c5e785e121ae0ff43d78bb30e463f3c83b8ac089e709dc08e84f30ac216cc68e85d10522453486b87ab0d1244ec3d8868b28d60d1438884cb21de2dd22e8cd1d0ba22ec47e7914a8ba3435c3d5868922761ebc39c8d1d042233841a6856b0ba2485486e8bae8ba32e5c7e78ab68b6709dc279811d0ac22f342eb844f04222e842c3889f06d248545da94ad07fe1d3c257872d1f7220a49218441031e1aaa2b0cb951722511c3d5834d0d72412c55a83691f723f3c0bb903f171913ce13b811d09e616cc86b87af0e461eac34487b10d16177439c8d1d08ae15842e8834516d117762e184688ba30da47e781930eea45a480e862d2296485c414861d105515865d8844f0ac116ce5c484f3023a112c25785611f9e161a2b0c519110113ce5ca87f1171a0d3435c8fcf156911a60d88fbc84ef09dc234834b067a301a24dc56b19c111a62798277069611a42d9833d0bc2544c605446984ee13cc1a58561067a11a2208d4470f621a2c3d787390e5a1c8c2f084111646135410790c920d23e9c83b83dd00aa093c07584d1220111a660c811d288e113c3d787ad0e2a123c6028469137e1e24a8a856b19aa43745fd446988da18f439c811d0cee14bc327862b0ba22fec7cc850d2266063424d8c1308d216d4a4b45d18c9e1ce439185b9042641a47de90770b2a169416a80af054a2b4a2b0c27710ad13ce13b858688d329b417e83c7040e159a157d11b20a509de1b485d104ee0d2c13e8c3918b6315c3b48fb917be05dca83905c84fb3f3c3b44277823a0d2c13b84f30a3209f423485e1055e15842ee86632a2631a2331c44f0f12198c2b5856d07fe216a2eecc6717fa444a2b0c5e12a26312a234c11d1102112ca3e427d823a13cc13b834b1876310c2ed8561188e11a432283691aba44b40bb87610e6a3f3413e848f15c630d43ae813d1881158640d8c3a89e709dc1a5811d06d23f3c2ee8193055e13cc7cc886289e7178486b87af0e461cb43b787391096113c55685f105aa13cc1db878b204e11145eb8225044e03341658b3489e72bdc83b8c2a855f191431c81270e761cdc1db8c7e84ef0d2c43d85190f3a047486b87ad0e2a123c13b90d70f56412ca56886a84ef435c3d5904b0f5e1ce42f0852f06d23ee45f088cd105205dc0c7881309e624046348c89089e1d142f882d51102228c13b88bd163615845a283c123ca0aba440c457297d1e7643d834b1876311c6ae81771f9a1e7243dc5dd10aa3f3c1a5811d06d2435c3d787ad0f621c8c39c87150d16123c0c9864f0a5e0474431863d1f321e1464e877505f620ac425cafb20ee30b2415c5e1089e)) (q (ReplayFast.packedGroup 6 0x4c0447f826083b72d4438841d389221b420e7c18b08224c020e5c3a50c7e12720e2c02f060a04c2050c081014102960528290835713140308496834306bc73e415f8362069c6e34143826e04d4040935482832a346688ed8822f0dec1e8930d077503e60b18a3681d319449278707028502962358142813f069c0d88dd880db191c7d2404788d61312016c047005a145c04f9079286e01b4052924f0e0e4a6a052c5a7194e2c44176856280db00b4023809f286e063483c85a70b4616bc2cd85172452115ca1d86770ca2029491b865f00da0a84995872a814b194483c85a30b5e50ec28b9229286e11cc25181b5098612fc69b924f0392072c6d385f5059e4d044268f5d1ece0f6c25b409f805a027c023851708e619441488047005a145c306409f808e00b428b84730ca2111c04f933325fe483c0e781c9098613842718669155d027e01680470a2e111c68d8651013e197c395872f01d240ec90781df0b36158ca498147014903a6023802d0a2e111c04f872f031a346c328865f0e561384271866901d2137c28a83750862252c17440e98322323c1bc409f805a011c28b84471a3619442398677098612fc0a3809f2076483c2cd85af0b46101c204856329262c3401d80850e5e4cac0ff87931b624f9204fc047005a11cc32885170986051c25f84471a360a4433b84fd0326072c04f90e50f0a4c0419c863d292600e492a82fd2656082407c82cb0b9622642b0854a814b04044a5409f808e00b423986510a2e130c0e584fd0322051425f84471a3619dc28a809f248a1bb414d807d078617a204fc431008e00b423986510a2e130c0e58193008e00b423986510a2e130c0a384471a3619dc174879506f101b604f8b10806f130402e86fc805b0294023802d006e01b45e2876b0206493c7f28305026211dc229406d814a330c01bc02d00da00b4052804716224f840818651006e074c7f291e52a46236403b847508ee03a4a034037808e02940168b110ca2040ca91803681d332245f04037983610649f0803701d20da40d040e983ca0e7c16f93d7013a233441481fd17c23fb401d81c91fee0f1403e85e880db0c147ee403781fe072413b402d814a00dc0168bc51986493c1ba874503b900b60bb8037014a011c25181b506ee0dd403692371622329c080829705d60b948e084df09c61994270865f030e1db459391fb04aa0164016804d0f6a2494329891326ea0f5ca3c80e903e21a1c35e877702823a5c6688ef881d3057c48188ef11fa188c46e406d806e0ddc052804700da2c44927929b1fba044c23586510c7a1dcc3368497038a23fc92f91e311f242da036c03706ea0ddc052804702024e8c04e91c105260a5c17582e501d201b494d8113074e18f4466860880db194407488d911721ac433691c10f6a027406f806c81d318a423b82fe80db07ec1dc84a3036a185432e83eb06622494a0391e30212051c119892928f24a3436186c520de1d1c0f884d901d100de0528047006e2c449278bc51fd24a6c38381d306f100de0528047022e330c3b58047014a045c661924f006e11ac32887070c7a131424b909307ca01b41b98321064624440ee406d870e001480381b506f232cc336836b06d2076c47f806d0ab617d45fa842f083618ac39d8280806f493c0da8135026e49e401b8035005e11dc08a8089010e02040a98379018a0dac11986510f0e050c0ed83c90bea2fd429786e31b620eac9f34117814a0e8c08b86650cd22c9c1bc836903a607bc7a44117808e194405284a3036a0e8c08b9407005204240a381ab03a607441bc85f50cce2c9c3859479251a1af436581f91e8a07be6d6914c822f029402383a30ca202741b488cd10520de419083230cce198459383fd05062f84139862911b2017438f8731007607641c6934924960e041df85d1265e46a46658b83122203940b9841d1e8a045c6d68d3f009e07bc84a441d8ae2057c59c8b43209e2cca1fec0a507460da41bc8667164e06a47a28dad22950fae32886130c76197446c924d03b10e8e7f483a706d20de21cfc1e503c6051ca0341fd86d24f5c0f294fb25fe2f84466861d0df907660fe81d91f0a0f747b741fd87be07f2174c5790af621da13bcfe50981029605280470ca21444287846b09be18f414892270e220e7c20f804709be150c3838145028e18f422a846b0ca2233c0e581c90822207c083886f05d2012c42641ab813a06aa0fec3d907c23dd2097c12f27c907661ed83e31ee500fe01f80431d3d07360d78cb4834302740d080290357478c37e81470341061e27184e1011905d62ba8264825f15dc0fe40a58a22011c28784df08d6029432888d90c7a074c097809d244e3fa40899297084a0de433c88cd274606ac3988186825f011c28784df08d6029432888d908aa18f40e985b3025e3fa47ee811309261094336830522da23340c786fb0dce1edc398925c825f011c28784df08d6029432888d908aa07340e881d3025e1c4440f839f083e401c083837702ea232c37681c5100a20f45ad834316c907160c583fc814b14440528047085a0e8c1a8836903b21c448ed812f008e1944287846b098a0ec416983eb0b0e071413b946907fe543c3f943eb84ee113c8a643a3814a0fac927945503ba4bfc07d809b25020b9413783790f3e49e487f816f04ba00d404683a3043d) (ReplayFast.packedGroup 6 0x16a42cb80070542017c007888f0159003e00381790002003c95292ef081604349a291930372091a05ac5a90c4e0cdc05a412382f216a42cb80070546017c09192f3000200141c3800f254a4bbc0fc9291081a4c1c6a186b70d46202a091c007003202b442989150692223a007c05f0032000400292a525de07e400784811aaa4c1c8ff8122830305e46968001000a010c3fa90a482f306040b78fdd02f20e0c0c041798412060494982db054e16a4313833706ee05bc2cf85a92abe0dcc098924f02f20b3418642dba58a00bc87f420983023fa410442b997f20a4694282b88413199c2d48627066e4a4c00080050a5a0b4c95881f90a724c4a0fccd210a46347a0c0c667030200141c386190c4a187c29686111b5208243138543000216a4296837313da0cc40fc420984ba1b720fcc66b262506061bb829103024e742d48597054a189c33382090a8600042d4852d269e0dcc19893131b5619ac4f64181800206043338d9919ae15646d441818a860a4418d92dd000216a4313851508160c8caaf9293066e35344528181079e07e416d8373062e0ddc85a80050086167c2d4800720e20b340da8841192e0b6467f42dbaa620b6a148c291250a0a44002838717f2150c00082b88523150c14882df269e4a9a16fc54300021fdc9a7850f083a0b4a148c37705210afe00292d125ca341215cc0050a5a50e44f5429180324b7400080050086167c2d486270a5a165c00386672abe0dcc94992a9066e0b3418b82a10522359442081b5254a4ac4977907115920c9c33588c68523241405642479972148c65d42098a66086a0fcc291000905e634681dd0571056600c8001000a010c34890972132361c99f8c9e815b4b7400080050086429202fc4252a8e091c68b404f80aa013c65b4019800a0f641ed8d8680171a144a640018032002c056800b0032000402f92371a4d017e246831a802b1a4437082be8017000495592bd273a1c62000c01900161dac000400b803200040058005070e169c2cb8437076a1b3c5f884e5085605e2005c6270c22189421586190032000400a942b02e200141c3800b17f2017c999933103bd017e21580190002005431386110c4a1864a15800b000a0e1c5fc93bf236e21140ac4015800a0e1c089932d002900060168000802b2fe4930400180321864312852f0a62082400084e125564af416f805e800308243508019041214bc29894cb03f246dc33483a705be0c5c94583c5000e00141c392bf0a4e14b42978cd91b22356c6c08dab198233d421f8251037a000400a84a714f229ec18485371a310e9e10492a319b10826002838704124af41cf8bf91ace0e9a104c005070e169c2cb927117aa10dc53741f98cca00620bcc17109d212346d141598412362a056d1db1211006600c81f9015a005c0ac8ccf019e186431292a729ea12fc08e93bf24ca10ba0acc0191fd202b697b81f900321864312861f015a498c16f807700ba54341f592650a1223dc8f392a6815b07e400c861f015a333c0bc860f082e097c2848fcb02b105e630c8625254e05e41e6811c82f318643128179277e0f36a7a84be82f34a9c30c86250a5e14c4261934b24ca46dc4228a86815b189c308862503f21864a1583cd0036199c00c81f90c3218942978533254e05e408e84a30986492c7e5800d015a11f404d8419082105e62d48627066e18443128619285605e468641f98862333c00c81f924be3f72218c0191fd207e60fc92f682b3001c002852f0a6236646858d231aae33c41ed824923ae043c0db86c302b24c24251934b1afd07e601681f9199e006492f95310c3218942d4861f0a5a165c29786112506493c3168131005e030c3cf8b0d04c63e642ee851c882f109c20b41f983f20f3600c83838c3e142493c41f98032186431285a90c4e187c296859706ee07e419b82e8803300646d192ab070600642a186190c4a14bc298831b05be4a9c261811d079a189430c82df09864a9c93291b7085f30dc45f8cc0870700642a186190c4a189c308942b0a1e1eca00cc383003210bc93887b30c32184433681030b524a4c1bb932e870710bc9388daf003310bc93887b3074e0b7c0028d9907b60e1c2d38b83266649840848019094633c465e9285037a1fea00cc42f24e21ecc1d38005070e02742d38b2b0202351c042828305be1c2c0038d9907b6010c30c86270c3e14bc3088383251654c43368da9003233dc84a442f8a864d3c95e442b805a1482212d5471a7910762d385330a62065c392441982ca069c6844411800a0e1c95f92af000a010c00386971b350ff6029805119c50fae014807302650f960d38e0c87af4094464434186820d3453443c9836237921e2c15702c63392104c4db04110eee249841f0a29035627b80d4875719dc7f543a7800a0e1c9e493e117f10e8e1a38a50873f13e428f4391826e125487b433996360a7c5909015043d0c4621588f285ff06fc0dd8eb0859f2144529429b9a7206e40db8e12815702ac280819a852b0d2c1a68a2a8527233c27c8b1081c3038ca5780e085230f441ed8d7c85030d2c1a28a3e84ef0a5444c900484ab069c0d78e6680cf05940334209889a2a520ffc083010e4a220fec0c91f32050a0fdc1b1034e377a0e5c6d3039507e687f92f9006a045431592691661063e469818f007507c6188839083df))) (q (q (ReplayFast.packedGroup 6 0x1062f3822e806340b4860877c803f0da45a3401d8c921cfa00ccca71985005e01888d4801f0f540b0400d88d61f72003c9bf12ce0d0c510400580e201dc22f40018002005c007800d0cca006402d804100ba34940028043009a016400383c50d221acc00e8073016d007602e805b00b214b429792cf25962214449889500ca2d4c6af880319b90066006801902e2005c00e82150cf6102c11e8017259e0034332800f1002493c1e2801e803b006400681711fba013c00c924f0039013e00b8053000a0e1c5fc8019001a05c49678665001e000494b805f09ca1bb4027405f800a0e1c95f80431f96001c67889252646342a029c00d23b60062020c04104a2091469440419abe090c69d401d802e003ca9e83fd259e003433290b5078a001c000800500860e1c95f906f0e020dd48388ce7062e0bfc1b1831c8033003c00b92cf25960b5400083170a5a14bc4c78991132a49dc4c985db2a59005e0078005070e007400b8acd08160034000859f0b4e187c296852f0a6614c430886651266006494b80410442087c13b92c7249e11f426f8007078a135ca658d511a0633ac0fa8d2e8083005c0028387003a2b3400c800d02e22fe408185970c3216a430f82a11829007e00380050a5e14c423e84df09ae532c6c2928b0081006600b869d001a00141c3800f0c2219944998007011e007a00bc00d23b6007400c84270b52165c152800d0cca14cc2968221000a0e1c00786111266001c20580010a5e14c4965801700a611f498084d7299649dc6c24053801e14cc2d48597003a006421382a50a5a08849658005070e184400686651266001c00fc001000a14b400f898f0712261a00cc01d081600340008005070e14b429785330a621844003853b003211f424693012996017c00786651266007c96582210056297c4768d4f021252745ec4019803a14ec003800d000200141c3859f0b4e187c296852f0a6618440078665257e24cc04d8221043e09dc04591db003e128c00c8a25143e28641bc8b9b0b7a0d4482a8316803300141c3800d0cca4afc00384cb0002010c296852f055a00649648053214a1a1c80c871706160c5ca6b88710f5e1eac227876f0d124dc459d8a1b29b6288204dc005070e003c308800d0cca24cc95f8597000e00742d482a101364b2c00f409b828614ea00fc001000a010c93b87c7167e357a00ec01d003e1a7429685330136003400e86650b52165c1508005070e14b46a38da91a46549c496409b8442087c0ff8b2e809f032434e401f803a007c0068665009d023e6ab830319ad013e1f9852d261e11640418f950446023a00fc00d0cca0074000801e803b003400e83f30a5a14cc027822123ce2cba027c005070e003433286110cd2145424689330a5e14c498094cb08fa00740068669259619946928001000a010c9878d0101ca013c59f80171242333200ec00d076a00343328005070e001c33480010a5a14bc29985310c2224cc28a930109ce532c04d8221043e094c59780831a9e47040028387257e4824999802f015a0014021801c815b06d40a5868c81370034332866900024b2c4c18993131a49dc2288d96811f00142968da91a462164650405f800a0f441ec8d7a803f4a7c002852d13e228641c589ce803b005c83840199aa634f42f58d5e802f05740b18ccc801f19a4006c00f001a05e46678001000a0e1c2d3861f0b2e005c28491c507d6021c931860f086e0a4200bc179199e033c0bc800f001a005c0898ccf0ad634b40008005070e169c2968597252e10dc48b8a6f0a2a4a9c23e809b139a02d4047400f82f2333c007801902f2333c94192cb0ad600042d48597003a112406c84170542150c00283870a5a14bc4c78991130e264c4a986352a6624bc64985d3051614f200ec00d001e4a9c27c85430a1d00660679284801f05e4667800125064b2c4c6400d82f2333c067800d0c3e14240008005070e0ae2006c179199e16a43138597001e0cdc00680d9082e0a940bc8ccf01b211242b580010a5a14bc927855d003a324c1bc8351121e0c5a006c5a90c4e0cdc0078179199e0004296853300be007c00692f3015a53fc1ba8d65000a0e1c2d38597086e4bbc0fc8019064e0a3c1249291159502b614192f3000e0afc84c86cd25de34b40f981bb06ea3592006c01f02f2333c02f953124be098c00780010a5a14cc8d08131000e00bca9e80c303f20034124823f1a510036696800c803f05e400f805e81372834a558a12803f333c16a856b000214b42978a0d141e28442da85d30bde46b4509401980324bbc00f924f0159003600c800500864bbc99180ad001a05a404d80bd0d62091c0279444816b0924948408f80021fd43fb8159011e1b2202fc019000e003c0bc8ccf2506017c0c0924f00320004002804325de4c8c056cced0a4633ba007c1791a5a333c0008005070e16a429685970a5e150c94192cb001e183c06c8417047a3564150840b12a6263c4c387c72a920e2416c892e801f05e46679283015a003c09140ad82f2333c94192cb000202b41ba80b51aca001c95292ef021a06ec9a240ad82f2333c16a92832596150c2b58d2d00020a0c0568019000a010c00392a525de07e408681290d6e1acc36d820904924bb2104d4f90d2102b6296852f176e2ee45cc8bbb177a18d4460400f803205e466792832596) (ReplayFast.packedGroup 6 0x10464a68b3b127d103e7cc819721aa00121fcc40b08a2103c28894c6800b00142084079800a01e213ac00504e904a60028128839700140e5412f800a04ba0c3c005030d041e002810687d7001434f43d3800a1aa21d5c0051ac10e3e002838e82ab00140aa4397800a2bd2150c00505410a560028294872300143af437b800a1d2216ec0050e8509ee002874084830014399420b800a1c920efc0050e39071e00287128387001438641ad800a4122099c0050e05031600286ee812b0014376408d800a1b9a03bc0050db101d600286d680e7001436a4071800a1afa01dc00500750176002808c80b7001416e405992463d0a02bc3911ea501367b485231ec9009e28881f50a2900160268005004e077c039807100ea01dc0168817104a20cc1058836809b009c0ef802d105d00ae0c985188053113c54c400583be00b422a8029000a143c04a4029804e0f1441781df08aa0fac0028447012a13e440e844f09e5009e0da805700b2009c002809502660dd4464402780e201dc22f807700e601c403a81ad2652031495985cd2766102c0da805d009a00a4013805700b202542fa827b268e106c46483cb11e2016c43e83d306e604c4015824100860dec4898535222d06b603981df036a00a40028095026604c4467413380ba06d427c90bc818b01cc01481df00e206d4013819900ba06b406288cf083a04ca0d6c029036a009c0cc81ad00b7077c0d3805a835b01cc0ef81b50052009c0cc805d035a070c46781330a1a115428e41c3805206d4013819900b2015c464836f00b2077c0da8029004e066402b81ad00ee479c478805d08360fe429093ab0a3e116c33283eb038610842a986de8387077c461834511d106b60da805700b200a4013819905690176038807708be077c02e8059035a13040f488f711ba06b40da805d0052009c02b80591caa0e5c25281391c9603440e181c71e0210940cc836710d906b60d683ab21ca01cc03b844709d10eae0da8029004e015c02c819b108906b60388027018a06d401483ab2372077c02b8059086606b411d405b80b6015c02c84319d5a06f4711442f8baa3252215c5b5291510a67e0867c884b017402c8f611dc212947b444219256113c48543f98c9e15a20efc80f03be1efc40a88070baa01c402d805900ee0fe41a886830f561a242108425217a1f3c3fb94cf0fc20dcc87287d308c21144174442580ae0164422442187f2201c40a85d506a21a0c3d58689299e1f840ef841d88aa14821fcc1df0f7e015c02c841d07f2108a20ec1df0f7e01c402b805900ee232485e84f908be02520efc815100e17542db81df02ee10743e881930d1e1fba20ec33f0f91077e039807100ea01dc0ef8fcd0f8a0d243e141df8f9e1fdc3e881df102a201ca8087af0f561cb434494cf0fc2115420e87ff0fd21f6428c878b1f321f4a20ec05d20a644ec3fe41df80ae01640ef441b80ba015c02c88c485c3170ca4a86f8841f3384170820e8833175ca41441788e619dc32886c08823047c643819884cb1724132440d805a26aa096c56d02590ff637482b687ef18e4295435b8bc203441ad407986ce01e487e43f3954228ea1edc3e723c9094612682510bdd0f466698052835711ac0d543cf857a0fda186c845166e0c321e6c1af036239c46f18b37236e211210fc21f096a453a1e2ca9712920d2c52443b58ad6132ca64411d823a25221d5c07100ee118404a41d783ae4b821d3c02d144d0e8e14f8b1b164212b206cc4f901b10e5e2108e208723148c7aa4389935a28a44ff89e30d362882174ceeb1ea60c3c79a414385d2050a10fc21f200107ce0f993108153419c89882e506ce02a4a85416f82de0e0e882941c86ff1b0431d854d24a2221ca0e435b88861cb4a6e4359989e27ac1a58b988663194413b431d8b72500218dcb8118460d2c4e440a7a272029c07143198ca218f4235818e862f16dc91143158bae1de2065c3ff019509d613a8d408287050c6b6430d9c1606e4738408381064422185c35f16ad0c2617f897d10fe271217fc85f13320d6c4b8405390920d640298a6a83770dfc36040a7814e06ea16fc3fb0e462ca216dc14f1b6d0b667e280bc800300041d542cd80020e420e9c00103a505ae000816a857f000487b42bd80021b4215cc0011b610ab60009234854f00049c9429d80020a72150c00111450a5600087b68523000418a4235800208d2147c00106310a2e000841a83ab00040ea427780021caa129c0012965092600094b4848f00049db424580020af211fc001264104860008120847b00049af422f80024c7a10fc0012409085600091fc841300048be41ff8002196a0fcc001085107d6000878483e700047fe41f180023fb20ddc0010b61063e000862a830316dca40417984e61e620b7cb3703dd05a642f944e82c705ec52941618cfa420c32289fa82b316dc2e189ce82a305441d18a2e82a300b414a414f86c648aa00ec60b0039052ea0794ac82470d3409141439086255c19f89528253490c0c74123868a28b2081c6150c3a029486340d982264652067c00102de43da064c0010cf243da061c375181a4fbc2f58be8817b093c88040b78bd6095205ac6eb167502b6819940081370d6452a408f914e2712045c5d50bc22782032d333108a053c947815080bf09040f84053836a11ea027c63d072d)) (q (ReplayFast.packedGroup 6 0x53e28b83fb0e461054057938d070e102c22b8515072504b6054804b004a00c422a840b21ae27fc28b84570a2a3e1a054c055009600c422a87af0f561ec4391876f20961a243459111023a02a428b84730ca219dc2dc85bf271a286c1c3812d24360dfc1d8856b0aea1554510412d899651ac509411da1762822054c7b10d161eac3448055006244444ff94c5142501560258025006211544f9904f13d2015405489e7002a0d62054c7df0fb602a202ad0d713ce145c42a89b52a02267a025c0250822012c02a811d13e61f6c3ef80a9029e267a054c4a31f3a02a41ac411d823a00c402a83fb08aa058c0b28a1b025a28820b2c631206e285c32180f282c7102c012851508ae0154338841100620fec2eb84550b7214d40b19111015a36243d1879b0ad61c8c39687390b263e749c684150be20a1c89f838708b1058e20580250a2a115c08e803100aa012c32885d708aa16e45098a21089a190c8418f871b1a15ac21487af0a3e132c3918473271a0e1c1bf411d80aa012c3288411006211541fd85d706b612a42f382130f461ebc8888fd3135901560258651004a00c422a8a2913ea0154511811d206e287208eca2913ea18ec2ba8a1505c2058c1c383b121f10156514802513ea18c422a80310096194420883fb081604b450e863b08ae145450a8d8d015a058c90f90c50ad60ec450584cb02c9012e0128031009628a44fa8a0104222852025c41100620fec22a804b06b612a416d802500620fec2eb845500a9012e02589fe80ab1ebc3d5872d0e721a24220818122220ec42b587bb0add012e1fd90d72a2a0d6c3d7820f1441009601883fb0bae115401280550996137c02580eb13ee047486b951506b61ebc507820f8de212a2075c4290bee4312025c66f07f6175c2dc8a15140210740b190c50a4a1f3451183b10bf61d6c2b5864f2242164c396873900950156012803108aa015450a863d02c60ec40758a010ca2011c2dc840b132e493c59d822d05be1e8a0b1c3fb0bae16e4220820f0e521c9c2b587210d121e0426a8415058e17c41c38a1d051a0e344b640eb87620edc51180eb0f460b1c8298a1c81d7193c31e85d70b72102c3918739042613542f685a1070e15ac11680cf0cd90156012847d00620fec2eb845502c6128c86b95150f5e1cb439c844103020ec42b58015023a283c1ad864f224212a200ac5b90c8a10bc86b87af0e72060412783fb0bae1cb422180eb08820ecc02a872308261eac3448429058e1354268801482c700941fc87e70fc627dc0b18f9d01510fe6012863d00620fec22a846b07f219dc32885d701661cb439c844103020ec42b5816481671e8c3d780b287f300c482783fb0b721fb43f58a0307f202a43918f9d0f4602ca012c03108aa28a45098809101a0fec2eb85b9004a116c394872d0e4e1c843ad878109aa1054a358b23297a17c222dc809101a0fec2eb8441088626b42dc864720ba10bc21487af01d60f5439c94bb16450096404880d08fa0fec2eb85b9004a0d6c59185f1095215ac12789ad0c8e417421487af07c61cb40f681eb088246241d895150f762882116c22d093100762f28139076e0072056c5b9015a444222cca0d071a258a148ca05071a25820b7d119200e011a0b2d4c901eb11cc90d84c50a2e0a42031c3fb0bae16e4391872d0e72164c20a90c900c61062025cfc5095100c64f189e50062275c05c8633130900c620580f50a221454018845713b6012c26f83190e0e046c0b7885513660cfc4c240f58062102c22b84551f0d00c601884590b72279422a8645085e511c3d787390302093c3d8868b09461f5c3ea89db0a4214940da80f502ca133c83844598fae1f544eb851713b6279420880a91f3a18144ce403193b200c44f24455881621821c5c24102c5008e50e802314150c564c489b7067e27fa094c829025105ee20c83150f0102d64c489ff016a058e82e89a0815311442dc85d50eae1e043cd85250be217b488883e302ca03d41279188804b1e047ce8727227d008e29a802509d61154054802302c630745ac8a292a4209cc0168799119a2a9c8da92d9189203442878e0882c70e2c0b1834b08ce289ca67879b20ca42cc4f2402382c605ec1a4817b01520e2c5ac85290b8232142ec8269189219cc011417b88b22bc40f4896c8153058c6a581630716119c29a885d004a02a42de845b08be48844f2802d02f62a0222fc5cd08be27940168a8103d230fa22fc4670ce64fd43a6834b135e459403c8a2288b702a422d81628153058c624838b08be320c2f380a9095e28a2054c4eb145200b4054445f97e6119c29a885d0ce645943a690ba88b70d2c24f4459946200b44b64163979a0e2c233853510ba265c0b18bcf0b6a436427843158ce60ffc18a44558afa0c942c3438b98aa11545d0402588b2116c1c58467004a18dc22f874f0e9a1d9c38a917b060e121222fcfa108b50b0625782c088b7274c012834b186111660128c5508ab0d2c4fa4163805a058a012cb8917422efc0128b9488a711c417d818e889b113c321920a883b112c3c58fbf0a49082e0cb820a8133026420e444782421e5a21fc35d29ad10de2dc8fc320d2018c3e544258b1a182c1ae908887bf0f7c1f18f7a882325344a784110f363e744a8905d128110861b382e500fa46dc1d1441d8bc6538220dd0670951) (ReplayFast.packedGroup 6 0x6244f389ff13f21d9418d418990aa11cc28a84110c4248b44d389ad133e1d944cd41159fd243fc08a8332827b080419a411ba4863452079c1b5079a068c18640cd88920132025c51710aa19dc074804b2076483c0c4859b03de0c6438388692982046c995404b82ee145c1d9885500960d441b584a9019a18cc19f89c51332513c4e040cd9452270c7be89ac809701540bb851710aa03cc5128a29138626b42ea95011efa1e443d7814309521644396807d019a278c227804a81e7145c42a9087076618cc28b8855027a191c19f80f3138104f628b8855005a26640168101867e0eca048c6b5069d020e04882f10756024403b90eb24860eac6798091236e374c03b8083020239840d982b30766086c1838ec0820301dc073cfe906f1024603b8197032a33cc70f80911dbe490c01d8101056e078c5f08d350c2a1874a3c80e7057e0af4316870f23d9040603b8197032a0244921803b075604f469a84110362374c9d1810123822f8486a8134827b02441d58d3528f21042048c375027a02440f1413d81223b44126818c812302447688e6100ee0cac70f947907660c1c09e8ec08123387c03b8195026a3f74040836701220b6c8e040919da2374c14f81b101224e4476542f1875601dc0cb836701c5020e92183a301060ce215bc3ab1a6a1042159ced91cc20c0c1d9424d8756104403b8289051a3b046e992ff1a6a387c195813da26212a49c8813c83c701dc768818d051a374c9bd80811fba51e20c6c3ab1da2387c0c684111a6a07041b38955095225b430282b10c8e1eb437a831305e60eca0c6c07728f206c46e9937b01023f7209ec2b11d95039e1418dd301ce3b441598fe90b063b64357824d294d045e1b881e30821034e4b68969008225ac21d8fb312b501060038117072604f44188f9900aa010420889690b6a25b40c6895b089e18f41dc84df0ca23fa433683d30ad6034c4ab418d808235d408b4041827a25a409e811712da001c4ad840320f2257c86b87af0e721dbc7cc819312ae43940e8818d0322352402a8393106205dc2da94d3291a10644b3856b05aa18f432781f505e2026425492030f76010492b838f22362fb41a0413d822e0adc09e42db8cee485420783d30632195c0aa42b782860b6c90a840f03ea190432782c108221df43d787ab0dd21a2489d89ad144244c41b182b709510b6e00383930cee28743fc9215081e104418c81f522620cb44d382db0c9e12a43d783fd142d04f608b84030cee001c09e9079144a0d0c4e0826b881e0c6209ecf9921ca14840c989c10686289208bc96104d62822003c007093e28a4003c007022e0edc09e88b312ad04f61db8117027a256ca8e8968827b0edc09e81170b8a3ecc1ea913321ba15ac04589df0d1e1bdc0bb841a87ab045c09e83b70b8a0f547d989dc87ab191c89d879b1f3a022c33e43b7822e14344b0826b86920eca09ec50d1346045c4aa85c51151045e00389c312d601542868a090cf2102c23e8a250baa26b482e87af07661d9c396826b016a0c6417c813d14361d747d489e3022e484a135cb7713c5001e003826b13590ca603787ab0e0a1fcc3a8842484d70c942868007141225ac135864705ee0d5c84787af0f561c1419489e30bc250d427682a6800f0c9400383430d4d0a0684189a8800f001c1928280800f0c941a1908f0f561a2443a913321ba25a4003856b0b6e113402a43b38766262c4c28997132a54744c943b3932a264c0128983132e0edc4c7862f07650f4e90a840f03e90ede1db898707a311b42868f9921de48dc5a043b7932e18c41d9c55f01e50e4e20183d309ce43ba163c9d1004a2892024c049029d0a0614082c681eb19dc07a42a788721572105c6ad054d0546016815080eb01d4105438d836a0f4202fc15700bd0e2e2008b0686ff0f541ef43558cf2114a1a6c1c921cd0a56078848a80e701cc14a434189ca139c02e42e18c1a015216fca5d147a0cfc52a42c990a20b241a594ee85932c7c1a58850858f26644d6834312a90a464cc897f067e26b2143ca6b067e2a9a140c281068a53aa140cac5069a2f4a029c84700a5083e107836306aa2df2107ca3f06ae294a0a0c141041d098e5f08fb92472001211ec341145d08b6140841084270b249404211805a46dc5e2420f9e62050476f830f1e9906b611e9000834b098c0d641818d5a194494d92370c7a0c6402390930009058e21191b71bf9014602881632031053e0a7805503022cdc096418180aa0f1446491b70362376a0a7c3c500aa053c34a8b37036e06946e641659ff6194415f416382724d8a0a7c3c5236e053c0968054829f2cdc464412d834e06bc734411d878a02b6056836306be2d3a056cb1d06ca2f92054d24f077101565098a11142a26344d286470baa2cec3cd8f9d0cf9012e2f08442806317542eb8c48804b00c422a8025009627d4514866f07f6175c2dc9111206e02b43d18a1d0ad61c8c39c863b271a10542f883870a9249442ca896d050e5034511864f0425012e02581b50062115402a80a9025a0474504874f07f6175c39684430e72119c22e8601086d04b601280a90816144c02a803107f6175c22a85b9209e40dc05691110ad61e8c3918739271a10542f8838705220a1c2a884571b1102a605480550096009401884550b7204b488890d70f46053c18a83690715)))) (q (q (q (ReplayFast.packedGroup 6 0x1bac0b040138a2e055427c802d0402015418a8755210e0a4482e80250f561a2459d89d113c63e640be89f2801f0c8c1bb83730cee19643308669001e00b40f382990026048413d819100960aa40a1815504924cac00b829e802700b433b81e1009605aa007c32306e619dc32c86610cd2094c8d88155001e18a423684fb06660b8c009825905be083c143835714d2298c1d68a60802719dc191866104a619a432c91b1001e11b40aa84fb06e607cc17183c5037e4ad4026400f8cd2196433b83230cc2094c8d8815506ee0dcc156800f010a004c166803505ba490c1978075009e14541d0949f265e48ec03d4035853220fc00280db12f604b408b4013810a0c84009883f0286037403e4013810a516491c82b7025e08da007c677055a19a432c83230cc2094c8d8832106ee0dcc333805b0026012488f805f006a03fc01c8ccb0a960554166807b0a2a11f424e8061043a1834118800e8073016c1908049223e19dc11b82c50f76446c1e3854d0072101c08a8ff50b9e01ee170821d0c1a25a416d82e90822257c15a896a806b19dc1658107040e0624138803505f9017e48882cb046e081c0c487bb05320f1a024c07d01f6068a009c677055a19a432c83230cc2094c8d8815506420ddc1b986670026080c88f949f27224d242e5911b00d6017c0568107059a225c2f48899080e13f4131804900f6045a056c41f08ad017e96c8b1b014d004e33486590cee0c8c330825323620554333837306ee0ab402d82cd064203b4872849d00be0a640a180130751017e33486590cee0c8c330825323620554166832106ee0dcc16e9243058602bc9ce91b7015a0f1426d805e815b058c1f991410a4602b2076c51501da048408d82fd05864e7406082c10352013419681b302a10b0e19c87e50c1a0cb2151ccc3088e2c4214cc67708f229b2147c3bf01e9072e514834912d906fe467841082570cd49f991388213419c0a182e5074501a61b881b5236e0b8c59b88cf021203f484084ef005e01a40a490010112012492c804c821306d41718cdb06f20a3c88240d9a36e0b0c58d40cd80aa104408481bd025611240668523165a4344537934f09f2391400393d101b104ae208812b1ed634d49d48f62825710441cf842313aa34c206cca6f0b9a4344139934f236e028c06c90eb039643a414c82a282133b7c1cf8ee0817701541808411037e07b41f98d31236e373c77480d914de4d3c27c891f081611f400391950506042405d918b02550c0620881bf0a463bbc48e8eed21a229bc9a784f9000e465408f8be085df1d8c87d82e2856b533c886864c82330464652421184220ad216dc955158e0d2c55842d1a03e1e8c39c872d0b6e113c9108fc50c0e146a164cf9f0cd9093e1748958848b0b6c661423185a20b2456b844f15b508562ca93d481d7112c2f080ea824f049c1ac42138ce23e748a3869880e30c6428e4035806a00bc0908070840b0d2c20841f98432204430a91fa83cb16dc80e87a30e721064a468c17049e0f8c268947083830d9c03e40c58076031447d418b881a296a0abc24726f20a82092c1f91835023614b825b05dd01ae327856680bf3d9402f8e510382079420881af1d461b9407394df21ca4a6a02fd2431eca4bfc99991b705062f840da818b039200b41d9808d05423bac03582131d463cd408a805f1ea63d0c18084bd1e3901ae0ab92ff05064ccc07d8d95024a042c0358f431992017c9a28f35104e085410286a480d7042c092933325fe17341418d95097a091478e8827095201ac1a9809083af05740eb412f8aee022404285e70f7604bc1e0823100750bc628880070a1d01ee27981af00f50ba6069895c85b7233c21384f2859311445704185830a015215fc9cb004a281a047d0591dfd01a6034808e856f4f749f942b38c2e0c640aa429589be19441dc8b37008d09be59b9144849b1e843d6912e84371cd438a8f9d0f4244ba100c02d076506ee0dd83ae836700b40d941e3a36e0b2a0d9c3630591068e13782a50b320e8a0c4c233201e163a08cc303060e3c5201ec1af00433a1474082b11c1100465268a3314a61bdc51e4009802200241398c450a210026008800924320a7c33c88cd24d20ce4043865f0cae0afc588803d076500461398c451642486414f80110346140a008c2dd24320a7c008832b293e0de2008c00904e6311432b80268013486414f8021002209cc6228b2124320a7c33c81e303660cac1b4800920be04640a48319010e06243dc41b3853e490c0d98be083c70a7c1399201066e06ce19c825f283901464e589d3138e032c4e74021a93e008201ecea706063d5a008c273188a115a004c37906560da41fa8273188a002432a80271a6e0f1487d83bc80130de41b483f5053e4864802800921f645040088410801309cc14f9219200a2c6c62283f527ca0de41b482010012237c48d806700a2015c2918e0505d200f40d890f31555014646f83c50366086c0f188d1027222bc028421b878a296c5a58fad121a31dc09c94290ded06ce0d98cc714b62d2c1138fac84030764030837e83c74d8c47a8927099253220d9cec71d923b147678dcb07c217ac01e82948023019c0d88d9d1be637446d980111bd9003e7518eeb1f06003c7bc41a388da06220c6c63d031e121c3364189841a19e428a85030c26186c3168b1108e6) (ReplayFast.packedGroup 6 0x15ac1539551068610ec07280310bdd00a60118041017600341bb800306ea015431e84df00965324288888d165a0c9c1539551057e343c1634023801a000c1ba8129004600a401785110c7a012426f80a92126011a017c033248a001c1cc802f24b210d2014c029000601341f584a8809b000c0068375248604a44148023005200cc1bb82ab11120bc432f8657057a0e5c654804c8053008c0068028809b0ecc098811880530bc40aa400d86ee000c1ba82eb05ca0bb41a08029248604a4414802317c23ee4237861d283a00340aa8511054215841c5400d868218f40e7800d249e05bc2f482a10a2100a600182eb05da0d041bb863d0176532432882e506ea0c24020805524b601340148047028a02540d2924f09b900a625d813f07660cfc51289e3005226b2017c46b077e0e2a011c3750482008a001c3770005008e1ba802280070dd4001850f009602ec011c8291f9e508c0c992ad04f20774444814c80070dd400180bb10520eac011808d01760dd4921814d11ae05040174023800602ec01183b306ea490c17293b10231023600180bb07560dd492188d7005e05540b68140805f267c4d089ad134653644d7402386ea5132001c05501e2008c45c800304b603ba011c3751f9604dc0408135253600bc0ee80df05ca03b2001c0f106ea22e407783b300062cb428381850046036c0468297097a4fcc0a140db886a47841f894770a8e036c21e402380960dd4a64941d0c76088c01182e517c20bfa001c8b901f20dd432881b5020a077c02e94c9283a219c1f3863b11b2088c001833305060b9422b8309081604446fd40f186ea012c27184e1012a03bc12d817f096209f49d840ef876604dc08c40eda89a050a053c32d014d039e71e81bd1da9037672083030475036e92686e3200d02ce5e2929b0031029e35c83b2813700b44fe408f84ea3112002d1b7000a233a01cc0ff038a0372002cb37000a023c05382e30072026c0a8403985c603f4277803905ca4092053c375000a023c04d81a903d2054204dd1b716422c6c64682090b9a029a047c08f21d6039a047c7710146044c0cc832b226100168db8bc51812028c089800500760664047811a81274f0406d408fa2621dc2029c05321f604aa029c0ed21f64b6403480531dc237f477f808f01de024c0878cfd0d961b34363909903064b4c19d834314a1014e0348053013602ca076d2d9069a01a459b81be81d711442278c1e804300841818e3f1e560ac479c406185f20182059c38d146902c68e0934f013a473a031c64f07a5005608085d7078a1484227801510462a244108a8b0cde16dc7d98a8521ca0c6c22b80eb1b1e02cc00787230e5a1ce42a880631ea63ef49c685c719c241a41288fc502ce03c41ee9100802b04041e280b10bf217ec07690e5020e18cc529844f08fa00545204107878a113c2eb810681db040408480b1078a0404227862f110216dc08b90d715262a7407690dd0f06126a08bc5b70f5e1eac39c80ed19c22c3c54740b1820202c4084831701722a4a084caa716ee2a42058c3c50202113c2eb90e508ae364c6c780b1020f2a9c53994470b720feca8a87af0b262a7c39687391f8a11042f68a3907621f02058c3c5089e363c87285d70b6e407c05c8c170f4620e441a8a7509a2133c391872d0e72079483b8fbd0aa241a418e80b105b1040653e810114fe407c3cd8f9d1502417452b410194fe18cc52140fb81f606dc21840fb9d5a06e470740f59076533a076d04b0d1217f485940bb81760c52072c7810e723e74a8080b3135902f62db85b5143502ee84380af135a010451295010f56412c0a183b3058e278c05d94ad141102ee2e689e3135a54043d7876f0f5a0bdc33a80bb09523f9c51094d307ee286c1e889f2817726b432284a31efa0e240bb8f9913e6119440c8a1b055e05d2057c101008102b61f5837881170b5c20c89e280f718c410d848280bf17ec384404180aa271403d819f138627042db89b3004a3ecc02f89b9008214347cc8403011619dc2e686410c8a190c0908315137e41e426f8fe7052a082c2b0804e8117270c4d985e10cfa1ebc39c808b137254744e0408b936601ec4e1819f09d619dc286846d1f3201041c985cd137a16f44e0948f083226fc16a864f031e04844a5407b827601ea03ed46b076a523203dc9b5116e270a03ac6070c061dea00ec41113c2287c4fe801d0951018631482fb0f7a00ea02fc9b117f60d2c5b4401d844e177c00e404f801e19b2024c61d0cae0aca01cc123047900d628792270a21004e17d803a801f19dc19186610026003c1bb83730cb2199c2908331006a00e414c883f00920cc433b8253000a34cc208404982ca0a8a01cc6670cd2198432c837306ee003c00980350a4211cc07a83310cee0c8c12983212486516491c80770e3e4d24398803b030246a47d1828f0e16016c072803916222c9c83991b723ca078c49481d9023a05cc7a280bd0512068201cc41100724ea469a403980aa02ec5964035864613e429083310cee094c0b28035107e00e420888c9236e0424071403989f20a4c36f812d04aa4b1412c85eb09e500d68338fb92472038c464801782a21042009c00f06420dcc32c86610cd2199c016851702aa13e40098fcf20ce490c19a813d046616742d2854b0aca0804254838915e618cc0e5901d0116)) (q (ReplayFast.packedGroup 6 0x28842158a1b0c76013c2b5855707da160200bc3b300820cfc0018011008228240188a28800700b402080bb0402050c19f8003210e005c28b89e31412015400582c7089e0a4432883ff0bc2080401683570b161fcc4f9908d08d6137c31e844107621314011924f028e489c0474017801600b405d81430402421c0018041067e1754074804b1412005c4f984670c7221cc148401788d61c1c13083b909be18f498081470a2200d41be808e802b12a416b896a8023004452982050029004600a8205078a00540298a330022291c51e867f0f561a243d787232276292c208801707a229042e18048802f014c167801700b6002a008c053059e005451985e30ea601bc2508a410f562914344913b0022292a02dc015203e1e6c7ce90610201014e00a822d082200bc0a84011a26643742b58010802f00543198631148900562088a51002a0cf453440158016297400b80530029016613f80bf2369014e55383c520ba1eac82587af0e5a2a442ea81010a3e42ec1ff844f08822a0c1d88260802b2a9c52e801720ba1eac8258a910202005485d8a82802f10440a8801714e609cc55385d514ba191c33e87af0ede014c0ca8197005e016408081570f621a2c3d6873d0ece100c1e2805b00ba00ec0628479070a2a2400a83b11f922a0a02ec3c502022a9c52e819502ae191c338811b06ea4e64528820d04320bcc54d82290b6a18dc29f8063150611fca35405b8ece0e1c02d826300760dd49cc8a51041a086454d85b50efd016e1c385cd0e721d9c1cd839915362a0c2da86350a7e106410682d52765016651c85cd14ba2a9c54f8ff126b21bdc54d856b04ca07e41cd803a80a71eb438a87af002e29cc20884031f322a0c833920100ee0f14029827303e23ee419b8a5106ea0bec2478c45151202fc21680c50bd1014e1e28739145e53342dd84190201005e2088017005e2a9c52e8a3906c2191c8c887af0e46002c1e285b9009311a4080404786fa4c74164403f85f60be4398864a80270be4009403186ba0ca2017c679084100a63d488ba804711bc1c5401d82062242005c01d0016289a00ec02306962f34005c029008e00740da8a5b0016008c30287ab205a1a244e7913b005e2862014c01d036a296c32383630016457c011401d811a00c400e8c53006200a46018bdb0c8e00fca258c32807f00c40118369248620a400587ab0e9640b43448177184244ec19a833318a2169430a8072805300c4011834513e10076046802d144e00740168048803b008c2e185bd007e007401487551f9a002c011817700da062a024c00b00463ecc4f0403f8046016457940298062314c617802f18f50076018805f1739002e023802908da01ec0da803f0016062c0248f990a0a1a140e183910a1601940fa83670812038c3278845003a49245f1404980a60d44041864f1f5a00a4024850d007e1874898864f00f6002c0c5802300ba016c34090550f5a17fc31986f5162645e45d34053807e020c30e91310316002c03d81b520be014c342804880a706d4029842306c60172041c03f005207d4195818b001601ec0da905f01061a1402e83631dc2058c09c81b113f9020e01f802903ea0cac0c5800b00f606d482f815503a602544fe8139010502560da8b11236e34d203dc07b011b293c102802280f700fc014802d00463f3c4b48349040100fe0058023007e02ec1a58b78807f002c0118345017500a601f80228017008c01f80290016011e018802313e20d2c5ce400b8cee1d54135807b0046011c00583b8808f18f4328847309be013c03d8023079e23fc6a2800b80161a14023407b89be1c1c59b90e50ca218f40f7804e80bf2e140178bc280b300bc8b44031806206d401191550c6201640468465099a191403d821b0eb209347db873d01ee12ac085805f012a06bc9a2409585e6123c0eb405f849a19bc109878f0f36017a046c031011a00a402c80951356344c0114095805a00c2014c51710aa00a2046c09b006101661d38031804600c420880478696293a018ca5b0062455459e80230c8e44ac01fc047176100c63aa802322aa18c401f80590c8e093439e864d0061016659e9154807f008c3188059007e016c8ad805d8046458c513405b8046170c0ac834b1709016601186310582452c323836322ea17144b4403f8cf2108402c803f06c60c2a02cc5e9048d00fe33c8421009a1944239847d04e61e642e682470506100c8aa80d9011a2f8419b827720c60dd40ca93b3163640140608095042e061c052871f078615841ed805b00ba237c0ec80b102a6118c02c803f19924252052c65d00d50256398854500d5023612380d90cf21084026847d04e61e6420182fb05f246d405f80c100761cc4062839523a610b402d8cf91956344412b8f4d06062e42026c247082e0bec17c85e901b20dec0cb8404808f0d2c503403193fa008c1a58ba6805f43742b5802f22660f4401880230696281c4f08fad029627f2018cba717622f1c0a58b90805f00bc33c846b1f5e437412f83a50c7e1944980913307a20c6411f80e906aa493c06782f9223e02043b980731fca45b42f4851f052e0db41bc402f874a18fc32884df26020f4488c80a50a3e00a6011802d04020cfc020402380462a8c0168a24804728940f48c7480070b540018377001a008c05d80410052034c31e84df2992) (ReplayFast.packedGroup 6 0x4400cc003002b0d9c000c015003206d400680010cf20de401182351fd2066c04e881e802b007400c8001005606d400693a3103e005459b803a803b00640da90ea803306d4000800d03d2053a000c001004a003400881e90239004e2498136800f4d3c27c807080030d4401782e52262419c30a861d0c5200040038031001a48e427c93a3003a02cc009801902e2125c387839d03560552018c007004a147a003c001005e419c1a88025002243ac02d4001805e0b9c1729131223e0bec314861d0c2a0d44921906706ee009400882790cf200c400390a3011219b4000864b26a600dc01f871f0afe08542a74001804a09e40189243226212ec00080132472147a000d067004a428c04491310c5200f400080330b3615041c2403380660b9406391310c2a490428a80b30019000683382e5004a09e485c85cf0bce000428f403d8066419c01290a301122cdc17382e52262447c30a82790cf248f403090b90bce01e4145831116220032018d05f231d00be017835120ce00940188011006f027405180148063009489882fb20ce008c0cd402f86a20094011851e8057005c012c02d001900560da800d00b62cdc306400d8016000c00a800d058200c44ff94470f5e1eb439c873d004a0d9c83389ad02ee00ac01780110326282406589e2805f06d41b191590f4d00ae83389ad06ce01544ff8ce90056004428e83630c9a003c4f980ad019900ae0159066804b01544b5843b011612a2006c003002a00341b4801700431484002400d800609cc00a8fb917c205dc00b86150c520034a11804106f231143348fe9006a055200ac0030cf2194400a84a904f20d9c83392430042070401782e50746028c0e881c901ae4cbc1bc803704ba061a010c003002a12a483381772262185401283b3058200841a4824f05b6191c45a40218baa19c421d805512d6278c4d6844f0c8e417421787af0f561ec4142873920961a2c0108a0907fe01d427a4021801e01f200ac3b3007a0b0400a804b0022460c1b287af0f561ba43448b3b004225aa00ac2c100aa0ecc00a834912b654744b0401588760aac4b589e3002a2824134844f085e18040bd403d8bb20aac02a8003007a28a44d682c713c619c433f844f0f5e1eac3d8872d0e72412c3458fc5008a28248a883ff2176004497e844113e60da40948a1b076211ac66f404584e601547e7800f009a005c05e83370c2a01f201ec00304e60aac0128055076618cc022804f00ae27944e9803d05a2168c50584c7009a014400b80d924020cdc20291b505f60314060934680af0ecc319816880a33f3c00b8076809f16dc01289af133a266c7d989a31f9e018c19680f5133d01161d9863300060aac02a85e916761e6c7ce803d0cfe0a0201ec02513ca274c1688247141500c61d98633017202d2010c7a513c5007600c8fdd178900261b38092800b001400140078c2a087a002c325000a2cdc010801120ce01a41a88375003a001c2878cc3179246dc7a48ea71e0a0024703815d021a0a3416d896b12ba25844b680910c8e15ca00ec005004200442c4914f0ec60cdc0aa80f304e60bc2003c01100d20dd40188319038e00140188b370042185417d821f04de007428880350732023c4678006806319e40014005800619e4010801100620dd442291b7000a00241788c26806301a4008402185ba000a00bc01700420d9c87d4021802e00840518be106f2004c007904080430b949d0401780be00c419583750cf2005c27f84f9007a0554328841706324a6c010830508ae4774851804507b61312010c01700be13e400580310cf20cac27f803d02aa105c32882b9032e0dcc1ba801104e608ac010900527660a7c3cf85cd010a02040dd90a32352013c5ee83b2809f17d49fc8b270bd63ba47c080e7126a056a01ec6570cbe063a010c67900620cac02f801709fe0ae427c8501032a002c1b98375038205543288277004200f40278292807b19442628f9f29d200f44328c80809f09cc33c814909760204035932f0bd20a7200bc05f00620cac005837306ea004413986790012014402e905f035a005c027865104ee19740328cb500da0154181805680db07a40934065839a0eca02fc03106e60dd4008851f001233ec372805d81ba08ec0d783b2806300c4008805b0062004401dc39f1a6900c65f082fb0c52070433c8b3720be06b4883838300ba12ec92180110156017c0cd803b09f20e149ad80a720e60464018405f832e147a02ec2fb0706052482f92431fee017c0cb805c80bf0bec01d803f070217a480a925c80bb441c59b8cfb0c1a0ecc1968e9906063d3a02dc3ef0845014e33c81ac802f33ec239801680a31e647ee80a10dc9013e85180a119f500861d9802127220462024cb11249e0ef2020c02500a20c6a010c3b3004212a2018c1b510a22d9c1af8b168047003c1bc4017824a4e74a4d400385a6000c00881e90016005c0578a290766000c008804100aa0cec4b5843f0f561c143d7873906ba02ec239867705ea278c163844f0b9a008c0bb809921c212a413382e51fce0a943288a210f2e10ac08f86c11435008e02a89e3089e0b1c21f87b10d161ebc39c876f0e5a1ba42ea835d1f3227cc29284d303d607b42658651004612a4136835b01a2161415d8445291a08941d885530ad601ac510402392d6203440482ab1fce))) (q (q (ReplayFast.packedGroup 4 0x6c4219401380323f74328865702aa006430e91310caa193c00f833324020cdc008800506ea167413980130a39007600883cb236e20b2009c019002607f4a13882d003a008e0d383c8803b07a4575401b80320dcc08a4019803200b40088003002e007200cccc30036008c28a80190489008e4678cc3003618f42368f9907d213cc011834b1271006e016802b0036143c28f8024803700bc015801100020cac1ba86790c7a0c6428e80250c1a006c03f81cd03fe00d2017c19d0055009658891b7004900ae0028cc3119e076c28e40258022012467d83bc804703ac5c74019801e006427c800d000600b48ed801100020dd40058665016e1b7a007c00f004a0044006801d83d206a2007c025003213e4201800f003a000c83385e903e1007629084f9001a100c3718fe7003a480413991b500b20cdc21682fb01890076008836f071a008c0968b3707ad0066012801100320074012802b000a00441b7905f05de016a015c01d004a1124002850d2536003c27d8011001a19dc000800b20be0cac15c80c325b2017200ec025000a13ec286801d00060014008800d0cee112494d802f236e00aa017c005002200bc32f8053066232ac02d402f8cee00140ca801700220034201844927e200ac9bd8081247d00ae005800101860cac15c401d804a) (ReplayFast.packedGroup 3 0x3ec14d85f5125223c443e824326da010c1ec870120161a4c18f830f0de60d1c0fb83e4800b001c00d8679003207540aa800500120ae40c6929a801312244b24005800e006433c81d502aa009c59b801b00ce0044000837524020cdc002827301aa147415c86c1001e08fc0fe82210cc6021c04f81fb0046092c01c83bb275e0f8c49480fb0be6213c483815e800f006c00c861d0ca2193c32b8655226249240338013010e020411c802d002200040038375066e002400e8273226a24a407d829b0be607ec011815f07c60c3c01490be800f194430e9131005a004400980810cae055400c92490cf2001c00b910926f6)) (q (ReplayFast.packedGroup 2 0x64002800106324a6c33c8019000e00140008319045e020404481d5166e006c19b813302f244d4259865d178a011c7f28097004d0006002801100020dd400a8019166e001c00d86790c2a18a419582f9057a19b41e780c9003a18b488a806701023f94070800909260842002c0110002001419580208013) (ReplayFast.packedGroup 0 0x1a002c001802d0cf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28171 : (runProg 6 (evenMask 217) (s28171,get4 s28171 0) p28171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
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
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h46 h47 h64 h78 h90 h91 h96 h103 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s28171 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4033 u78 78) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z4875 u78 78) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R (R Z5540 u103 103) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2920 57),Z6861,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4252 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,(R (R Z5011 u103 103) u127 127),Z1070,Z1070⟩,⟨Z2151,(R (R Z5865 u120 120) u127 127),Z2151,Z2151⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7103 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4644 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1299 30),(R (R Z5193 u90 90) u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2336,Z6262,Z2336,Z2336⟩,⟨Z3585,(R Z7380 u47 47),Z3585,Z3585⟩⟩,⟨⟨Z619,(R (R Z4785 u78 78) u90 90),Z619,Z619⟩,⟨(R u65 Z1698 65),(R Z5354 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R Z6642 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3826,(R Z7833 u46 46),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4085,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z4896 u78 78) u126 126),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1962,(R Z5668 u120 120),Z1962,Z1962⟩,⟨(R u121 Z2940 121),(R Z6914 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4314 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1124 u94 94),(R Z5050 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2188,(R Z6014 u46 46),Z2188,Z2188⟩,⟨Z3375,(R Z7159 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z4678 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5221 u91 91) u127 127),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6382,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3672,(R Z7562 u46 46),Z3672,Z3672⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4804 u78 78) u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1750,(R (R Z5381 u90 90) u127 127),Z1750,Z1750⟩,⟨(R u117 Z2743 117),(R (R Z6689 u46 46) u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4129 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R Z4940 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1998 u47 47),(R (R Z5741 u103 103) u126 126),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2999,(R Z6989 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z270,(R (R Z4368 u91 91) u127 127),Z270,Z270⟩,⟨Z1163,(R (R Z5086 u90 90) u126 126),Z1163,Z1163⟩,⟨Z2237,(R Z6090 u47 47),Z2237,Z2237⟩,⟨Z3425,(R Z7211 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z518,(R (R Z4736 u78 78) u91 91),Z518,Z518⟩,⟨(R u30 Z1508 30),Z5268,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2598,Z6466,Z2598,Z2598⟩,⟨Z3725,(R Z7674 u46 46),Z3725,Z3725⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4822 u78 78) u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1794,(R Z5403 u90 90),Z1794,Z1794⟩,⟨(R u53 Z2760 53),(R Z6744 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4186 u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1013 68),Z4969,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5821 u112 112) u126 126),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7049 u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4534 u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R Z1207 u32 32),(R (R Z5144 u103 103) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u124 Z2276 124),Z6178,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3498,(R Z7262 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z561 4),(R Z4760 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1571,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1571,Z1571⟩,⟨Z2658,Z6570,Z2658,Z2658⟩,⟨Z3775,(R Z7779 u47 47),Z3775,Z3775⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4855 u78 78) u103 103) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u4 Z1837 4),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),(R Z6775 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4012 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4041 u78 78) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),(R (R Z4881 u78 78) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1917 117),(R Z5559 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2927 57),(R Z6897 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4272 u90 90) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u30 Z1087 30),(R Z5027 u126 126),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2169,Z5958,Z2169,Z2169⟩,⟨Z3331,Z7119,Z3331,Z3331⟩⟩,⟨⟨Z387,(R Z4655 u112 112),Z387,Z387⟩,⟨Z1344,(R Z5198 u90 90),Z1344,Z1344⟩,⟨Z2346,Z6274,Z2346,Z2346⟩,⟨Z3601,Z7499,Z3601,Z3601⟩⟩,⟨⟨Z623,(R (R Z4790 u78 78) u90 90),Z623,Z623⟩,⟨Z1726,(R (R Z5362 u90 90) u127 127),Z1726,Z1726⟩,⟨(R u53 Z2726 53),(R Z6657 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3831,(R Z7838 u46 46),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z4903 u78 78) u126 126) u127 127),Z938,Z938⟩,⟨Z1966,(R Z5696 u126 126),Z1966,Z1966⟩,⟨(R u121 Z2944 121),Z6923,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4330 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1128 u94 94),(R Z5057 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2210 u47 47),Z6034,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3384,(R Z7168 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z461,(R Z4695 u120 120),Z461,Z461⟩,⟨Z1473,Z5229,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6406,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3682,Z7582,Z3682,Z3682⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4808 u78 78) u91 91),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1761,(R (R Z5388 u90 90) u126 126),Z1761,Z1761⟩,⟨(R u117 Z2748 117),(R Z6694 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4146 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4945 u90 90) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2030,(R (R (R Z5752 u103 103) u126 126) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3013 57),(R Z7006 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4406 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1174,(R (R Z5101 u91 91) u127 127),Z1174,Z1174⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨Z3445,Z7221,Z3445,Z3445⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4744 u78 78) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u30 Z1518 30),(R Z5293 u112 112),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2607,(R Z6480 u46 46),Z2607,Z2607⟩,⟨Z3733,(R (R Z7682 u46 46) u47 47),Z3733,Z3733⟩⟩,⟨⟨Z742,(R Z4840 u78 78),Z742,Z742⟩,⟨(R Z1814 u103 103),(R (R Z5411 u90 90) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2785 117),Z6750,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z3988 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4193 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z4977 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),(R (R Z5833 u120 120) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7059,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4548 u103 103) u126 126),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u96 Z1216 96),(R Z5170 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2290 u112 112),Z6202,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3540,(R Z7279 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4764 u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1582 96),(R Z5328 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2665,(R Z6592 u47 47),Z2665,Z2665⟩,⟨Z3782,(R Z7788 u47 47),Z3782,Z3782⟩⟩,⟨⟨(R u16 Z762 16),(R Z4860 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u68 Z1853 68),(R (R Z5497 u91 91) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6799,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4046 u78 78) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,(R (R (R Z4885 u78 78) u112 112) u120 120),Z885,Z885⟩,⟨(R Z1946 u46 46),(R (R Z5571 u112 112) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2932 121),Z6905,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4290 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,(R Z5034 u126 126),Z1103,Z1103⟩,⟨Z2178,Z5978,Z2178,Z2178⟩,⟨Z3351,Z7126,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4660 u112 112) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5202 u90 90),Z1358,Z1358⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6286,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3637,Z7513,Z3637,Z3637⟩⟩,⟨⟨Z640,(R (R Z4794 u78 78) u90 90),Z640,Z640⟩,⟨Z1736,(R (R (R Z5369 u90 90) u103 103) u120 120),Z1736,Z1736⟩,⟨(R u53 Z2735 53),(R Z6662 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4114 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R Z4920 u127 127),Z956,Z956⟩,⟨Z1970,(R (R Z5707 u126 126) u127 127),Z1970,Z1970⟩,⟨(R u57 Z2952 57),(R Z6928 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z243,(R (R Z4342 u91 91) u112 112),Z243,Z243⟩,⟨Z1135,(R (R Z5073 u90 90) u91 91),Z1135,Z1135⟩,⟨Z2222,Z6054,Z2222,Z2222⟩,⟨Z3412,Z7177,Z3412,Z3412⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4714 u120 120) u126 126),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1495 u94 94),(R Z5247 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6426,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3691,(R Z7601 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u30 (R u16 Z666 16) 30),(R Z4814 u78 78),(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,⟨Z1765,(R (R Z5393 u90 90) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2752 117),Z6725,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4162 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4950 u90 90) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2044,(R Z5775 u120 120),Z2044,Z2044⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7024 u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z301,(R Z4498 u120 120),Z301,Z301⟩,⟨Z1180,(R Z5111 u120 120),Z1180,Z1180⟩,⟨Z2249,Z6142,Z2249,Z2249⟩,⟨Z3472,(R Z7234 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4750 u78 78) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1553,(R Z5302 u127 127),Z1553,Z1553⟩,⟨Z2613,Z6506,Z2613,Z2613⟩,⟨Z3739,(R Z7719 u46 46),Z3739,Z3739⟩⟩,⟨⟨Z746,(R (R Z4847 u78 78) u126 126),Z746,Z746⟩,⟨(R u4 Z1822 4),(R (R Z5424 u91 91) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,Z6759,Z2806,Z2806⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4206,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z4998 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2119 121),(R (R Z5845 u112 112) u126 126),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7065 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4566,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R (R Z5177 u112 112) u127 127),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6218 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3548,(R (R Z7287 u46 46) u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4769 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),(R Z5332 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2690 u60 60),Z6610,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3792,(R Z7804 u46 46),Z3792,Z3792⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4864 u78 78) u120 120),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u68 Z1860 68),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2883 u64 64),Z6823,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4021 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4062 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R Z4890 u78 78) u120 120),Z897,Z897⟩,⟨Z1954,(R (R Z5582 u120 120) u126 126),Z1954,Z1954⟩,⟨(R u121 Z2936 121),Z6910,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4306 u90 90) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,(R (R Z5041 u112 112) u127 127),Z1115,Z1115⟩,⟨Z2184,Z5998,Z2184,Z2184⟩,⟨Z3357,(R Z7142 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4670 u112 112) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),(R Z5208 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6366,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3644,(R Z7535 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4799 u78 78) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1743,(R (R Z5375 u90 90) u112 112),Z1743,Z1743⟩,⟨(R u117 Z2739 117),(R Z6674 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4119 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R Z4935 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1974,(R (R Z5723 u103 103) u126 126),Z1974,Z1974⟩,⟨(R u57 Z2956 57),Z6976,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z251,(R (R Z4355 u91 91) u120 120),Z251,Z251⟩,⟨Z1153,(R Z5079 u90 90),Z1153,Z1153⟩,⟨Z2232,Z6078,Z2232,Z2232⟩,⟨Z3418,Z7182,Z3418,Z3418⟩⟩,⟨⟨Z512,(R (R Z4720 u120 120) u127 127),Z512,Z512⟩,⟨Z1499,(R (R Z5261 u103 103) u112 112),Z1499,Z1499⟩,⟨Z2576,(R Z6438 u47 47),Z2576,Z2576⟩,⟨Z3710,(R Z7639 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u16 Z707 16),(R Z4818 u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1787,(R (R Z5398 u90 90) u112 112),Z1787,Z1787⟩,⟨(R u53 Z2756 53),Z6734,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z3959 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4171,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4959 u91 91) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5800 u112 112) u126 126),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7039,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z321,(R Z4514 u103 103),Z321,Z321⟩,⟨Z1195,(R Z5131 u112 112),Z1195,Z1195⟩,⟨(R Z2267 u60 60),(R Z6158 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3491,(R Z7244 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z554 4),(R Z4756 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1567,(R (R Z5312 u126 126) u127 127),Z1567,Z1567⟩,⟨Z2639,(R Z6520 u46 46),Z2639,Z2639⟩,⟨Z3759,(R Z7728 u46 46),Z3759,Z3759⟩⟩,⟨⟨Z750,(R (R Z4851 u78 78) u103 103),Z750,Z750⟩,⟨(R u4 Z1831 4),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z6768,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4230,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z5006 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2126 121),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7089,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4606 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z5186 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z6226,Z2325,Z2325⟩,⟨Z3579,(R Z7349 u46 46),Z3579,Z3579⟩⟩,⟨⟨Z602,(R (R Z4780 u78 78) u120 120),Z602,Z602⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z5336 u90 90) u120 120),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u124 Z2701 124),Z6622,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3801,(R Z7820 u47 47),Z3801,Z3801⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R Z4870 u78 78),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨Z1871,(R Z5528 u120 120),Z1871,Z1871⟩,⟨(R u57 Z2915 57),Z6834,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4025 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4034 u78 78) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4876 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),(R Z5547 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2921 57),(R Z6870 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4254 u90 90) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R Z5019 u126 126),Z1076,Z1076⟩,⟨(R Z2159 u46 46),(R (R Z5868 u126 126) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7107,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4650 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1300 30),(R Z5194 u90 90),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2342,Z6266,Z2342,Z2342⟩,⟨Z3586,(R Z7384 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z620,(R (R Z4787 u78 78) u90 90),Z620,Z620⟩,⟨(R u65 Z1700 65),(R (R Z5356 u90 90) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),(R Z6644 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3827,(R Z7834 u47 47),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4087,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z916 u90 90),(R (R Z4897 u78 78) u127 127),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1963,(R Z5678 u126 126),Z1963,Z1963⟩,⟨(R u121 Z2941 121),Z6919,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4322 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,(R (R Z5052 u120 120) u126 126),Z1125,Z1125⟩,⟨Z2189,(R Z6018 u47 47),Z2189,Z2189⟩,⟨Z3376,(R Z7160 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z436,(R Z4679 u120 120),Z436,Z436⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5223,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u16 Z2472 16),(R Z6386 u46 46),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3675,Z7567,Z3675,Z3675⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4805 u78 78) u91 91),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1752,(R Z5382 u90 90),Z1752,Z1752⟩,⟨(R u117 Z2744 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4130 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4941 u90 90) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2001 u47 47),(R (R Z5745 u103 103) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3010 57),Z7003,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4380 u103 103),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1165,(R (R Z5087 u90 90) u127 127),Z1165,Z1165⟩,⟨Z2238,Z6094,Z2238,Z2238⟩,⟨Z3427,(R Z7212 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z523,(R Z4737 u78 78),Z523,Z523⟩,⟨(R u30 Z1509 30),(R Z5285 u112 112),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2599,Z6470,Z2599,Z2599⟩,⟨Z3727,(R Z7675 u47 47),Z3727,Z3727⟩⟩,⟨⟨Z716,(R (R Z4824 u78 78) u126 126),Z716,Z716⟩,⟨Z1799,(R (R Z5404 u90 90) u120 120),Z1799,Z1799⟩,⟨(R u53 Z2761 53),(R Z6745 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4187 u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1015 68),Z4970,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨(R u124 Z3092 124),(R Z7050 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4538 u103 103) u120 120),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R Z1208 u32 32),(R (R Z5146 u103 103) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u124 Z2278 124),Z6182,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3500,(R Z7269 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4761 u78 78) u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1572,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1572,Z1572⟩,⟨Z2660,Z6578,Z2660,Z2660⟩,⟨Z3776,(R Z7783 u46 46),Z3776,Z3776⟩⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4857 u78 78) u103 103) u126 126),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u4 Z1838 4),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),(R Z6776 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4013 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4042 u78 78) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R (R Z4882 u78 78) u127 127),Z859,Z859⟩,⟨Z1924,(R Z5564 u126 126),Z1924,Z1924⟩,⟨(R u57 Z2928 57),(R Z6898 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4274 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R Z5028 u127 127),Z1088,Z1088⟩,⟨Z2173,Z5962,Z2173,Z2173⟩,⟨Z3337,Z7122,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R Z4656 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R Z5199 u90 90),Z1346,Z1346⟩,⟨Z2347,(R Z6278 u46 46),Z2347,Z2347⟩,⟨Z3613,Z7501,Z3613,Z3613⟩⟩,⟨⟨Z637,(R (R Z4791 u78 78) u90 90),Z637,Z637⟩,⟨Z1729,(R (R Z5364 u90 90) u103 103),Z1729,Z1729⟩,⟨(R u53 Z2728 53),(R Z6658 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3833,(R (R Z7843 u46 46) u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z4905 u90 90),Z940,Z940⟩,⟨Z1967,(R Z5700 u126 126),Z1967,Z1967⟩,⟨(R u121 Z2945 121),Z6924,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4334 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,(R Z5058 u91 91),Z1129,Z1129⟩,⟨(R Z2212 u47 47),Z6038,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3385,(R Z7170 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z462,(R Z4696 u120 120),Z462,Z462⟩,⟨Z1485,Z5230,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6414,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3683,(R Z7584 u46 46),Z3683,Z3683⟩⟩,⟨⟨(R u30 Z660 30),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1762,(R (R Z5389 u90 90) u127 127),Z1762,Z1762⟩,⟨(R u117 Z2749 117),(R Z6702 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4150,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z4946 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2032,(R Z5766 u126 126),Z2032,Z2032⟩,⟨(R u57 Z3014 57),(R Z7019 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4407 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1176,Z5103,Z1176,Z1176⟩,⟨Z2242,Z6122,Z2242,Z2242⟩,⟨Z3469,(R Z7223 u46 46),Z3469,Z3469⟩⟩,⟨⟨Z541,(R Z4746 u78 78),Z541,Z541⟩,⟨(R u30 Z1519 30),(R (R Z5294 u112 112) u120 120),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2608,Z6486,Z2608,Z2608⟩,⟨Z3735,Z7699,Z3735,Z3735⟩⟩,⟨⟨Z743,(R Z4841 u78 78),Z743,Z743⟩,⟨Z1815,(R (R (R Z5413 u90 90) u120 120) u126 126),Z1815,Z1815⟩,⟨(R u117 Z2786 117),Z6751,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z3989 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4194 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R Z4978 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2112 121),(R (R Z5837 u126 126) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 Z3098 124),Z7060,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4550 u103 103) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),(R Z5173 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨Z3543,(R Z7280 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4766 u78 78) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1587 96),(R (R Z5329 u90 90) u103 103),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2666,Z6594,Z2666,Z2666⟩,⟨Z3786,(R (R Z7791 u46 46) u47 47),Z3786,Z3786⟩⟩,⟨⟨(R u16 Z765 16),(R (R Z4861 u78 78) u112 112),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u68 Z1854 68),(R (R Z5498 u91 91) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2878,(R Z6803 u47 47),Z2878,Z2878⟩,(R Z4017 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4047 u78 78) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R (R (R Z4887 u78 78) u112 112) u126 126),Z887,Z887⟩,⟨Z1947,(R Z5575 u126 126),Z1947,Z1947⟩,⟨(R u121 Z2933 121),Z6906,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4292 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨Z2180,Z5982,Z2180,Z2180⟩,⟨Z3352,Z7137,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4666 u112 112) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,(R (R Z5204 u90 90) u120 120),Z1367,Z1367⟩,⟨(R (R Z2399 u78 78) u126 126),Z6350,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3639,Z7516,Z3639,Z3639⟩⟩,⟨⟨Z641,(R (R (R Z4795 u78 78) u90 90) u120 120),Z641,Z641⟩,⟨Z1738,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1738,Z1738⟩,⟨(R u53 Z2736 53),(R Z6663 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z4921 u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1971,(R (R Z5713 u103 103) u120 120),Z1971,Z1971⟩,⟨(R u57 Z2953 57),(R Z6929 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z248,(R (R Z4344 u91 91) u112 112),Z248,Z248⟩,⟨Z1137,(R Z5074 u90 90),Z1137,Z1137⟩,⟨Z2224,Z6058,Z2224,Z2224⟩,⟨Z3413,Z7179,Z3413,Z3413⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4716 u120 120) u126 126),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1496 u94 94),(R Z5251 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6430,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3696,(R Z7619 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4815 u78 78) u103 103),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1770,(R (R Z5395 u90 90) u126 126),Z1770,Z1770⟩,⟨Z2753,Z6726,Z2753,Z2753⟩,(R Z3930 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4163 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4951 u90 90) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2052,(R (R Z5785 u120 120) u127 127),Z2052,Z2052⟩,⟨(R u121 Z3039 121),(R Z7027 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z302,(R Z4499 u120 120),Z302,Z302⟩,⟨Z1181,(R Z5113 u126 126),Z1181,Z1181⟩,⟨Z2253,Z6146,Z2253,Z2253⟩,⟨Z3475,(R Z7235 u47 47),Z3475,Z3475⟩⟩,⟨⟨Z546,(R (R Z4752 u78 78) u90 90),Z546,Z546⟩,⟨Z1564,(R Z5306 u127 127),Z1564,Z1564⟩,⟨Z2623,Z6510,Z2623,Z2623⟩,⟨Z3741,(R Z7720 u47 47),Z3741,Z3741⟩⟩,⟨⟨Z747,(R (R Z4848 u78 78) u127 127),Z747,Z747⟩,⟨(R u4 Z1825 4),(R (R Z5429 u91 91) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),(R Z6760 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4214,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z5000 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2121 121),(R (R Z5846 u112 112) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7066,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4582 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),(R Z5179 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6220 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3550,(R Z7290 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z592 68),(R Z4775 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5333 u90 90) u112 112),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2691 u60 60),(R Z6614 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3795,Z7806,Z3795,Z3795⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),(R (R Z4866 u78 78) u126 126),(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u68 Z1862 68),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2884 u64 64),Z6824,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4076,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z911 u90 90),(R (R Z4892 u78 78) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1957,(R (R Z5583 u120 120) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2937 121),Z6911,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4308 u90 90) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,(R Z5045 u126 126),Z1118,Z1118⟩,⟨Z2185,Z6002,Z2185,Z2185⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4672 u112 112) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1418 u60 60),(R Z5210 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6370,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3647,(R Z7536 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4801 u78 78) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1744,(R Z5376 u90 90),Z1744,Z1744⟩,⟨(R u117 Z2740 117),(R Z6678 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z4936 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1975,(R (R Z5730 u103 103) u126 126),Z1975,Z1975⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6978 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z254,(R (R Z4361 u91 91) u126 126),Z254,Z254⟩,⟨Z1155,(R (R Z5081 u90 90) u112 112),Z1155,Z1155⟩,⟨Z2233,Z6082,Z2233,Z2233⟩,⟨Z3420,Z7183,Z3420,Z3420⟩⟩,⟨⟨Z514,(R (R Z4730 u126 126) u127 127),Z514,Z514⟩,⟨(R u30 Z1505 30),(R Z5262 u103 103),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2581,Z6442,Z2581,Z2581⟩,⟨Z3718,(R Z7640 u47 47),Z3718,Z3718⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4819 u78 78) u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1789,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1789,Z1789⟩,⟨(R u53 Z2757 53),Z6736,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4174 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4962 u91 91) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5812 u120 120) u126 126),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3086 124),Z7042,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z328,(R Z4520 u103 103),Z328,Z328⟩,⟨Z1198,(R Z5134 u120 120),Z1198,Z1198⟩,⟨(R Z2268 u60 60),(R Z6160 u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3493,(R Z7245 u47 47),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4757 u78 78) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R (R Z5313 u90 90) u91 91),Z1568,Z1568⟩,⟨Z2645,(R Z6522 u47 47),Z2645,Z2645⟩,⟨Z3761,(R Z7730 u47 47),Z3761,Z3761⟩⟩,⟨⟨Z751,(R (R (R Z4852 u78 78) u103 103) u112 112),Z751,Z751⟩,⟨(R u4 Z1833 4),(R (R Z5469 u91 91) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z6770,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4009 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4238 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R Z5007 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2128 121),(R (R Z5859 u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7090,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4614 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R Z5188 u120 120) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2328,Z6238,Z2328,Z2328⟩,⟨Z3581,Z7365,Z3581,Z3581⟩⟩,⟨⟨Z603,(R (R Z4782 u78 78) u126 126),Z603,Z603⟩,⟨(R u1 Z1663 1),(R (R Z5338 u90 90) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),Z6630,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3803,Z7821,Z3803,Z3803⟩⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R Z4871 u78 78),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u53 Z1874 53),(R Z5530 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2916 57),(R Z6852 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4027 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4035 u78 78) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4877 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),(R Z5549 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2922 57),(R Z6871 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4256 u90 90) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u30 Z1078 30),Z5021,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2161 u46 46),(R (R (R Z5871 u120 120) u126 126) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3237 u47 47),(R Z7114 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4651 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,(R Z5196 u90 90),Z1302,Z1302⟩,⟨Z2344,Z6270,Z2344,Z2344⟩,⟨Z3591,(R (R Z7392 u46 46) u47 47),Z3591,Z3591⟩⟩,⟨⟨Z621,(R (R (R Z4788 u78 78) u90 90) u103 103),Z621,Z621⟩,⟨Z1706,(R (R Z5359 u90 90) u120 120),Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z6646,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3829,Z7835,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R (R Z4899 u78 78) u120 120) u126 126),Z917,Z917⟩,⟨Z1964,(R Z5685 u126 126),Z1964,Z1964⟩,⟨(R u121 Z2942 121),Z6920,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4326 u91 91) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1126 u94 94),(R (R Z5053 u120 120) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨Z3378,(R Z7164 u47 47),Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4680 u120 120),Z440,Z440⟩,⟨Z1447,Z5226,Z1447,Z1447⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6394,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3677,(R Z7574 u46 46),Z3677,Z3677⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1755,(R (R Z5383 u90 90) u112 112),Z1755,Z1755⟩,⟨(R u117 Z2745 117),(R (R Z6691 u46 46) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4142,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z4942 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2002 u47 47),(R (R Z5746 u103 103) u127 127),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3011 57),Z7004,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4382,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1167,(R Z5088 u91 91),Z1167,Z1167⟩,⟨Z2239,Z6106,Z2239,Z2239⟩,⟨Z3430,Z7215,Z3430,Z3430⟩⟩,⟨⟨Z526,(R Z4739 u78 78),Z526,Z526⟩,⟨(R u30 Z1510 30),(R Z5290 u126 126),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2601,Z6474,Z2601,Z2601⟩,⟨Z3729,(R Z7678 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z717,(R (R Z4825 u78 78) u127 127),Z717,Z717⟩,⟨Z1805,(R (R Z5407 u90 90) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2762 53),Z6746,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z3986 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4190 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z4972 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2086 57),(R Z5826 u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7054,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z334,(R (R Z4539 u103 103) u120 120),Z334,Z334⟩,⟨(R u96 Z1210 96),(R Z5155 u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u124 Z2282 124),Z6190,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3501,(R Z7274 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4762 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1573,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1573,Z1573⟩,⟨Z2661,Z6582,Z2661,Z2661⟩,⟨Z3778,(R Z7784 u47 47),Z3778,Z3778⟩⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u68 Z1848 68),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),Z6777,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4043 u78 78) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,(R (R Z4883 u78 78) u112 112),Z864,Z864⟩,⟨Z1937,(R (R Z5568 u112 112) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2929 57),Z6901,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4286 u90 90) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u30 Z1090 30),(R Z5029 u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2175,Z5966,Z2175,Z2175⟩,⟨Z3339,Z7123,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4657 u112 112) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5200 u90 90),Z1347,Z1347⟩,⟨Z2379,(R Z6282 u47 47),Z2379,Z2379⟩,⟨Z3620,(R Z7509 u47 47),Z3620,Z3620⟩⟩,⟨⟨Z638,(R (R (R Z4792 u78 78) u90 90) u112 112),Z638,Z638⟩,⟨Z1734,(R (R Z5365 u90 90) u103 103),Z1734,Z1734⟩,⟨(R u53 Z2729 53),(R Z6660 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3835,(R Z7844 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4107 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z4907,Z942,Z942⟩,⟨Z1968,(R (R Z5703 u120 120) u126 126),Z1968,Z1968⟩,⟨Z2946,Z6925,Z2946,Z2946⟩⟩,⟨⟨Z225,(R Z4338 u91 91),Z225,Z225⟩,⟨Z1132,Z5059,Z1132,Z1132⟩,⟨(R Z2215 u47 47),Z6046,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3386,Z7175,Z3386,Z3386⟩⟩,⟨⟨Z466,(R Z4706 u127 127),Z466,Z466⟩,⟨Z1487,(R Z5233 u126 126),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6418,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3684,Z7586,Z3684,Z3684⟩⟩,⟨⟨(R u16 Z663 16),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1763,(R (R Z5390 u90 90) u112 112),Z1763,Z1763⟩,⟨(R u117 Z2750 117),(R Z6704 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,⟨(R u4 Z987 4),(R Z4947 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2033,(R (R Z5770 u112 112) u120 120),Z2033,Z2033⟩,⟨(R u57 Z3015 57),Z7022,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z281,(R Z4414 u126 126),Z281,Z281⟩,⟨Z1177,(R Z5104 u103 103),Z1177,Z1177⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,⟨Z3470,(R Z7224 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4747 u78 78) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u30 Z1520 30),(R (R Z5296 u112 112) u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2610,Z6498,Z2610,Z2610⟩,⟨Z3737,(R Z7701 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z744,(R (R Z4842 u78 78) u112 112),Z744,Z744⟩,⟨(R Z1817 u103 103),(R (R (R Z5414 u90 90) u120 120) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2789 117),Z6755,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4196 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R Z4991 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2115 121),(R (R Z5841 u112 112) u126 126),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 Z3102 124),Z7062,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4552 u103 103) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z5174 u112 112) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2313,Z6210,Z2313,Z2313⟩,⟨Z3546,(R Z7283 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4767 u78 78) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1593,(R Z5330 u90 90),Z1593,Z1593⟩,⟨Z2667,Z6602,Z2667,Z2667⟩,⟨Z3787,(R Z7799 u46 46),Z3787,Z3787⟩⟩,⟨⟨(R u16 Z767 16),(R Z4862 u78 78),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨(R u68 Z1857 68),(R (R Z5502 u91 91) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2880 u64 64),Z6813,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4019 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4048 u78 78) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z888,(R (R (R Z4888 u78 78) u112 112) u127 127),Z888,Z888⟩,⟨(R Z1948 u46 46),(R Z5576 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2934 121),Z6908,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4296 u90 90),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1108,(R (R Z5038 u112 112) u120 120),Z1108,Z1108⟩,⟨Z2181,Z5986,Z2181,Z2181⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4667 u112 112) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R (R Z5206 u90 90) u126 126),Z1394,Z1394⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6354,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3641,(R Z7518 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z644,(R (R (R Z4797 u78 78) u90 90) u126 126),Z644,Z644⟩,⟨Z1739,(R (R (R Z5372 u90 90) u103 103) u127 127),Z1739,Z1739⟩,⟨(R u117 Z2737 117),(R Z6664 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4117 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R Z4922 u91 91),Z966,Z966⟩,⟨Z1972,(R (R Z5715 u103 103) u126 126),Z1972,Z1972⟩,⟨(R u57 Z2954 57),(R Z6967 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z249,(R Z4346 u91 91),Z249,Z249⟩,⟨Z1146,(R (R Z5077 u90 90) u103 103),Z1146,Z1146⟩,⟨Z2225,Z6070,Z2225,Z2225⟩,⟨Z3415,Z7180,Z3415,Z3415⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4718 u120 120) u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1497 u94 94),(R Z5256 u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,(R Z6434 u46 46),Z2560,Z2560⟩,⟨Z3707,(R Z7620 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z705,(R Z4816 u78 78),Z705,Z705⟩,⟨Z1773,(R (R Z5396 u90 90) u127 127),Z1773,Z1773⟩,⟨(R u53 Z2754 53),(R Z6728 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4166,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4952 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2056,(R (R Z5788 u126 126) u127 127),Z2056,Z2056⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7028 u47 47),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z303,(R Z4506 u126 126),Z303,Z303⟩,⟨Z1182,(R Z5114 u127 127),Z1182,Z1182⟩,⟨Z2264,Z6150,Z2264,Z2264⟩,⟨Z3488,Z7242,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4753 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1565,(R (R Z5308 u120 120) u126 126),Z1565,Z1565⟩,⟨Z2634,Z6514,Z2634,Z2634⟩,⟨Z3756,(R Z7724 u47 47),Z3756,Z3756⟩⟩,⟨⟨Z748,(R (R Z4849 u78 78) u103 103),Z748,Z748⟩,⟨(R u4 Z1827 4),(R (R Z5430 u91 91) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z6761 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4005 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4218,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z5001 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2123 121),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7086,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4593 u112 112),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1242 57),(R Z5181 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R Z6222 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3575,Z7327,Z3575,Z3575⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4777 u78 78) u112 112),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5334 u90 90),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u124 Z2694 124),(R Z6618 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3799,Z7810,Z3799,Z3799⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4867 u78 78) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u68 Z1863 68),(R Z5521 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2885 u64 64),(R Z6825 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4080 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z913,(R (R Z4893 u78 78) u127 127),Z913,Z913⟩,⟨Z1959,(R (R Z5586 u126 126) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2938 121),Z6912,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4310 u90 90) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z5046 u127 127),Z1121,Z1121⟩,⟨Z2186,Z6006,Z2186,Z2186⟩,⟨Z3372,(R Z7148 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),Z4674,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5215 u91 91) u112 112),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6374,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3651,(R Z7554 u47 47),Z3651,Z3651⟩⟩,⟨⟨(R Z648 u78 78),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1746,(R (R Z5378 u90 90) u120 120),Z1746,Z1746⟩,⟨(R u117 Z2741 117),(R Z6680 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4126 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z4937 u90 90) u91 91),Z970,Z970⟩,⟨Z1976,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1976,Z1976⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6986,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z257,(R (R Z4362 u91 91) u126 126),Z257,Z257⟩,⟨Z1158,(R Z5082 u90 90),Z1158,Z1158⟩,⟨Z2234,(R Z6086 u46 46),Z2234,Z2234⟩,⟨Z3422,(R Z7184 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z515,(R Z4733 u78 78),Z515,Z515⟩,⟨(R u30 Z1506 30),(R (R Z5264 u103 103) u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2582,Z6450,Z2582,Z2582⟩,⟨Z3719,Z7641,Z3719,Z3719⟩⟩,⟨⟨(R u16 Z710 16),(R Z4820 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1790,(R (R (R Z5401 u90 90) u112 112) u126 126),Z1790,Z1790⟩,⟨(R u53 Z2758 53),Z6739,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4175 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4964 u91 91) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5816 u126 126) u127 127),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7047,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4528 u103 103) u112 112),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1203 u32 32),(R Z5136 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2270,Z6162,Z2270,Z2270⟩,⟨Z3495,Z7259,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4758 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1569,(R (R (R Z5316 u90 90) u91 91) u103 103),Z1569,Z1569⟩,⟨Z2646,(R Z6524 u47 47),Z2646,Z2646⟩,⟨Z3762,(R Z7772 u46 46),Z3762,Z3762⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4853 u78 78) u103 103),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u4 Z1834 4),(R Z5476 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z6773,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4246 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5008 u103 103) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2136,(R (R Z5862 u126 126) u127 127),Z2136,Z2136⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7091 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4624 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5189 u120 120) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2330,Z6246,Z2330,Z2330⟩,⟨Z3582,(R Z7366 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z609,(R (R Z4783 u78 78) u127 127),Z609,Z609⟩,⟨(R u65 Z1689 65),(R (R Z5339 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2707 124),Z6634,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3806,(R Z7824 u47 47),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4872 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R (R Z5535 u103 103) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2917 57),(R Z6853 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4036 u78 78) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z4879 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),(R Z5557 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2926 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4266 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1079,(R Z5022 u112 112),Z1079,Z1079⟩,⟨Z2166,Z5954,Z2166,Z2166⟩,⟨Z3319,(R Z7115 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R Z384 u80 80),(R Z4652 u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u30 Z1305 30),(R (R Z5197 u90 90) u103 103),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3596,(R Z7393 u46 46),Z3596,Z3596⟩⟩,⟨⟨Z622,(R (R Z4789 u78 78) u90 90),Z622,Z622⟩,⟨Z1712,(R (R Z5361 u90 90) u126 126),Z1712,Z1712⟩,⟨(R u53 Z2725 53),Z6654,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3830,(R (R Z7837 u46 46) u47 47),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4096 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R (R (R Z4900 u78 78) u120 120) u127 127),Z935,Z935⟩,⟨Z1965,(R (R Z5691 u112 112) u126 126),Z1965,Z1965⟩,⟨(R u121 Z2943 121),Z6921,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4328 u91 91) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1127 u94 94),(R (R Z5056 u126 126) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨Z3382,(R (R Z7167 u46 46) u47 47),Z3382,Z3382⟩⟩,⟨⟨Z459,(R Z4686 u126 126),Z459,Z459⟩,⟨(R u30 Z1450 30),(R Z5228 u112 112),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2507,Z6402,Z2507,Z2507⟩,⟨Z3680,Z7576,Z3680,Z3680⟩⟩,⟨⟨(R u30 (R u16 Z655 16) 30),(R (R Z4807 u78 78) u91 91),(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,⟨Z1760,(R (R Z5386 u90 90) u120 120),Z1760,Z1760⟩,⟨(R u117 Z2747 117),(R (R Z6692 u46 46) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4143,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z4944 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2003 u47 47),(R (R (R Z5748 u103 103) u120 120) u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7005 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z277,Z4399,Z277,Z277⟩,⟨Z1172,(R (R Z5100 u91 91) u126 126),Z1172,Z1172⟩,⟨Z2240,Z6114,Z2240,Z2240⟩,⟨Z3441,Z7216,Z3441,Z3441⟩⟩,⟨⟨Z532,(R Z4742 u78 78),Z532,Z532⟩,⟨(R u30 Z1517 30),(R Z5292 u112 112),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2602,(R Z6478 u46 46),Z2602,Z2602⟩,⟨Z3732,(R Z7679 u47 47),Z3732,Z3732⟩⟩,⟨⟨Z722,(R (R Z4838 u78 78) u103 103),Z722,Z722⟩,⟨(R Z1813 u103 103),(R (R Z5408 u90 90) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2763 53),Z6748,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z3987 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4192 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R Z4975 u120 120),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5830 u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7056,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4546 u103 103) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R Z5163 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u124 Z2284 124),Z6198,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3503,(R Z7275 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z566 4),(R Z4763 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1581 96),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2663,(R Z6586 u46 46),Z2663,Z2663⟩,⟨Z3780,(R Z7787 u46 46),Z3780,Z3780⟩⟩,⟨⟨Z757,(R Z4859 u78 78),Z757,Z757⟩,⟨(R u68 Z1851 68),(R Z5494 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2845 117),Z6798,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4015 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4044 u78 78) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z4884 u78 78) u112 112),Z882,Z882⟩,⟨(R Z1945 u46 46),(R (R Z5570 u112 112) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2930 121),Z6904,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z175,(R (R Z4287 u90 90) u112 112),Z175,Z175⟩,⟨(R u30 Z1093 30),Z5030,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2177,Z5974,Z2177,Z2177⟩,⟨Z3341,(R Z7124 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4659 u112 112) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R (R Z5201 u90 90) u112 112),Z1349,Z1349⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R Z6284 u47 47),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3633,Z7510,Z3633,Z3633⟩⟩,⟨⟨Z639,(R (R Z4793 u78 78) u90 90),Z639,Z639⟩,⟨Z1735,(R (R (R Z5366 u90 90) u103 103) u112 112),Z1735,Z1735⟩,⟨(R u53 Z2731 53),(R Z6661 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3837,(R (R Z7849 u46 46) u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R Z4919 u126 126),Z950,Z950⟩,⟨Z1969,(R (R Z5704 u120 120) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2951 57),Z6926,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z228,(R (R Z4341 u91 91) u112 112),Z228,Z228⟩,⟨Z1134,(R Z5072 u127 127),Z1134,Z1134⟩,⟨Z2220,Z6050,Z2220,Z2220⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩,⟨⟨Z470,(R Z4708 u127 127),Z470,Z470⟩,⟨Z1490,(R Z5234 u127 127),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3686,Z7599,Z3686,Z3686⟩⟩,⟨⟨(R u30 (R u16 Z664 16) 30),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,⟨Z1764,(R Z5391 u90 90),Z1764,Z1764⟩,⟨(R u117 Z2751 117),Z6719,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4158,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4948 u90 90) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2038,(R (R Z5772 u112 112) u126 126),Z2038,Z2038⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7023 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z289,Z4474,Z289,Z289⟩,⟨Z1179,(R Z5108 u112 112),Z1179,Z1179⟩,⟨Z2247,Z6138,Z2247,Z2247⟩,⟨Z3471,Z7225,Z3471,Z3471⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4749 u78 78) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5297 u112 112) u127 127),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2611,Z6502,Z2611,Z2611⟩,⟨Z3738,(R Z7702 u47 47),Z3738,Z3738⟩⟩,⟨⟨Z745,(R (R Z4845 u78 78) u120 120),Z745,Z745⟩,⟨Z1818,(R (R (R Z5417 u90 90) u126 126) u127 127),Z1818,Z1818⟩,⟨(R (R Z2805 u120 120) u126 126),Z6758,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4198,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R Z4995 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2117 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7064 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4564 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R Z1231 u120 120),(R (R Z5176 u112 112) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6214,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3547,(R Z7284 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4768 u78 78) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5331 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2670,Z6606,Z2670,Z2670⟩,⟨Z3789,Z7803,Z3789,Z3789⟩⟩,⟨⟨(R u16 Z771 16),(R Z4863 u78 78),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u68 Z1859 68),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2881 u64 64),Z6821,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z891,(R Z4889 u78 78),Z891,Z891⟩,⟨(R Z1950 u46 46),(R Z5579 u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2935 121),Z6909,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4298 u90 90) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1114,(R (R Z5040 u112 112) u126 126),Z1114,Z1114⟩,⟨Z2183,Z5994,Z2183,Z2183⟩,⟨Z3355,(R Z7141 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4668 u112 112) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1397,(R (R Z5207 u90 90) u127 127),Z1397,Z1397⟩,⟨Z2440,Z6358,Z2440,Z2440⟩,⟨Z3642,Z7520,Z3642,Z3642⟩⟩,⟨⟨Z645,(R (R (R Z4798 u78 78) u90 90) u127 127),Z645,Z645⟩,⟨Z1740,(R Z5374 u90 90),Z1740,Z1740⟩,⟨(R u117 Z2738 117),Z6666,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),Z4923,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1973,(R (R Z5718 u103 103) u112 112),Z1973,Z1973⟩,⟨(R u57 Z2955 57),(R Z6968 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z250,(R (R Z4354 u91 91) u120 120),Z250,Z250⟩,⟨Z1151,(R Z5078 u90 90),Z1151,Z1151⟩,⟨Z2226,Z6074,Z2226,Z2226⟩,⟨Z3417,Z7181,Z3417,Z3417⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4719 u120 120) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1498 u94 94),(R Z5258 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2574,(R Z6436 u46 46),Z2574,Z2574⟩,⟨Z3708,(R (R Z7627 u46 46) u47 47),Z3708,Z3708⟩⟩,⟨⟨(R u16 Z706 16),(R Z4817 u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1782,(R (R Z5397 u90 90) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z6732,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4167,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4955 u91 91) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5794 u126 126),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R (R Z7031 u46 46) u47 47),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z315,(R Z4510 u127 127),Z315,Z315⟩,⟨Z1186,(R Z5127 u103 103),Z1186,Z1186⟩,⟨(R Z2266 u60 60),(R Z6154 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4754 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1566,(R (R Z5309 u120 120) u127 127),Z1566,Z1566⟩,⟨Z2635,(R Z6518 u46 46),Z2635,Z2635⟩,⟨Z3758,(R (R Z7727 u46 46) u47 47),Z3758,Z3758⟩⟩,⟨⟨Z749,(R (R Z4850 u78 78) u103 103),Z749,Z749⟩,⟨(R u4 Z1828 4),(R (R Z5452 u91 91) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z6767,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4007 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4226 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z5005 u103 103) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7087,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4596 u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1248 57),(R Z5185 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2322,(R Z6224 u47 47),Z2322,Z2322⟩,⟨Z3577,(R Z7339 u46 46),Z3577,Z3577⟩⟩,⟨⟨Z599,(R Z4779 u78 78),Z599,Z599⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5335 u90 90),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u124 Z2700 124),(R Z6620 u47 47),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3800,(R (R Z7812 u46 46) u47 47),Z3800,Z3800⟩⟩,⟨⟨(R (R u16 Z781 16) u32 32),(R (R Z4869 u78 78) u112 112),(R (R u16 Z781 16) u32 32),(R (R u16 Z781 16) u32 32)⟩,⟨Z1865,(R Z5525 u112 112),Z1865,Z1865⟩,⟨(R u57 Z2914 57),(R Z6826 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z914 u90 90),(R (R Z4894 u78 78) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1961,(R (R Z5661 u103 103) u126 126),Z1961,Z1961⟩,⟨(R u121 Z2939 121),(R Z6913 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4312 u90 90) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1123 u94 94),(R Z5049 u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2187,Z6010,Z2187,Z2187⟩,⟨Z3373,(R Z7149 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),Z4676,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5220 u91 91) u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6378,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3671,(R (R Z7561 u46 46) u47 47),Z3671,Z3671⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4803 u78 78) u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1749,(R (R Z5380 u90 90) u126 126),Z1749,Z1749⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4127 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z4938 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1984,Z1984⟩,⟨(R u121 Z2980 121),(R Z6988 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z264,(R (R Z4366 u91 91) u127 127),Z264,Z264⟩,⟨Z1161,(R (R Z5084 u90 90) u120 120),Z1161,Z1161⟩,⟨Z2236,(R Z6088 u46 46),Z2236,Z2236⟩,⟨Z3424,(R Z7185 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z517,(R (R Z4735 u78 78) u90 90),Z517,Z517⟩,⟨(R u30 Z1507 30),(R (R Z5267 u103 103) u127 127),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2585,Z6462,Z2585,Z2585⟩,⟨Z3721,(R Z7656 u46 46),Z3721,Z3721⟩⟩,⟨⟨(R u16 Z711 16),(R Z4821 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1793,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1793,Z1793⟩,⟨(R u53 Z2759 53),Z6742,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4182 u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R Z4965 u91 91) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z5819 u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7048,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4532 u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1205,(R (R Z5141 u103 103) u112 112),Z1205,Z1205⟩,⟨(R u124 Z2271 124),Z6170,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3496,(R Z7261 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R u4 Z560 4),(R Z4759 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1570,(R (R Z5319 u90 90) u91 91),Z1570,Z1570⟩,⟨Z2649,Z6526,Z2649,Z2649⟩,⟨Z3763,(R Z7778 u46 46),Z3763,Z3763⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4854 u78 78) u103 103),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u4 Z1836 4),(R (R Z5479 u91 91) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z6774,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4011 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4250 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R Z5010 u103 103) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2138,(R (R Z5864 u120 120) u126 126),Z2138,Z2138⟩,⟨(R Z3233 u64 64),(R Z7092 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4642 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1294 30),(R (R Z5192 u126 126) u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2334,Z6258,Z2334,Z2334⟩,⟨Z3583,(R Z7367 u47 47),Z3583,Z3583⟩⟩,⟨⟨Z615,(R (R (R Z4784 u78 78) u90 90) u91 91),Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R Z5352 u90 90) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2715 u120 120),(R Z6638 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3823,(R (R Z7827 u46 46) u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4874 u78 78) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),(R (R Z5538 u103 103) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2918 57),Z6857,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4032 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28171 ok28171)
