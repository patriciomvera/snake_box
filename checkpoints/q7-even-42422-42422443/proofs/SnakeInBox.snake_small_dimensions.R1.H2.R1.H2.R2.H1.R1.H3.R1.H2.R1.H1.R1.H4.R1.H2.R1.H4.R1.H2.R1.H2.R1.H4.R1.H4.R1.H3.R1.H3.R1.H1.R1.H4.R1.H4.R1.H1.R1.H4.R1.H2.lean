import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s39211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293449) (lf 7010483405318030360596) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1116991672560844852) (lf 855785090444673080) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 1026916379263615022) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 1022425978875985968) (lf 1876195) (lf 1876195))) (node (node (lf 1646737) (lf 3506491) (lf 7674566193072293806102) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1035951066443415557) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028807) (lf 9150548933142830039098) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 5903624713299868942348) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 8560136011600552755226) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 918833285130780702) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192783) (lf 8855464099248444571744) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341934) (lf 855760901188861964) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 4093861901) (lf 126452897726494) (lf 8560226086891635212320) (lf 4093861901)) (node (lf 1107986675349635222) (lf 8412526040109193527340) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101272265) (lf 1022421578950361108) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 7305649321597894688782) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335431) (lf 3211543) (lf 7674638249566820237332) (lf 1335431)) (node (lf 10846892702916925472774) (lf 112159112151116) (lf 999902477678247996) (lf 10846892702916925472774)) (node (lf 1564849) (lf 9372026949020989390894) (lf 1564849) (lf 1564849)) (node (lf 9003074085041039229092) (lf 1044959920468590648) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3293511) (lf 7969822184643240591382) (lf 11476885643)) (node (lf 103915728511141) (lf 1080989263820882020) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 963882476215320652) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 7010438364923710062604) (lf 614443) (lf 614443))) (node (node (lf 12147925139) (lf 3219847) (lf 7010501426313609642016) (lf 12147925139)) (node (lf 12148170915) (lf 1116994970222805022) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 9372026979807314968678) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 6493920524759159963662) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18144022454287) (lf 918828890909671468) (lf 7010591500505180471332) (lf 18144022454287)) (node (lf 16711622837) (lf 9150503889449974857772) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1022439171270885398) (lf 1826911) (lf 1826911)) (node (lf 16711884985) (lf 7305739393590442262542) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1613957) (lf 3309861) (lf 8191210134026410508308) (lf 1613957)) (node (lf 7046766631) (lf 1117004866834595916) (lf 7969930296323065118788) (lf 7046766631)) (node (lf 1017924579749298371) (lf 1116991671688085556) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 128108608413863) (lf 936853182742134846) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 25840603766799) (lf 3473751) (lf 8191291199919214952470) (lf 25840603766799)) (node (lf 26941189349415) (lf 1117024658043895920) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458639373) (lf 8855464088253328293964) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 6936696424625011425292) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797335) (lf 125353386082309) (lf 6936804522011184791584) (lf 2214797335)) (node (lf 101716973740181) (lf 139646433083422) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306630834) (lf 7674521152677973508110) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 52228882882575) (lf 837765192095219719) (lf 8560081975002093977638) (lf 52228882882575)) (node (lf 105015911276699) (lf 9371972904725949218860) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 846764697520144416) (lf 1843297) (lf 1843297)) (node (lf 17114783935) (lf 8191237152325639897102) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 335889) (lf 3244337) (lf 6936669408524805292054) (lf 335889)) (node (lf 15637881001) (lf 139646903238734) (lf 1044953867785830488) (lf 15637881001)) (node (lf 47834057990211) (lf 9372062981116543303732) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642341) (lf 124809066020952) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 3391845) (lf 738675007458410522) (lf 2214731789)) (node (lf 105015105872015) (lf 1035922479140667422) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027648652) (lf 1117018059967332430) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211047) (lf 6936768482219049484300) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416458905) (lf 112159246352414) (lf 7305766425083811184672) (lf 12416458905)) (node (lf 12416606359) (lf 1080990361923141662) (lf 12416606359) (lf 12416606359)) (node (lf 1108007568553853078) (lf 1022424877082640398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147479) (lf 8559982882616152113166) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 1080959577141149742) (lf 846773493143404592) (lf 2617548835)) (node (lf 499765) (lf 7896044228741662457902) (lf 499765) (lf 499765)) (node (lf 123710025179345) (lf 936838889090973732) (lf 123710025179345) (lf 123710025179345)) (node (lf 139654621692128) (lf 675621314140225556) (lf 139654621692128) (lf 139654621692128))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 720657310414012436) (lf 286727)) (node (lf 99517413499043) (lf 918836583665713157) (lf 8191291218610912624696) (lf 99517413499043)) (node (lf 17114325167) (lf 1144009971320078382) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 124806381666352) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767374980) (lf 3309887) (lf 8560009908611962896406) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1080987064797626464) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 9150593969139103825978) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063144) (lf 6936642381429482881036) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812127763) (lf 3457393) (lf 8191210137324945391642) (lf 1812127763)) (node (lf 11879702673) (lf 1026919677798285342) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 9150621011627589025888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992432) (lf 7674737324360576057356) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4093911061) (lf 131950455947294) (lf 999887084515459104) (lf 4093911061)) (node (lf 66524279119897) (lf 7527109346167288709164) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711884953) (lf 1022431474555158548) (lf 16711884953) (lf 16711884953)) (node (lf 16712130793) (lf 7674593210272011567118) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1597579) (lf 3326231) (lf 7010591491709087449108) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1008918475643289676) (lf 8191246185913173721150) (lf 10847144907794593103878)) (node (lf 1548473) (lf 8264979113515059462196) (lf 1548473) (lf 1548473)) (node (lf 1892455) (lf 891816086956720188) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 3359055) (lf 846759199492243478) (lf 3020038157)) (node (lf 130304007577741) (lf 1144039658134208517) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 1144026463994495052) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 5903651734897633214476) (lf 1941707) (lf 1941707))) (node (node (lf 47830836371475) (lf 3441021) (lf 6494001599448057430048) (lf 47830836371475)) (node (lf 1466515) (lf 1008918473160097822) (lf 1466515) (lf 1466515)) (node (lf 14564237461) (lf 1022398488668962828) (lf 14564237461) (lf 14564237461)) (node (lf 958515) (lf 7674512145478718750734) (lf 958515) (lf 958515))) (node (node (lf 34636831121431) (lf 1026915281966759980) (lf 7969840206738331500580) (lf 34636831121431)) (node (lf 1531963) (lf 1116987273641574444) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 846761398985261082) (lf 69825498701903) (lf 69825498701903)) (node (lf 208914994790460) (lf 7674692289463813898254) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 319495) (lf 3227943) (lf 7674737328758622568468) (lf 319495)) (node (lf 3825606697) (lf 117656804573262) (lf 999906875724759108) (lf 3825606697)) (node (lf 11953940559313576148996) (lf 8855446060660679245876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 1022431477776384068) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370651179753903570950) (lf 3277145) (lf 6493974574551758274586) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 1144046255808168048) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 9150621000632472748108) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 7674566187574735667212) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410069) (lf 94567060045854) (lf 7969822190140798730272) (lf 3825410069)) (node (lf 103916265447589) (lf 1080981565829988382) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 1022439170599796748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958565) (lf 8559964868217642598414) (lf 958565) (lf 958565))) (node (node (lf 86441664369572614550798350) (lf 95662746484741) (lf 8191210143922015158310) (lf 86441664369572614550798350)) (node (lf 855787295844155546) (lf 9372026947921477763116) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690018385) (lf 1022425977802244128) (lf 53332690018385) (lf 53332690018385)) (node (lf 140203773386943) (lf 7969930266636251168782) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598057) (lf 3424565) (lf 7674539171474529533974) (lf 598057)) (node (lf 3959808043) (lf 1026938371845161046) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 8412634134196832010298) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 127558583386204) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436088337) (lf 3359079) (lf 7674638252865355120666) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 810743593928343582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784527) (lf 1117024657037197390) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 792710506405560332) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269787) (lf 117656670355486) (lf 8191210140623480274976) (lf 1269787)) (node (lf 12416508055) (lf 1144046255204073502) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348761) (lf 1022435872199081998) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114800375) (lf 6789122473134578204686) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476967587) (lf 1144009971924451374) (lf 8191210149419573297200) (lf 11476967587)) (node (lf 103916399665325) (lf 8855274920576303972398) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025113761) (lf 1022439172210409508) (lf 123710025113761) (lf 123710025113761)) (node (lf 3219847) (lf 6789095454835348815892) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 6789140490831622602772) (lf 286739)) (node (lf 125905692598437) (lf 963872583764852794) (lf 8191210156016643063868) (lf 125905692598437)) (node (lf 17114325167) (lf 8486511175887282241582) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 1022420481854636088) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3195205) (lf 6789194535126662774806) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1117015861950873696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 9150611983537613340730) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052578913616040) (lf 7674512144379207122956) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403111059) (lf 3391859) (lf 8191246166121964421146) (lf 10403111059)) (node (lf 16174686381) (lf 1144013269854748702) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 9372063005305799114848) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 8560226075896518934540) (lf 16175194289) (lf 16175194289))) (node (node (lf 6241624097) (lf 136348502523934) (lf 6789194542823244169252) (lf 6241624097)) (node (lf 1405189058262794264) (lf 8855274919476792344620) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1818778) (lf 1022401787874983958) (lf 1818778) (lf 1818778)) (node (lf 136905775325369) (lf 6936768483318561112078) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7231970434992514236436) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1026932874287022156) (lf 8560226103384309628990) (lf 127005338427555)) (node (lf 12416589985) (lf 9371783757939645825076) (lf 12416589985) (lf 12416589985)) (node (lf 108202919607636519910162470) (lf 972880880249536572) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 112711552835723) (lf 3490127) (lf 855766398747000854) (lf 112711552835723)) (node (lf 130304812884109) (lf 1080990361923141637) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 9150548943038434689100) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 7010456379322219577356) (lf 1958059) (lf 1958059))) (node (node (lf 10256777031044749778950) (lf 3359103) (lf 8560036935707285307424) (lf 10256777031044749778950)) (node (lf 33538930286629) (lf 1117004865827602462) (lf 33538930286629) (lf 33538930286629)) (node (lf 14497120404) (lf 1022407284762116108) (lf 14497120404) (lf 14497120404)) (node (lf 811059) (lf 5903633721598635327502) (lf 811059) (lf 811059))) (node (node (lf 52231030448159) (lf 1080958477495304236) (lf 7674728330355460833316) (lf 52231030448159)) (node (lf 11584834534455803985946) (lf 9371909854331165917228) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232641437727) (lf 1022431474957811738) (lf 52232641437727) (lf 52232641437727)) (node (lf 2089087) (lf 7305766415188206534670) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3375405) (lf 8191291198819703324692) (lf 1368199)) (node (lf 11879653543) (lf 125353386082382) (lf 8560262136579375169606) (lf 11879653543)) (node (lf 15369543875) (lf 8855464075059188760628) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 124807858061382) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 79174434898054) (lf 3318163) (lf 7231844337501482516506) (lf 79174434898054)) (node (lf 91277957880799342247591950) (lf 783720896249823262) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 1008923970718318670) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 8560009903114404757516) (lf 16175177957) (lf 16175177957))) (node (node (lf 5973155865) (lf 95666571690014) (lf 7010609512704666730528) (lf 5973155865)) (node (lf 103915996881045) (lf 1035951066443415582) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1022401787338113038) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040053) (lf 6936669404126758780942) (lf 2040053) (lf 2040053))) (node (node (lf 53328528793625) (lf 1008901982968873006) (lf 828759094633889840) (lf 53328528793625)) (node (lf 33539064504365) (lf 810743595673223214) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 1022439171941974048) (lf 53332555800609) (lf 53332555800609)) (node (lf 2089209) (lf 8191327224318187470862) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1384583) (lf 3211577) (lf 8559982887014198624278) (lf 1384583)) (node (lf 11611234467) (lf 1080981567239487574) (lf 11611234467) (lf 11611234467)) (node (lf 1035937878814244998) (lf 9371864826031473524794) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 6493893502061884063756) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456911) (lf 3506535) (lf 7010591495007622332442) (lf 11879456911)) (node (lf 1450033) (lf 963865983540641822) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 9371954913417183887446) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 7010609501709550452748) (lf 8523735087) (lf 8523735087))) (node (node (lf 102264984453258) (lf 123154228576286) (lf 882793494069411872) (lf 102264984453258)) (node (lf 12013854871) (lf 7527055302971760164908) (lf 12013854871) (lf 12013854871)) (node (lf 103972048137830297584074776) (lf 1022401787740766228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 7305631307199385174030) (lf 17114783975) (lf 17114783975))) (node (node (lf 8338730055520019054755) (lf 98964972617780) (lf 8560181059691454447664) (lf 8338730055520019054755)) (node (lf 34638576082975) (lf 7896125293534955274286) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272225) (lf 1022425978204897318) (lf 15101272225) (lf 15101272225)) (node (lf 3449251) (lf 7674539170375017906196) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 747678908178284564) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1116994971095728186) (lf 8191246184813662093372) (lf 8412526037914533249156)) (node (lf 12819308721) (lf 9150611976940543574062) (lf 12819308721) (lf 12819308721)) (node (lf 134705812644005) (lf 1022431476971077688) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624254603) (lf 3342661) (lf 8191147084731138834454) (lf 13624254603)) (node (lf 97318390292621) (lf 1144037459715145824) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 9371981919621785370682) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 8559955859918876213260) (lf 892971) (lf 892971))) (node (node (lf 1220629) (lf 3408249) (lf 1044919782925369370) (lf 1220629)) (node (lf 1466419) (lf 1008908577555300382) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 9150666049822886068324) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175145169) (lf 5534689832924518449166) (lf 16175145169) (lf 16175145169))) (node (node (lf 6241624077) (lf 139647037456414) (lf 792723700545093668) (lf 6241624077)) (node (lf 1515689) (lf 7896125292435443646508) (lf 1515689) (lf 1515689)) (node (lf 6510321741) (lf 1022425977131155478) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 8191147080333092323342) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 565253) (lf 3178789) (lf 8191201126827155750932) (lf 565253)) (node (lf 1384489) (lf 1080976069681348684) (lf 1044939574134669374) (lf 1384489)) (node (lf 855787295642878112) (lf 8855355988668131672116) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 131407277777095) (lf 999902478013808700) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3260753) (lf 7674737329858134196246) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 1117019160351539302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 8855446073854818779212) (lf 51132727140421) (lf 51132727140421)) (node (lf 1071986468854513834) (lf 8559982881516640485388) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14429642899) (lf 3473791) (lf 7674638256163890004000) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 125351037091870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 846753702403866636) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 6936651389728249266190) (lf 2007219) (lf 2007219))) (node (node (lf 34636696870927) (lf 810743599364210734) (lf 6789194543922755797030) (lf 34636696870927)) (node (lf 105016045559963) (lf 9371954890327439704108) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321431) (lf 1022407286104293408) (lf 15101321431) (lf 15101321431)) (node (lf 1720444884563509310) (lf 8191210130727875624974) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 204805) (lf 3408175) (lf 1044916484390486036) (lf 204805)) (node (lf 12416524453) (lf 131950321729614) (lf 8560262142076933308496) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 9150620987438333214772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 124808529150032) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3473761) (lf 720660608948895770) (lf 1140973581)) (node (lf 105015240155303) (lf 94563234840606) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 1035951066443415630) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676909) (lf 7674584201973245181964) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877015) (lf 102263507337246) (lf 846764697050382368) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 1035953265466703902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621101254) (lf 1022413881966198798) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2007221) (lf 7674539167076483022862) (lf 2007221) (lf 2007221))) (node (node (lf 10625756950164884619280) (lf 1035923578652311557) (lf 7231970450385677025328) (lf 10625756950164884619280)) (node (lf 4094124077) (lf 9150395804158429397038) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517664) (lf 1022418281489170468) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16712081633) (lf 6789077440436839301140) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1384581) (lf 3359035) (lf 6936696430122569564182) (lf 1384581)) (node (lf 12550791339) (lf 1144031962022789206) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 1080966172667134010) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 7674485122781442850828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940557) (lf 3359083) (lf 7674692296060883664922) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1080959575597105182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 9150666042126304673878) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 846753701934104588) (lf 16175194287) (lf 16175194287))) (node (node (lf 6241394715) (lf 125353251864606) (lf 8191246169420499304480) (lf 6241394715)) (node (lf 16577257623) (lf 9371729710346070769708) (lf 16577257623) (lf 16577257623)) (node (lf 16711885015) (lf 1022413882368851988) (lf 16711885015) (lf 16711885015)) (node (lf 2023655) (lf 8191075022739054264334) (lf 2023655) (lf 2023655))) (node (node (lf 29140078370853) (lf 1026919680013271092) (lf 7010609525898806263864) (lf 29140078370853)) (node (lf 1432179320012783646) (lf 9150503890549486485550) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 827491) (lf 1044959919260631078) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 6051252713483388846100) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 7305631310497920057364) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1116991671687872519) (lf 8191210153817619808312) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 1035923578652573742) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 936845486160740400) (lf 1892579) (lf 1892579))) (node (node (lf 1384601) (lf 3522875) (lf 7969714098252183502870) (lf 1384601)) (node (lf 1417261) (lf 1035951068523839584) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 8412724206189379584058) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803273) (lf 6051198665889813790732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 3375473) (lf 7674701303260138422298) (lf 1204243)) (node (lf 11879702701) (lf 98961281417246) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434513) (lf 9150612004428334268512) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 8191210129628363997196) (lf 1974385) (lf 1974385))) (node (node (lf 6241345549) (lf 131948911771653) (lf 972865486616985632) (lf 6241345549)) (node (lf 1107989974287171734) (lf 8855247897879028072492) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711950553) (lf 1022424877485293588) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 7674584203072756809742) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597575) (lf 3227927) (lf 792714904452071444) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 112159246368844) (lf 1044938474623041596) (lf 88859811084653856798556166)) (node (lf 1564833) (lf 9372062977818008420398) (lf 1564833) (lf 1564833)) (node (lf 8707908163813707907236) (lf 855787289937690684) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624369291) (lf 3342663) (lf 8560117995003019984918) (lf 13624369291)) (node (lf 97318390243469) (lf 1080989263955099748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1008918473160114252) (lf 1663051) (lf 1663051)) (node (lf 13355938164704931299370) (lf 7674521151578461880332) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12147957909) (lf 3375485) (lf 7305649331493499338784) (lf 12147957909)) (node (lf 12148170899) (lf 1144016568389681182) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 9372063008604333998182) (lf 5839151171) (lf 5839151171)) (node (lf 974965) (lf 6936642382528994508814) (lf 974965) (lf 974965))) (node (node (lf 34636831121435) (lf 94566926106668) (lf 828752497564123172) (lf 34636831121435)) (node (lf 136901614280857) (lf 9371864818334892130348) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690001999) (lf 1044959918186889238) (lf 53332690001999) (lf 53332690001999)) (node (lf 136904835801273) (lf 7674674275065304383502) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1105927) (lf 3326245) (lf 8560145015501272629268) (lf 1105927)) (node (lf 3288670245) (lf 1144026464464650316) (lf 8191291225207982391364) (lf 3288670245)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1022431477373730878) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43432789811215) (lf 3178841) (lf 8560226081394077073430) (lf 43432789811215)) (node (lf 26941189349391) (lf 1144046255204073477) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 9150611993433217990732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 7010483400919983849484) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410071) (lf 126452897726469) (lf 7010591498306157215776) (lf 3825410071)) (node (lf 103915996995749) (lf 1008923970718318622) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641470535) (lf 1022431474018287628) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007157) (lf 7969669057857863204878) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431767) (lf 837765197262700590) (lf 8560118003799113007142) (lf 52231030431767)) (node (lf 105015911211163) (lf 8855473077860397006892) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051161) (lf 1022420480244023328) (lf 53332690051161) (lf 53332690051161)) (node (lf 17114718431) (lf 7674737325460087685134) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598033) (lf 3260721) (lf 7010456384819777716246) (lf 598033)) (node (lf 1400875) (lf 139647037456462) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 918836583800078394) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 1022439175700070488) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 3424613) (lf 747682206713167898) (lf 3288473613)) (node (lf 131403384938639) (lf 1080958476085461022) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 1144039658134208590) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523751535) (lf 7010555458514021908492) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563942553) (lf 8926117918) (lf 7674701306558673305632) (lf 14563942553)) (node (lf 12819308711) (lf 1117019159478976542) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 6051252710184853962766) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422855203) (lf 1116988374025961518) (lf 8191201142220318539824) (lf 3422855203)) (node (lf 499757) (lf 8264979110216524578862) (lf 499757) (lf 499757)) (node (lf 15101321433) (lf 1022431475628900388) (lf 15101321433) (lf 15101321433)) (node (lf 3162371) (lf 8191029990041315360788) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 8191075026037589147668) (lf 155659)) (node (lf 125905692565667) (lf 918836587491065914) (lf 1044936275599786040) (lf 125905692565667)) (node (lf 12819325103) (lf 8265105211006091182126) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1022439173015715888) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3350935) (lf 6936714444521079078934) (lf 1138699)) (node (lf 26941055082509) (lf 1080987063388209159) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 9371954898024021098554) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 7010429357724455305228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 3482023) (lf 8560145018799807512602) (lf 10134659219)) (node (lf 16174686383) (lf 1035926877187244062) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 9371981940512506298464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 891789698207891468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6241394709) (lf 136347495153669) (lf 1044923081460252704) (lf 6241394709)) (node (lf 1405154423310975000) (lf 8264979109117012951084) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9150593986187843141784) (lf 1022435872601735188) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130777) (lf 747675609643401230) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1335443) (lf 3490077) (lf 7969822183543728963604) (lf 1335443)) (node (lf 11745435815) (lf 1008918473160097799) (lf 7969930293024530235454) (lf 11745435815)) (node (lf 12685025441) (lf 8486340042399976734772) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 1022425979681292348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5167521805) (lf 3408207) (lf 8191201127926667378710) (lf 5167521805)) (node (lf 103915460010125) (lf 1144039658604183652) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 8265105227498765598796) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 6493947545257412608012) (lf 1941675) (lf 1941675))) (node (node (lf 10256524826167014998022) (lf 3473789) (lf 6789149504627947126816) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 1026932871938015262) (lf 12550824099) (lf 12550824099)) (node (lf 16443449493) (lf 1022399588180606988) (lf 16443449493) (lf 16443449493)) (node (lf 974947) (lf 666610816350584846) (lf 974947) (lf 974947))) (node (node (lf 52229017165847) (lf 1026915282100977708) (lf 846766896073637924) (lf 52229017165847)) (node (lf 34638710399003) (lf 8265105209906579554348) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332689936415) (lf 1022420479841370138) (lf 53332689936415) (lf 53332689936415)) (node (lf 208914994659388) (lf 846754801445732366) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 581639) (lf 3260711) (lf 891794096254402580) (lf 581639)) (node (lf 7046832169) (lf 123154228576334) (lf 936857580318883910) (lf 7046832169)) (node (lf 11953940561512599404548) (lf 9150593965840568942644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076843046387410583718) (lf 124807723843652) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723237347941498886) (lf 3293529) (lf 6789122479731647971354) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 1144050653250650117) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 9150666036628746534988) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 7969714092754625363980) (lf 893005) (lf 893005))) (node (node (lf 5972893717) (lf 95660598870021) (lf 828750298540867616) (lf 5972893717)) (node (lf 103916265447573) (lf 1117010363385823262) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1044959917515800588) (lf 122610110881991) (lf 122610110881991)) (node (lf 958517) (lf 5903651735997144842254) (lf 958517) (lf 958517))) (node (node (lf 86441664369572064459407374) (lf 95666437734446) (lf 8191291208715307974694) (lf 86441664369572064459407374)) (node (lf 846779546229620890) (lf 9372062976718496792620) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018337) (lf 1022431475360464928) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148553160883421374) (lf 936826793993306126) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 79791760605869320014184452) (lf 3473717) (lf 7969687076654419230742) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 1035945568885194757) (lf 3959775267) (lf 3959775267)) (node (lf 118210990497987) (lf 8486421110491804434490) (lf 118210990497987) (lf 118210990497987)) (node (lf 108807456308923179341512744) (lf 1044959923018727518) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436219409) (lf 3408231) (lf 792718202986954778) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 837765192095219742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534087) (lf 1144046255204073550) (lf 52232104534087) (lf 52232104534087)) (node (lf 7449927759) (lf 6936804511016068513804) (lf 7449927759) (lf 7449927759))) (node (node (lf 3959676955) (lf 117653515780103) (lf 8560145022098342395936) (lf 3959676955)) (node (lf 16577405095) (lf 1144050653250650142) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769417) (lf 124804099964942) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 6936696425724523053070) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013838499) (lf 837768495663366196) (lf 8560145030894435418160) (lf 12013838499)) (node (lf 12685058221) (lf 9150422825756193669166) (lf 12685058221) (lf 12685058221)) (node (lf 15101321377) (lf 1044959919126413348) (lf 15101321377) (lf 15101321377)) (node (lf 3285391) (lf 6936669407425293664276) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 6936714443421567451156) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1035930177802911802) (lf 7305793462074738245692) (lf 125906229502117)) (node (lf 12819341489) (lf 8855446057362144362542) (lf 12819341489) (lf 12819341489)) (node (lf 130307766132933) (lf 1022421581366280248) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9597722763) (lf 3227973) (lf 6936768487716607623190) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 1144037459110920197) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 9371972912422530613306) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 7969660049559096819724) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 3424627) (lf 936833391063072794) (lf 12013723795)) (node (lf 16174686377) (lf 918836583665713182) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556881) (lf 8855473108646722584676) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177961) (lf 972854491500707852) (lf 16175177961) (lf 16175177961))) (node (node (lf 4093812749) (lf 139646432690181) (lf 6936768495413189017636) (lf 4093812749)) (node (lf 11511308765289616048152) (lf 9150422824656682041388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14899822746) (lf 1022405086409916438) (lf 14899822746) (lf 14899822746)) (node (lf 16712114409) (lf 7010555459613533536270) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 106501) (lf 3178785) (lf 7674692292762348781588) (lf 106501)) (node (lf 15503515811) (lf 1035940071326973957) (lf 972881979291402302) (lf 15503515811)) (node (lf 1515697) (lf 918833285265195060) (lf 1515697) (lf 1515697)) (node (lf 108203214755541699262988326) (lf 1022435875286089788) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552868493) (lf 3178833) (lf 8191210135125922136086) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 1080990363332509798) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458688581) (lf 9371909871923351961676) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859787) (lf 7674539165976971395084) (lf 1859787) (lf 1859787))) (node (node (lf 10256777031044682629126) (lf 3383707) (lf 6789194540624220913696) (lf 10256777031044682629126)) (node (lf 33538930286613) (lf 1144026463994478622) (lf 33538930286613) (lf 33538930286613)) (node (lf 16376332436) (lf 1022408384273760268) (lf 16376332436) (lf 16376332436)) (node (lf 13651122103079349665842) (lf 6051207674188580175886) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 17044242358287) (lf 1080958476085460999) (lf 7674737337554715590692) (lf 17044242358287)) (node (lf 11584825526706189451290) (lf 8412724198492798189612) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 69825364418591) (lf 124804905271322) (lf 69825364418591) (lf 69825364418591)) (node (lf 69826438225983) (lf 7674701296663068655630) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1630343) (lf 3457325) (lf 8560226080294565445652) (lf 1630343)) (node (lf 12416524455) (lf 126450682937349) (lf 999907975236386886) (lf 12416524455)) (node (lf 13758963909) (lf 9150611980239078457396) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755045) (lf 1022439174492110918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95667176464518) (lf 3375457) (lf 7305631313796454940698) (lf 95667176464518)) (node (lf 91277957943850287122169870) (lf 810742494416699422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1080981565829988430) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 6936714439023520940044) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893333) (lf 98964972404766) (lf 7305757417884556427296) (lf 10268893333)) (node (lf 134702322458773) (lf 1080987063388209182) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1022405085873045518) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 7010456380421731205134) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528793617) (lf 1008901983103090734) (lf 8191183127821809025072) (lf 53328528793617)) (node (lf 4094124085) (lf 7896017207143898185774) (lf 4094124085) (lf 4094124085)) (node (lf 53332555735073) (lf 1044959918857977888) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114734817) (lf 999877188910809102) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1646727) (lf 3227961) (lf 6051252714582900473878) (lf 1646727)) (node (lf 12550774955) (lf 1080981567373705302) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 963872580610670650) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 6936615359831718608908) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940559) (lf 3211625) (lf 7674674281662374150170) (lf 14026940559)) (node (lf 62125695688749) (lf 1008901980485435422) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 9150611998930776129622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7305757406889440149516) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214813717) (lf 123151745007623) (lf 7674737335355692335136) (lf 2214813717)) (node (lf 12819161239) (lf 8264925065921484406828) (lf 12819161239) (lf 12819161239)) (node (lf 12691900407449987383320) (lf 720657310883774484) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783959) (lf 7674566188674247294990) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351717) (lf 98965106835508) (lf 7969930285327948841008) (lf 1351717)) (node (lf 69823216705583) (lf 8265060175009817395246) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101206689) (lf 936839988602601510) (lf 15101206689) (lf 15101206689)) (node (lf 3482023) (lf 7969687075554907602964) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 6789194534027151147028) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1144016568389681157) (lf 7969930291925018607676) (lf 8412526040113556504708)) (node (lf 12819308705) (lf 8855473078959908634670) (lf 12819308705) (lf 12819308705)) (node (lf 128108474179749) (lf 1022435875017654328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3162439) (lf 6936804516513626652694) (lf 10403045515)) (node (lf 103915460059301) (lf 1035953265466703877) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012101) (lf 9150666026733141884986) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 5682272791614206427148) (lf 909387) (lf 909387))) (node (node (lf 10182836929063844724740) (lf 3424633) (lf 6493992592248802672672) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 1026922976333217822) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823225868432) (lf 9372026978707803340900) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175145137) (lf 5682263785514463297550) (lf 16175145137) (lf 16175145137))) (node (node (lf 10478164998020239933452) (lf 783720902088310828) (lf 8191147092427720228900) (lf 10478164998020239933452)) (node (lf 1515673) (lf 8265060173910305767468) (lf 1515673) (lf 1515673)) (node (lf 6510321741) (lf 1022431474689376278) (lf 6510321741) (lf 6510321741)) (node (lf 136905641107641) (lf 8560081961807954444302) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1155205) (lf 3195173) (lf 8560136008302017871892) (lf 1155205)) (node (lf 2751782949) (lf 1080976068271767559) (lf 7674737355146901635140) (lf 2751782949)) (node (lf 4765294659) (lf 9150503893848021368884) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 1022439173821022268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3293521) (lf 891795195766030358) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 1144040757645852677) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 9150593979034708475980) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 6051252709085342334988) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 3506559) (lf 7969786161343779700768) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 126450682937374) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 1022420478901846028) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 7010438366023221690382) (lf 2023651) (lf 2023651))) (node (node (lf 52228882915343) (lf 810743599498428462) (lf 6936768496512700645414) (lf 52228882915343)) (node (lf 103916399648939) (lf 8486529189186280128556) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114603743) (lf 1022408385615937568) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884026638398) (lf 8560145012202737745934) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 335877) (lf 3457327) (lf 5903651740395191353366) (lf 335877)) (node (lf 15637749925) (lf 131948912164871) (lf 999913472794525776) (lf 15637749925)) (node (lf 1630279) (lf 9371981916323250487348) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 999913473130086480) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731791) (lf 3490145) (lf 8191075029336124031002) (lf 2214731791)) (node (lf 97318524477583) (lf 963864884028997662) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1080987063388209230) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 7969732107153134878732) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780629) (lf 102258473943047) (lf 8191201133424225517600) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 1080989262411497502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917878962077846) (lf 1022418280012775438) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2023543) (lf 7969687072256372719630) (lf 2023543) (lf 2023543))) (node (node (lf 15100813457) (lf 1035923580733145134) (lf 7305757426680649449520) (lf 15100813457)) (node (lf 499771) (lf 9371756733043346669614) (lf 499771) (lf 499771)) (node (lf 12986944728738600452128) (lf 846766896543399972) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2040049) (lf 6936651393026784149524) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1646725) (lf 3391803) (lf 7010483406417541988374) (lf 1646725)) (node (lf 11745452171) (lf 1144031962157006934) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 1116994970222968890) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 639588119074684940) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879587985) (lf 3391851) (lf 7969840201240773361690) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 1116988373152940062) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53331750412365) (lf 9372026971011221946454) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 8191201122429109239820) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111373) (lf 125353386082334) (lf 7969930276531855818784) (lf 1812111373)) (node (lf 855785096216887446) (lf 6862999537914772619308) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564384921) (lf 1022418280415428628) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 8560009904213916385294) (lf 2023639) (lf 2023639))) (node (node (lf 55528894308389) (lf 1035926877187244037) (lf 846777891189915704) (lf 55528894308389)) (node (lf 1432213954964701214) (lf 9371864819434403758126) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 843875) (lf 1022418282294476848) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 6493974571253223391252) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 7674566191972782178324) (lf 286725)) (node (lf 88255274414894044227608580) (lf 1116991672695062580) (lf 8560145035292481929272) (lf 88255274414894044227608580)) (node (lf 1564847) (lf 1080959575597367342) (lf 1564847) (lf 1564847)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3162431) (lf 720658409925640214) (lf 1646745)) (node (lf 26941055131661) (lf 1035951068658057312) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286981) (lf 8486511182484352008250) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 6493920523659648335884) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1543675923) (lf 3408241) (lf 7969849208440028119066) (lf 1543675923)) (node (lf 132503030849709) (lf 963869282075574302) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 9371972933313251541088) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 8560145011103226118156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6241624091) (lf 131950321729566) (lf 8191327234213792120864) (lf 6241624091)) (node (lf 1107989973884518550) (lf 9150395803058917769260) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101272217) (lf 1022425976996937748) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 8191093037137563779086) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1204363) (lf 3277079) (lf 8191147083631627206676) (lf 1204363)) (node (lf 10847144904496058220550) (lf 963882479369502796) (lf 7674728344649111994430) (lf 10847144904496058220550)) (node (lf 12685090993) (lf 7527109350565335220276) (lf 12685090993) (lf 12685090993)) (node (lf 9003056068993060733092) (lf 882808887701962812) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 7010609507207108591638) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1117018059967332357) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1026932871938031692) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 675616916093714444) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 3391869) (lf 738678305993293856) (lf 810731505810817156)) (node (lf 1532083) (lf 112155421147166) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 9372063014101892137072) (lf 5839151123) (lf 5839151123)) (node (lf 958563) (lf 7010429358823966933006) (lf 958563) (lf 958563))) (node (node (lf 52229017165851) (lf 94567060324396) (lf 8560118002699601379364) (lf 52229017165851)) (node (lf 16711622825) (lf 1008900880974069804) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 1022405086678351898) (lf 69825498701911) (lf 69825498701911)) (node (lf 9187586568371679461560) (lf 8191183109130111352846) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 122887) (lf 3162407) (lf 7305793440084505690132) (lf 122887)) (node (lf 3825541157) (lf 1144026464598868044) (lf 8560226106682844512324) (lf 3825541157)) (node (lf 11953832472922519257092) (lf 8855401024664405458996) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 1044959920871243838) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 43433863667727) (lf 3211609) (lf 999881586957320214) (lf 43433863667727)) (node (lf 34637904994343) (lf 1144046255673950320) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 9371972922318135263308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893029) (lf 7231844329804901122060) (lf 893029) (lf 893029))) (node (node (lf 5972893719) (lf 131950455947269) (lf 7305739403486046912544) (lf 5972893719)) (node (lf 103915996995733) (lf 1026938369496236062) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 1022435872064864268) (lf 52232641372183) (lf 52232641372183)) (node (lf 991349) (lf 675618015605342222) (lf 991349) (lf 991349))) (node (node (lf 52231030431759) (lf 918829990421299246) (lf 846767995585265702) (lf 52231030431759)) (node (lf 855787295844221098) (lf 9371981911925203976236) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690051153) (lf 1022421579755667488) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114718399) (lf 891790797719519246) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 335897) (lf 3309873) (lf 7231817313704694988822) (lf 335897)) (node (lf 3154485291) (lf 1008923973335646294) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 7896125300132025040954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 1044959922616074328) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5435957261) (lf 3457381) (lf 6936768489915630878746) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 1116987273641295902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784583) (lf 1080990361923141710) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211023) (lf 7674638245168773726220) (lf 7584211023) (lf 7584211023))) (node (node (lf 14564139161) (lf 9060335646) (lf 7969849211738563002400) (lf 14564139161)) (node (lf 12819308695) (lf 1144040757645852702) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348809) (lf 936826794463068174) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 6125039686479826386958) (lf 8523800663) (lf 8523800663))) (node (node (lf 2886000675) (lf 1144009971790233646) (lf 8560136023695180660784) (lf 2886000675)) (node (lf 12685107381) (lf 8412553062806469427246) (lf 12685107381) (lf 12685107381)) (node (lf 123710025179297) (lf 1022435873675477028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3187075) (lf 5903651739295679725588) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 3260687) (lf 8560009907512451268628) (lf 286731)) (node (lf 125906229436579) (lf 918836583665713159) (lf 7674701321951836094524) (lf 125906229436579)) (node (lf 17114325179) (lf 8855401021365870575662) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 1044959919931719728) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3547567) (lf 7010501420816051503126) (lf 1006739467)) (node (lf 33538393350157) (lf 1080987064931844192) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 8486529196882861523002) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 7231790286609372577804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403094675) (lf 3506545) (lf 882790195534528538) (lf 10403094675)) (node (lf 11879686313) (lf 1080962874132037662) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461164236816) (lf 9150666047623862812768) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194345) (lf 936825694481678348) (lf 16175194345) (lf 16175194345))) (node (node (lf 4093911053) (lf 136348368306206) (lf 8560289137286418513952) (lf 4093911053)) (node (lf 1405189058262892584) (lf 8412553061706957799468) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 14966939803) (lf 124804502618132) (lf 14966939803) (lf 14966939803)) (node (lf 136905775456473) (lf 8191102044336818536462) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597587) (lf 3359007) (lf 828743701471100948) (lf 1597587)) (node (lf 15503532199) (lf 1008918475777507404) (lf 936853182272372798) (lf 15503532199)) (node (lf 1548465) (lf 8855274923874838855732) (lf 1548465) (lf 1548465)) (node (lf 108203214782563847118798918) (lf 936852083230507068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5167751181) (lf 3440975) (lf 7674701301061115166742) (lf 5167751181)) (node (lf 130304812884133) (lf 1144039658134208519) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663171) (lf 8486466156383682871372) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 6789095450437302304780) (lf 1958115) (lf 1958115))) (node (node (lf 84023517438318590189256710) (lf 3506557) (lf 7010510433512864399392) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 1035940071326973982) (lf 12550824083) (lf 12550824083)) (node (lf 16443285653) (lf 1022401787203895308) (lf 16443285653) (lf 16443285653)) (node (lf 974899) (lf 8191020979543525720078) (lf 974899) (lf 974899))) (node (node (lf 34636831121423) (lf 1035922479140667397) (lf 8191201135623248773156) (lf 34636831121423)) (node (lf 11584834534455804051498) (lf 8412679162496524402732) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 69825498701855) (lf 1022424877887946778) (lf 69825498701855) (lf 69825498701855)) (node (lf 208914457788476) (lf 8191201123528620867598) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1171591) (lf 3309863) (lf 7969930269934786052116) (lf 1171591)) (node (lf 7046897705) (lf 123154362794062) (lf 8191291226307494019142) (lf 7046897705)) (node (lf 11953940561512800755716) (lf 9371954894725486215220) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 1022431477910601798) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96216999387275) (lf 3342681) (lf 6936696432321592819738) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 1144050653720461432) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 9372026965513663807564) (lf 112713566560397) (lf 112713566560397)) (node (lf 892973) (lf 720652912367501324) (lf 892973) (lf 892973))) (node (node (lf 3825475609) (lf 95666437472286) (lf 8191183119025716002848) (lf 3825475609)) (node (lf 101716973625493) (lf 1144031961552699422) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1022398488803180558) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 6493947546356924235790) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 95666571952174) (lf 6936804530807277813808) (lf 1318945)) (node (lf 855786745484361882) (lf 6862999539014284247086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332689952801) (lf 1022435873407041568) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114800369) (lf 8191291195521168441358) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1187975) (lf 3522869) (lf 693636812161368086) (lf 1187975)) (node (lf 3959775243) (lf 1035945570965700694) (lf 3959775243) (lf 3959775243)) (node (lf 127008023044291) (lf 8855355991966666555450) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 5460875833932270125068) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956877) (lf 3424615) (lf 8191147086930162090010) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 918829986595848222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 8855446079352376918102) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 7010591487311040937996) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627475) (lf 117656804573214) (lf 7305793446681575456800) (lf 12550627475)) (node (lf 16577405079) (lf 6641611587432091074604) (lf 16577405079) (lf 16577405079)) (node (lf 12691792317210438467608) (lf 1044959917650018318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130775) (lf 7010483402019495477262) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476983971) (lf 918833288956182580) (lf 7674728336952530599984) (lf 11476983971)) (node (lf 103916332548268) (lf 9371783754641110941742) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101272273) (lf 1022413883576811558) (lf 15101272273) (lf 15101272273)) (node (lf 3293443) (lf 7010456383720266088468) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7010501419716539875348) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1035930177937129530) (lf 7674728343549600366652) (lf 6641602578041397330052)) (node (lf 12819341473) (lf 9150593962542034059310) (lf 12819341473) (lf 12819341473)) (node (lf 130307766132901) (lf 1022424879901212728) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403029131) (lf 3260741) (lf 7010555464011580047382) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 1144037459580928096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 8855473085556978401338) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 666609716838957068) (lf 893027) (lf 893027))) (node (node (lf 12013756563) (lf 3252619) (lf 8191291202118238208026) (lf 12013756563)) (node (lf 16174686353) (lf 102259816349726) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 9150621013826612281444) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177937) (lf 999876089399181324) (lf 16175177937) (lf 16175177937))) (node (node (lf 6241296397) (lf 139646903238686) (lf 7010555471708161441828) (lf 6241296397)) (node (lf 1515701) (lf 9371783753541599313964) (lf 1515701) (lf 1515701)) (node (lf 1654938) (lf 1022418280549646358) (lf 1654938) (lf 1654938)) (node (lf 16712114393) (lf 7674638246268285353998) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 172037) (lf 3277089) (lf 7969840197942238478356) (lf 172037)) (node (lf 15503581351) (lf 1035940073407561804) (lf 8191327250706466537534) (lf 15503581351)) (node (lf 1515681) (lf 7896125296833490157620) (lf 1515681) (lf 1515681)) (node (lf 108203214782563297027211302) (lf 103360737542204) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3211601) (lf 8560145016600784257046) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 1080990363466727526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 8412724216084984234060) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 7969687071156861091852) (lf 1859755) (lf 1859755))) (node (node (lf 10268893331) (lf 3408255) (lf 6936768493214165762080) (lf 10268893331)) (node (lf 31339638464533) (lf 117653516173342) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915709076) (lf 1022413881831981068) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023669) (lf 6493929531958414721038) (lf 2023669) (lf 2023669))) (node (node (lf 34636696870935) (lf 1116987274514333740) (lf 8191291207615796346916) (lf 34636696870935)) (node (lf 11584834533905444192282) (lf 8855446056262632734764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364353055) (lf 1022439171539320858) (lf 69825364353055) (lf 69825364353055)) (node (lf 1720444884563640414) (lf 7969849201842958352398) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 204807) (lf 3522861) (lf 972858889547218964) (lf 204807)) (node (lf 15637749927) (lf 126452763508814) (lf 972891874896052304) (lf 15637749927)) (node (lf 15369576645) (lf 9371972909123995729972) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498697) (lf 1044959921408114758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95667109314694) (lf 3408225) (lf 7674566195271317061658) (lf 95667109314694)) (node (lf 91277957943850287122137102) (lf 837764092583575582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 1117010363385823310) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177901) (lf 7010501415318493364236) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805780631) (lf 98965106622494) (lf 7674692299359418548256) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 1117015860944044062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 1022407284896333838) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007269) (lf 7231817309306648477710) (lf 2007269) (lf 2007269))) (node (node (lf 6509830169) (lf 1026916381478387758) (lf 8560118009296671146032) (lf 6509830169)) (node (lf 4094124085) (lf 8264952088618760306734) (lf 4094124085) (lf 4094124085)) (node (lf 53332287299617) (lf 1022408385884373028) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089201) (lf 5903633724897170210836) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1187973) (lf 3277113) (lf 6493974572352735019030) (lf 1187973)) (node (lf 11611234443) (lf 1117010364258517078) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789254) (lf 1008908577555464250) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404841) (lf 7010402336126691033100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715085) (lf 3309929) (lf 828747000005984282) (lf 10805715085)) (node (lf 62125695672361) (lf 1026916379263352862) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929432590) (lf 9371972927815693402198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 7674692288364302270476) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214813709) (lf 123154362794014) (lf 7969885240535582031904) (lf 2214813709)) (node (lf 16577454247) (lf 8412499018511429255212) (lf 16577454247) (lf 16577454247)) (node (lf 15101272279) (lf 1022405086275698708) (lf 15101272279) (lf 15101272279)) (node (lf 2089207) (lf 7969714093854136991758) (lf 2089207) (lf 2089207))) (node (node (lf 29140078338083) (lf 963869285229969460) (lf 936845485690978352) (lf 29140078338083)) (node (lf 69823216705567) (lf 8412634127599762243630) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976446263456) (lf 1022431475763118118) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 693635712649740308) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 6936768486617095995412) (lf 1138823)) (node (lf 8412526040113757855876) (lf 1144016568860000314) (lf 936852082760745020) (lf 8412526040113757855876)) (node (lf 1564857) (lf 9150620984139798331438) (lf 1564857) (lf 1564857)) (node (lf 134705543946405) (lf 124806918537272) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11476787339) (lf 3211591) (lf 7010591492808599076886) (lf 11476787339)) (node (lf 95119232770189) (lf 1035953267547095140) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 9372026955618059157562) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 5903633720499123699724) (lf 909355) (lf 909355))) (node (node (lf 99516071190675) (lf 3449251) (lf 6789140497428692369440) (lf 99516071190675)) (node (lf 1482931) (lf 1035930175722176542) (lf 1482931) (lf 1482931)) (node (lf 1080987069898653840) (lf 9372063007504822370404) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132506789224625) (lf 5903624714399380570126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164998019837231116) (lf 810742499852582956) (lf 8560081973902582349860) (lf 10478164998019837231116)) (node (lf 2039993) (lf 8412634126500250615852) (lf 2039993) (lf 2039993)) (node (lf 794717) (lf 1022435872735952918) (lf 794717) (lf 794717)) (node (lf 16712016089) (lf 6936804512115580141582) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1220741) (lf 3227941) (lf 7674701299961603538964) (lf 1220741)) (node (lf 3288670247) (lf 1080976069815566412) (lf 891820484533469252) (lf 3288670247)) (node (lf 13356277955) (lf 1008905279020580916) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 1044938474623098940) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891648401540) (lf 3342673) (lf 8191246163922941165590) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 1144040758250029158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 9371954907919625748556) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 6493974566855176880140) (lf 7584194661) (lf 7584194661))) (node (node (lf 1253401) (lf 3539327) (lf 792721501521838112) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 131948912164894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1022421578413490188) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 7231799294908138962958) (lf 2023603) (lf 2023603))) (node (node (lf 52231030431771) (lf 837765192095219717) (lf 792724800056721446) (lf 52231030431771)) (node (lf 103916399648923) (lf 8855464070661142249516) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587351) (lf 1022413883174158368) (lf 17114587351) (lf 17114587351)) (node (lf 14093884494345342271550) (lf 7305793436785970806798) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 598021) (lf 3178801) (lf 6493947550754970746902) (lf 598021)) (node (lf 12416589993) (lf 131950455947342) (lf 1044949469739319376) (lf 12416589993)) (node (lf 47834058006599) (lf 9150666023434607001652) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 1022439175163199568) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473615) (lf 3514795) (lf 8560009910810986151962) (lf 3288473615)) (node (lf 105015240155279) (lf 1008900880973791262) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697804) (lf 1117015860944044110) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080994217999302828) (lf 738667310877016076) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12416393365) (lf 102263641554974) (lf 8560136014899087638560) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 1117018059967332382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621101206) (lf 846754801915494414) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8523817079) (lf 693632414114856974) (lf 8523817079) (lf 8523817079))) (node (node (lf 123156108083344) (lf 1080959575597105157) (lf 7674692308155511570480) (lf 123156108083344)) (node (lf 4094074925) (lf 7527109347266800336942) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738332016672) (lf 1022420480512458788) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2040033) (lf 7010438369321756573716) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1253521) (lf 3440955) (lf 7231844335302459260950) (lf 1253521)) (node (lf 12550758563) (lf 1026943869269082208) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 8265105217603160948794) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 8190993956846249820172) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027071633) (lf 3457387) (lf 846761398515499034) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 1144009971319816222) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434573) (lf 9372062999808240975958) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 8560136003903971360780) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093861909) (lf 126450682544133) (lf 936836689597956128) (lf 4093861909)) (node (lf 1107989974287270054) (lf 7896017206044386557996) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622509721) (lf 846758100450377748) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 6936714440123032567822) (lf 2039929) (lf 2039929))) (node (node (lf 55528894341157) (lf 1080962875541815348) (lf 8191201146618365050936) (lf 55528894341157)) (node (lf 1432213954964602910) (lf 963865983540903982) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 811075) (lf 846773493613166640) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 6789122476433113088020) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 7969714097152671875092) (lf 90119)) (node (lf 99517145063587) (lf 1144013270325116980) (lf 7674728341350577111096) (lf 99517145063587)) (node (lf 2089151) (lf 1116988373153202222) (lf 2089151) (lf 2089151)) (node (lf 1859747) (lf 1022435874480783408) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3277119) (lf 8191075027137100775446) (lf 1646761)) (node (lf 24741897609229) (lf 1080987063388209157) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028805) (lf 8855446063959214129210) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 6789068428839538032652) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812111379) (lf 3441009) (lf 855768597770256410) (lf 1812111379)) (node (lf 11879702697) (lf 1008905279020367902) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418129) (lf 8855473106447699329120) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 8191237151226128269324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214764557) (lf 131948911771655) (lf 8560262115688654241824) (lf 2214764557)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 936830092997951508) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 7305658328797149446158) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335435) (lf 3293463) (lf 6936804515414115024916) (lf 1335435)) (node (lf 10847144907794660253702) (lf 963882479503720524) (lf 891817185998585918) (lf 10847144907794660253702)) (node (lf 12685090977) (lf 837768491972378676) (lf 12685090977) (lf 12685090977)) (node (lf 9003074083391570215076) (lf 1022424880169648188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3457357) (lf 7674692293861860409366) (lf 1155085)) (node (lf 103915728511117) (lf 1117018060839911524) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 1117004865827618892) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 8191029985643268849676) (lf 1941731) (lf 1941731))) (node (node (lf 1237015) (lf 3416479) (lf 8191093047033168429088) (lf 1237015)) (node (lf 1466531) (lf 963882476215304222) (lf 1466531) (lf 1466531)) (node (lf 16443449541) (lf 1022395190134030348) (lf 16443449541) (lf 16443449541)) (node (lf 958547) (lf 7305577264003856629774) (lf 958547) (lf 958547))) (node (node (lf 18144022421519) (lf 963864887183458348) (lf 7010609514903689986084) (lf 18144022421519)) (node (lf 16711622809) (lf 1026915279751987244) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 1022407285701640218) (lf 53332690001951) (lf 53332690001951)) (node (lf 208914994790492) (lf 7010609502809062080526) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 188423) (lf 3211559) (lf 7674728321559367811092) (lf 188423)) (node (lf 7046766629) (lf 117656670355534) (lf 8560262135479863541828) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 9150548929844295155764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81604190059559036492267526) (lf 3227993) (lf 8560289131788860375062) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 1144046255204073479) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 8855473095452583051340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 7305631306099873546252) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797333) (lf 94566925828126) (lf 7674674284960909033504) (lf 2214797333)) (node (lf 99517816152213) (lf 1035945568885194782) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 124803965747212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 8191029986742780477454) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664234464075638292494) (lf 918829990555516974) (lf 855775194840023078) (lf 86441664234464075638292494)) (node (lf 855787295844221082) (lf 9150666019036560490540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051105) (lf 1022424878290599968) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114587327) (lf 8191246159524894654478) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 598041) (lf 3326257) (lf 7305604289999667413014) (lf 598041)) (node (lf 3959791659) (lf 1026938371710943318) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 124809468690524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 3539301) (lf 7010555466210603302938) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1144008871808172062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1144040757645852750) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 7969786150348663422988) (lf 7584210991) (lf 7584210991))) (node (node (lf 7969822190145161576596) (lf 117653515780101) (lf 855771896305139744) (lf 7969822190145161576596)) (node (lf 16577454265) (lf 1117024657037197342) (lf 16577454265) (lf 16577454265)) (node (lf 66526963769431) (lf 1022431474152505358) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 6493974567954688507918) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 1144009971319816199) (lf 855780692398161968) (lf 11208532131)) (node (lf 12685107373) (lf 8486340039101441851438) (lf 12685107373) (lf 12685107373)) (node (lf 15101321425) (lf 124805576359972) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 6493947549655459119124) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3293455) (lf 6493992585651732906004) (lf 548875)) (node (lf 99517413531813) (lf 102263641718842) (lf 855787289467928636) (lf 99517413531813)) (node (lf 140200551866543) (lf 9150548926545760272430) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 846777891659677752) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812045835) (lf 3178821) (lf 7674584207470803320854) (lf 1812045835)) (node (lf 33538124849165) (lf 1117015861816655968) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 8855464078357723643962) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 7305577262904345001996) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013707411) (lf 3359091) (lf 891797394789285914) (lf 12013707411)) (node (lf 11879686289) (lf 1116991671687872542) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 8191291194421656813580) (lf 16175194321) (lf 16175194321))) (node (node (lf 6241394701) (lf 136347495153671) (lf 7674593222366639472676) (lf 6241394701)) (node (lf 11511308765289616048152) (lf 8486340038001930223660) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1818826) (lf 1044959918052671508) (lf 1818826) (lf 1818826)) (node (lf 136905775456441) (lf 6789194530728616263694) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597603) (lf 3408159) (lf 7010609506107596963860) (lf 1597603)) (node (lf 11745419427) (lf 1026932874152804428) (lf 8191291221909447508030) (lf 11745419427)) (node (lf 1548449) (lf 9150422829054728552500) (lf 1548449) (lf 1548449)) (node (lf 108203214782563847118798886) (lf 1022431477239513148) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 7969849206241004863510) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1144039658738401380) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 8855401037858544992332) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 6936669403027247153164) (lf 1958091) (lf 1958091))) (node (node (lf 10256777027746147745798) (lf 3539325) (lf 747685505248051232) (lf 10256777027746147745798)) (node (lf 1482805) (lf 1080976068271767582) (lf 1482805) (lf 1482805)) (node (lf 16376332484) (lf 1022405085738827788) (lf 16376332484) (lf 16376332484)) (node (lf 811091) (lf 5682272792713718054926) (lf 811091) (lf 811091))) (node (node (lf 52229017165839) (lf 1035922481221517356) (lf 855774095328395300) (lf 52229017165839)) (node (lf 11584834534455804051482) (lf 9150548925446248644652) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69825364418639) (lf 1022425977399590938) (lf 69825364418639) (lf 69825364418639)) (node (lf 1711431637323710524) (lf 7231979438893234110478) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1237127) (lf 3326247) (lf 936830092528189460) (lf 1237127)) (node (lf 11342766245) (lf 125353251864654) (lf 8191327255104513048646) (lf 11342766245)) (node (lf 13758931139) (lf 8486529193584326639668) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 1022435875957178438) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 3277151) (lf 7010483408616565243930) (lf 783705509597364358)) (node (lf 91277957943850287122169894) (lf 1144050653250650119) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 9372062994310682837068) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 8191075021639542636556) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972959257) (lf 95660598870023) (lf 8560118000500578123808) (lf 5972959257)) (node (lf 134702591025317) (lf 1026943867054456862) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1022399588314824718) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114405) (lf 6789095451536813932558) (lf 16712114405) (lf 16712114405))) (node (node (lf 6509830175) (lf 963865986829303854) (lf 7010591507102250238000) (lf 6509830175)) (node (lf 1548349) (lf 7527082325669036064814) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 124805307924512) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114800353) (lf 972855591012335630) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 1253511) (lf 3178809) (lf 8191048005539336503318) (lf 1253511)) (node (lf 11745468587) (lf 1035945571099918422) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 9150503897146556252218) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404901) (lf 5903597691702104670220) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715087) (lf 3457383) (lf 6936804518712649908250) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 95662746484766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 9150593984532266614870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 828739303424589836) (lf 8523735119) (lf 8523735119))) (node (node (lf 12550627467) (lf 123151745007621) (lf 7674728328156437577760) (lf 12550627467)) (node (lf 12819259543) (lf 6862972516317008347180) (lf 12819259543) (lf 12819259543)) (node (lf 12691900403601495359512) (lf 1022399588717477908) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040055) (lf 7231844330904412749838) (lf 2040055) (lf 2040055))) (node (node (lf 12013854883) (lf 918833289090400308) (lf 891809489417191472) (lf 12013854883)) (node (lf 1564735) (lf 918829986730311726) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 846767996055027750) (lf 123709622460577) (lf 123709622460577)) (node (lf 3416479) (lf 7305604288900155785236) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 7231862348601457147924) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1080966174076698682) (lf 891816086486958140) (lf 8412490009117514285188)) (node (lf 1564861) (lf 9371954891426951331886) (lf 1564861) (lf 1564861)) (node (lf 134705812644037) (lf 936849884207251512) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476770955) (lf 3293509) (lf 792716003963699222) (lf 11476770955)) (node (lf 97318390292645) (lf 1144037459110920199) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 9150620990736868098106) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8191020978444014092300) (lf 893003) (lf 893003))) (node (node (lf 801725406134829203) (lf 3375481) (lf 972862188082102298) (lf 801725406134829203)) (node (lf 8855234388183685070992) (lf 963872580610506782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080987069898653896) (lf 9371981942711529554020) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177905) (lf 1044912086343974924) (lf 16175177905) (lf 16175177905))) (node (node (lf 6241624085) (lf 139646432690183) (lf 7969786163542802956324) (lf 6241624085)) (node (lf 16711622837) (lf 918828887218683948) (lf 16711622837) (lf 16711622837)) (node (lf 14899822746) (lf 846759199962005526) (lf 14899822746) (lf 14899822746)) (node (lf 136905641238745) (lf 792711605917188110) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 303109) (lf 3326241) (lf 846758099980615700) (lf 303109)) (node (lf 8486285992611741450374) (lf 1035940073541779532) (lf 999903577189875774) (lf 8486285992611741450374)) (node (lf 1450145) (lf 8265060178308352278580) (lf 1450145) (lf 1450145)) (node (lf 135805726957799) (lf 124807186972732) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 918813498284261508) (lf 3244369) (lf 7674728322658879438870) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 1117019159478976517) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688525) (lf 8486511192379956658252) (lf 51132458688525) (lf 51132458688525)) (node (lf 1663147) (lf 693631314603229196) (lf 1663147) (lf 1663147))) (node (node (lf 14429659287) (lf 3441023) (lf 7010555469509138186272) (lf 14429659287)) (node (lf 33538661720085) (lf 123151745400862) (lf 33538661720085) (lf 33538661720085)) (node (lf 16376168596) (lf 1022418279878557708) (lf 16376168596) (lf 16376168596)) (node (lf 2007267) (lf 6789077437138304417806) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915351) (lf 1144008872278605868) (lf 1044925280483508260) (lf 52228882915351)) (node (lf 105016045559979) (lf 9150593961442522431532) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913288357932668928030) (lf 1044959918455324698) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1720444884563640382) (lf 855762000700489742) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 139269) (lf 3359023) (lf 999880487445692436) (lf 139269)) (node (lf 11879653541) (lf 126452897726542) (lf 8191327260602071187536) (lf 11879653541)) (node (lf 15369609413) (lf 8855473082258443518004) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498665) (lf 1022435876628267088) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187857) (lf 3440993) (lf 7969714100451206758426) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 918828887084204062) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027697860) (lf 1144031961552699470) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 102258473943045) (lf 7969840204539308245024) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 1144037459110920222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1022408384407977998) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 7305604285601620901902) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509830161) (lf 1026916381612605486) (lf 7010609521500759752752) (lf 6509830161)) (node (lf 4094124077) (lf 8412526041208705155118) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517712) (lf 1022413883442593828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089185) (lf 6493929535256949604372) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1253509) (lf 3309881) (lf 6789122477532624715798) (lf 1253509)) (node (lf 11745452195) (lf 1117010364392734806) (lf 11745452195) (lf 11745452195)) (node (lf 1035945575395639430) (lf 1035930175722340410) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915945) (lf 7305550241306580729868) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456909) (lf 3342697) (lf 7010609509406131847194) (lf 11879456909)) (node (lf 62125695672337) (lf 1035923578652311582) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644899552838074382) (lf 9150621006130030886998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 7969840193544191967244) (lf 17114734831) (lf 17114734831))) (node (node (lf 4093911067) (lf 125351036698629) (lf 891800693324169248) (lf 4093911067)) (node (lf 16577454231) (lf 9150368781461153497132) (lf 16577454231) (lf 16577454231)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 720654011879129102) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894275619) (lf 1008905281503756340) (lf 972874282710007856) (lf 55528894275619)) (node (lf 69823216607263) (lf 8486421103894734667822) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859683) (lf 124805710577702) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 8559982885914686996500) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 7010555462912068419604) (lf 1204359)) (node (lf 1368103) (lf 1144016568389681159) (lf 972880879779774524) (lf 1368103)) (node (lf 12819243169) (lf 9150666020136072118318) (lf 12819243169) (lf 12819243169)) (node (lf 9003074085041039229124) (lf 1022439173552586808) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3260743) (lf 7674674279463350894614) (lf 13624270987)) (node (lf 103915460059277) (lf 1035953267681312868) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638077641) (lf 9372062984415078187066) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 6936651388628737638412) (lf 811051) (lf 811051))) (node (node (lf 10268876947) (lf 3187075) (lf 6936714450018637217824) (lf 10268876947)) (node (lf 12550840499) (lf 1080966172666970142) (lf 12550840499) (lf 12550840499)) (node (lf 1080987069898621072) (lf 9150666050922397696102) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16174948529) (lf 6051198666989325418510) (lf 16174948529) (lf 16174948529))) (node (node (lf 18144022454295) (lf 837764097616855084) (lf 6936804524210208047140) (lf 18144022454295)) (node (lf 12416622761) (lf 8855355984270085161004) (lf 12416622761) (lf 12416622761)) (node (lf 761933) (lf 124804636835862) (lf 761933) (lf 761933)) (node (lf 16712016057) (lf 7010591488410552565774) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1351813) (lf 3260709) (lf 855765299235373076) (lf 1351813)) (node (lf 3825541159) (lf 1117004866700378188) (lf 8191246189211708604484) (lf 3825541159)) (node (lf 13624729795) (lf 1080962874132250676) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 1044959920737026108) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1171471) (lf 3424599) (lf 936831192039817238) (lf 1171471)) (node (lf 1433647) (lf 1117024657909678192) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 8486529206778466173004) (lf 59929625468997) (lf 59929625468997)) (node (lf 925805) (lf 6789122472035066576908) (lf 925805) (lf 925805))) (node (node (lf 1677910037) (lf 9060335621) (lf 8191147090228696973344) (lf 1677910037)) (node (lf 101716973740197) (lf 136347495546910) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1022424876948422668) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7305586271203111387150) (lf 1859763) (lf 1859763))) (node (node (lf 34636696838159) (lf 837765197128482862) (lf 8191147093527231856678) (lf 34636696838159)) (node (lf 103916399583387) (lf 9150611975841031946284) (lf 103916399583387) (lf 103916399583387)) (node (lf 139653010940118) (lf 1022418281220735008) (lf 139653010940118) (lf 139653010940118)) (node (lf 17114783967) (lf 7674728318260832927758) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 204817) (lf 3211569) (lf 6789095455934860443670) (lf 204817)) (node (lf 15637815465) (lf 136348368306254) (lf 999917870841036888) (lf 15637815465)) (node (lf 56630151028807) (lf 9372026952319524274228) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 1044959922079203408) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957263) (lf 3375461) (lf 6936714446720102334490) (lf 5435957263)) (node (lf 96218744414351) (lf 1026915279751708702) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 1144037459110920270) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 747674510131773452) (lf 1957999) (lf 1957999))) (node (node (lf 14563877013) (lf 112159112134686) (lf 7231979448788838760480) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 1144039658134208542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270018969750) (lf 1022421578547707918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147495) (lf 8191048001141289992206) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 1080959577006932014) (lf 7969840213335401267248) (lf 1335331)) (node (lf 4094074925) (lf 837765193437495342) (lf 4094074925) (lf 4094074925)) (node (lf 12986944727638820388896) (lf 1022421580024102948) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1974497) (lf 7969669061156398088212) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1384593) (lf 3473723) (lf 7305631311597431685142) (lf 1384593)) (node (lf 12550758539) (lf 1026943869403299936) (lf 12550758539) (lf 12550758539)) (node (lf 5973286983) (lf 8855401027962940342330) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 5682263784414951669772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14027202705) (lf 3539307) (lf 8191201130125690634266) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 837768490630152222) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523155985) (lf 8486529217773582450784) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718383) (lf 7674701295563557027852) (lf 17114718383) (lf 17114718383))) (node (node (lf 6241345557) (lf 126450682544135) (lf 8191291205416773091360) (lf 6241345557)) (node (lf 1107989974287270038) (lf 8264952087519248678956) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136903762043033) (lf 1022420479438716948) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440295481) (lf 7010501416418004992014) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88253503491431971867082756) (lf 1116991671687872517) (lf 7674701319752812838968) (lf 88253503491431971867082756)) (node (lf 1564859) (lf 1008901980485697582) (lf 1564859) (lf 1564859)) (node (lf 811043) (lf 1022420481317765168) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 6936696429023057936404) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p39211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3184623931d8b7a163a0f7d31d03dd4c7e357858e83df18a432181e70d5a1a940f7932318a64c7c347849b0eaa189a991c1ef18ba1afc2fd864303ce1b7c10f86510e9218bc47487f711be240c491860f0d7e1b7c35886a50f521c241e7828905e24c8615a8b84a63f190c0f386ad0d4a4c463aa862083df17ec32181ef03ce1b7c35886ad0d4a087c37c86f717b2318462093130f7a24c449b89390fee1fc43f9892311da216c31a8463188e1dec3a08b0f0e86031498882d705e21a641328b85056a0f3c3d4531d8d5e1ffe2d0858e8c874c74623877b263e0dc43ff86430dfa316437f8c610ec617ec37c8c5d0dbe1ab410f87410f6a24dc3f888ed0c5e19443aa8c52a63b1ffc32186fd18b21bfc63087630bf6310436f821f08c64c7298fc7ff0c861bf462c86ff18c21d8c2fd86f918ba310436f821f263e16e45878c4b0a021ed449889370fee1fc446988ed0c6a116c2af8563039e177298fc7ff0c861bf462c86ff18c21b7c10f87630bf6158422d931d8c6a4c6e47687f1126e1ed23ffc6430dfe31843f5cc410fcb16d45874643940a08dc32187790df6310463087e50fd616842d78561188d1fae37d8c6118821bd462e8bd90dbe087c3ff8b0f018a0fdc3f586df05ae0b541348c2f26131ac41929308a6331ac41348265185e2e1419283e707891ffe10f8b0f018a0fbc36f83ff0ffd4c361ff8c2ea6134c341e247e58df6318462086f518ba190c31d862917b2087c1b4837306e21f9462387650b5e4c2498bc0c5161d4c564998922a6131b7c3589309185e0f14986931126270fdc58753118f7a4c1c16a530f9216216a986c2f326170f9c5c2530984d20fcc16b87bd260f216c485893891370354069802500fa04ea3f2cc4117b21b7c3588a051402280c4ff8137161e03141fb85b50fca035404d83cd0fff30bc13482d70fd7216c3f989390f751f9629c8fb11f3e3eec7dc8481049a153c7da8151071e21bc43a87e50fd6226c3ff846900d610ec06b85031f5e022424b8fb2a60b1dbc981c39d0f494c061c8806b25ff21d497ec9010ffd4bee1948740a5f310f4238435f807e093c0f3821886ab0d5439c835e816b00ec15380b4a5ef043c3a052f5863e0f12979c77b02754bc618e837ea5df00f418e83290249499e3bc9266a5db124428d52eb8a9a1d02973d2e722ea11f48bd52e9a5d2461c245917aa5d312342449180a5cf11fc2449172a5cb00f40ae8088a5c7079c10b52e186b20d543a9875704b61a3296fc75906b14b76028826f04e208da96dc6010c0a116296cd161090245aa96bc251049e0ad296ad2d508fa11ec8b752d5a2e6120c8b652d39b9211f46e552d1a4ca11d4967c48f0922135a966c2730d714b2e0b284a100a2094c04452c9821a0492963c24907154b160b883c30b1a1ae2961c10d02ba0492960c26f0db64afe25486b88aab15543a052bd8922147a95dc053092a022295cc6030ee21d0295bc10d069a049295ad2b3016e1b6c15a52b3807602d2958c9211075106e20d8431084e475a003c00f000e000403584650ff2243e48f889a90fb21ec493882e874f0fc406281c8874b0e941d380888d3f127c04446958d2a1ebc49187f710f2243c1d6869f0e651a5634a86990e660eb4489891d10f9071e0e38b60a55f24cc43c451da4ea175a28bc51701021472956c4fb2557129426352a9864a0f34953c6b70b2d4a2e367928aa50317e43a686c925014a9618f835ca547180430f529590462454405528d8ef61d02943c3d704ce0ec25e1c3a106b1071e69081c7178549fe1928740a4eb49bc4694d1387fe0f125e1cbc3192a306e1fa83db25292f0e2d6928718362f0c49187f712621eec378927e9787306c946859d24da2f0c93a87ab0f5a1d0c3a587490d761b2c62b8d13198e4a86109929b8c02115c3135275a53e16749368bc325361d2468986d924e94a7e1e5929d8d6e165294dc59d24da1e9c5e186bb0d8a49d4689528d863e0f0462b874b251a0f843d5528d8b32331c93cc4a90b2949ce3a586cd24f1306e416827904e6306c5e186f10f7624c43fb892324e549e61ef87a8a4e71674936482d864a0f120e3d2731a3e34842d6927907de0fdc1fa8c1b192a0c943b78279073a0f341bf8169039e1674093929b12461fdc41681c7017e1d4421682eb0d5a1d0293ccd21251a325493c87f71246167494dc3cf0f561eb43a586cd18ae0fa45e15279926249e4690528d879e4a5293dd28d0fee248c93d887b0fde4a6649a92978f721eec39186930f5149ee1d7872924f54a562d6816b0b3a4a343fb89230f561c8c39487b925270ebc948c935251f249c43d528d90f224c41d7872d0f714a2e0568294a4f316b493c87baa5130c6c1d6528787de0fdc60d9285864a4a0e13c83c4a50307f4308527f8816306a93ec4fb0bad49ce2ce9272a4f70ec434c87a8a4e734843ae85ad24e6248c3fb89310f6a49e63778ce4a4e71d143d387ab0d761b143668d13178649cc1ed8c94a4ef126c3475273879e09cc93a9273079549d61399275079e0f041f08c570eae084c20cc2b508320d5a93ac3cf078a49ce18f83e118ad23ee49388faa4e31d1436587a8a4df24cc498526d8d9a0f8c3d6526b8fea24ea934c0ad0335499e30186fd046a1932932c43f08ed498e3ba87ca8d13168c252846309dd1a1e34380870d11) (ReplayFast.packedGroup 6 0x1bbc3b28c3b0df21bf462e8c590d7e4dbc2fd8463126224dc3fb87f1124623b43d4862d0e861d243278c5308ae187a985d1eb10760f3c0e58bd904f227fc99f8a05140216340b7816d0b724cdc62386b90eca1be462e86bf26524dba8f5c83b079e072c5ec827913fe4cfc5028a01189616742c6816f02da4cdc35c86df0dfa31643b19349261520ee0e58bd904f220b40e5883a9fdb1ce4195852f089e00c242dc59b0d9e02b4956482f82f2062c7f647f58aae0e120e5d33f0de24c4c9bd91eb12761fd441889390fe6216c41793130de22c3c62080c5124a4cfc9a383e7269e05e45c281cb04ca049c16b92cd043e0ee41de842906f54d3e99f81c902d24b3694e9334a58b0ffc1e651eba6261bc49ac482fa6261bc499f9377105e1fbc9629381161e05a40b782bf267e281462080d5018a07240c883ff1f4d20be9bb8169161e4c4c378933f105e24d49a791eb0f794b169bb816f14022494962937d0e92314c36b86d9187602ec5c280ad07c63be2962d37702da05bc4ff858d26264b34962538190621fd449d87baa64f40fc0c49166a59b4ddc358882d07824c9a962ca01140a4cdc4ff92cd258a2e141f1920ea6ff0c94993537d8d761e9a9a7c9ff267e16e49a78c4aa6f71fbc49a87baa6f3126c0445377940a28043f2d29d07961654195832d0fc94dd697e806a90e724544395373919621de4688876a6e319043464425884a0df29b7c6e30f6923f647e86a2a6db163c35b83c4a6d70f349b4c32b065a1f942cb49ff93fe4c4635b858e93ff163c1ff8a01140a16449b483c513fe12a46208c3b0fae1f7c1f38c6118ba4c445c253698656215c2c753678fde24929b2c4fd0e154d8e3fb89230f510f2613c840107914d8613c86b8a6bf1f5c630535d88ae135a9adc7390a654d6699f87baa6af09fc0b783caa6a7020404281dca6a31bbc3dd4a038952163a4ffcb0f1896280c9a8935307de27fa9a9c3ff26a54d469a58592a5ff03147dc49ff839e27fa501cc4b0b3a4d4458781cf26a627fe5878c4b267e280c4ff9357085e10b42149347229a44fc49692ff11b71fd446d5357a50a2f641fb8c6126ab0c949939262a6a72c3c62581cf267e45a4217921107c62e14139882ca5ff09242ed85d901d612240a8806b25fe0e4a9a8c3ef02d22c3c625933f080631842008bd90de21eec49d87f510624d3e0e781c9018a31029a6c22f10ad4d2e2cc84a918754d1e1e783e7268d4d2636693290f694d1e5c293458d9a1eb29a1c77b0ac14d062069262a67f1fac6308b0f188216ac3eb8c4aa67b1e9c3f4933b8ec61ba43db46358bf618d2994c7e90f594c6e12a824f0c414c5e3018607046d4c1e3fb88f90d45344e3d785f78d46248c49988f8815302a40f38a01049e08541f385f701511f9625787e490af028c0b687e5895a00c22fbc1e71402093c10a84ab84e6129e1928d1283c712ac25380308153087c62080a904e609e45c28bd90dc61f9498987bb260e4ca2054cc410fca4cec61d86c110ae2e1437180a903c60814629874907ce4c5c49887f71246167c3d341e3843e17dc99d8c3b0d82310427e8857170a1b8c35484af095a4c6c49887f71206248c383870b0c9e0bc415a83cf03c54cee42b8b85188202a410f86db0fca17dc95f5325865a00c298dca0514021ed43dd932507de0f9c018832d0789215e42b8c408bef1b8c2fb86010c06314c62c87630ca24c6a99cd32b126d215e9888c3b0fca1b0c37180a9140a28042548b0f266a05b40b793370d720f8c7cd89230fee24c43da87bb0ec60fdc42b53378c0a181c0184f9b8dae3e6c629533587fe4cce19283cc90af215c62c53318eca16bc3da53118d864c441e7859f0f5a4cb6986892b2643242c45353118fca13f436186e326221c2c48187f712624c5e3dd83ef10594c461798bd9080220b2986c6c309fa129405684c6a3d71d946234f9b8e921ea20f1c1e30f513e3e3848f21924a249c482487ba4de240a42cc6db2599215e11a8bd890a31b8c3db483b88022f6232dc27905d5081630086d9259907be179870a815302a4630820503de4c4c5ec41ef845607ba102c6a50d5a07bc12a824f0cb61b1410247e9a62a24c232dc6a50d5a07bc12a824f03c602a4630932d04a21b7c35887b712621fdc49187a9079e0ad41c6c3e31709078e3a187490c42314a054c1ef049e095412982510472020c03f821f03c60fbc37b8c5d0d7e1bec62c86ff17b2310436f86b1140a280450189ff261a2c3c06980c507e230bc192932726120f341e783e705a23e3c7cd92c9170a215c32d80a91e4108169888c5283c71bec62c86f718ba1afc37f8bd918821b7c4ff8407261a214461781e326420f3c102931705ad081635f933083c747ac8e79195059e19441c6885910e21fbc3f4887b1076081410183d903c60eb2428d30d0dbe1ac45008a0313fe0c949939309079a0f3c1f391eb239e0b3c5c292c90cb6215c80f80a98fee0524428930101520a4a998c85710b21fdc3f7892310f64cbe3d4872907594cb63b1822d18b14cae48e88eca653099417982cea6374c6c31748fb91f61a8a98cc4630c692306477890b11814c36134930d26314c8635886a505e20bcc99053258ec64c92993c6b11a25190e18882b483df190c0f7932584663162991c6990d421c2c16184f283df1abc0f787630ece)) (q (ReplayFast.packedGroup 6 0x9bc98c52f3809e4bca05ac0f701694c6e300931aa5f3014c97c53318dde4cc2971c24f25c54b0e01e92c2a59300f4964423780a208da239c05308e511de029847688e3014c238446f80a611ba23ac05308e949960299264842f00fc10b40bb807602ea05bc03b016d07c630381f0888318142204125807a049206ac04d01a91936301864c8277013c09d40d3809a034a067c04d019d034602680d0817300ec05c40bd807602f2310c6010c41189630086248c97180c32546498c061922323c6030c8d19163018644842b00fc10a421d807e087210cc03f0431086e01f821a88b3010422c46238c02188a313c6010c4d4f9e02693e68c3f1b4430f53bb8daa4eea98bc051262d4b6e02092da8fc71f8c00953ed81d64c029f5c0cf013a027c35c53e98d6a1d02935c6e90c5d22c637784f30f7a49ac45853e781e64f9604f80d0a7c709e420582ea85d3013402882e8a087180c11a9042a7c31b240fe8290a7bf014c2ad53dd8c0e1ad410c82b6a7b7129427d84f2a7b33c0481f818722cd4f5e0b981871d6d15fe2bf855ea7ab1d443a0514da71e00ac08882370709415e82b818b031e3a5a82bd057030e3c52893d12720160cd48a653d39d8640049e8c19522cd43467dc922f09ce48a283ed1611eda139c8b14f6f9ede41f40d990d0a79f436484281b31eed4f2e93788de924b0fcc9e54425884a24924cfc03b007e0f3c9e6938913d60f7c4cf53cd86220af29e5c6f111514f260a49300a78700f402093c2a78f1d2436287a8a78b0c4413982b690a7242c42953c38b0614c29e0c03b0082144427053bf82f63692952c03d007e1d4c9525315a1923fec0bd8ebca51309a494450438ce61dac9d648a98f524c5445448af921622ba782d0431e0a061c8b553bda6c63b040bd90cca6c705cc0c38eae90f34d8c43c48e5867221ae472890b10d54eee01d803f060a09bc15b53b99ed20cd478e53b783fa37729dac23b1bf14ece37c827908160bba9d8c39d07fe0df29d7c03d0076010474c860b1d194eb637a864691db00f402085368c3f180430f48ad91da247445653ab864a0df230fc74f0cf2187a9d4c5790ab14e9e48588e4a74b1ba431647fd922a1ff40355377a6ee01aa9d1c7490d8a17e41ad835903e60f3c30787a92743238c48e8928a73f055c04442d985b208da488c8c3103f247c40f4733924e2444399539d89ce4e6e2a08a48902b248440a539987aa2e2a9cbcb8707aa2e529cac10502594e4e17f839110e621829c8c47b26014e3e02780510709244e48e89130e65231e48a88c69013247c4044805924220129c6c16301f602229c5c04f00a20e029c4c3d907aa26729c3c0fd01114e1653e8a7f01114e0e2b992fd80d64bf44645377a6ee1ff29c0c489029e17542b9850d118e4dde48a88b6907b245441e535995562abc044534b82ca022299fc5790ab94c9618a831301114c6618293138df20baa984c38506fa04440ab813a8fe716743f948bf923a22fa7cdc8dd11612e1607f80889107223444149ff86060b9a498c30305d523be48588ee91f316e42c748a9926221e441dc7b7050f1cb41d640a98d52163c2d0859502d20a1c63080a9185e2c3c1fa87ef87b649ea3e4c7030fc10a1e1438c2f0d761aac35288a90f8e16ec6258c4110761f242cc8c3b0db61b5c3698b8518a631741ec86e51f3624ac48589090e161c1c17882f30ca24ddc5ec47c9915216ec6258c41107616841438c2f161e1fbc3e448a98d52163a453d2af12451fde38482f105cd1f2635d87a70f5a1d241ec8c530db22e12143c6ab050d1a264528425924e2352143c0a918c227fc2dd8c4b26261f24212859d015231844ff85bb1896310441d86bb0d4a2c3c99f828718ba1a2461d86d718a61d243f8c7a70fdf24943f788d50fe51a260548c6113fe16f46238c410b76312c587933f094a229c3fb88a909de1a2422d8c590ee21fc2453c9ff015231842dd8c4b161e4cfc46987f3839e176a3f8c6450c9e1c1c48187f7115213cc062926717b10a1e0548c6113fe16ec6258c4110761aec35285bd188e4cfc36a86d30da22e1461d8c53094a17e43a487a7124624a449587f70fe21fcc45488f911c6229c27786890d46131c22d8c59050e1dc4307864f0c8920ee28084fb18ba1b4c61d47c9815231844ff85bd188e31042dd8c4b140a180c3028c5908ee118c2ce8e50884b4c4c0548c6113fe16f46238c410b76312c587933f140a280441d8bd9018a109435c86f70df61f2462e8c590d7e140423184f511521fdc48193090e1510964ff80a918c231042dd8c4b267e281450084a32696163425487e518760f3c36584fb0f5a1094279483b881e1bfc41d53138152318462086e50faa317241dc6b90b1a12bc25693250799109649189331151072e2fd931881534c4c41d86a503962f6413c8401084a0f8c5c283030daa0b9c0548c5c884b072c5ec8401267e4d6441d86bb0d4a09e43d689230fee24c419283c526fa316411a8779084a0b9a9bec76326f71ba43da537798b208d4173535990761a940e58bd904f22814200859f18761b4c0b78c5d01520bbc173934f81e2034241dc83b26254c961959324a68f1acc2ca531383962f64985c279266947ae231862c907720ec1e791eb2616072c5ec827913fe4cfc5028a010b1a05bc0b685b9266e3104623859f0d72) (q (ReplayFast.packedGroup 6 0x11e423e848322c250e48af5531865200c2a97c7190a3d54b604980ed01a120ee93792af107554ae39f873b070154a63db9291a5220eb2a93c25704313e3e7c787a6aa4b1dbc1be537980824de2a91d01d20260a2c7445521a7421832a8fc1090255547606e80db2271546e07480df1ecd405e01a8039006e405aa8cc07d2565545e3bc864caa2b1bc413488a8aa27122472f551183c20892a87d13d23ee17548fa52b7891e4adaa86c8d1126d542e0f081feaa130a8c10b487d808200ec26d43a787e209a41d3887d0761541e3dd92750bb55416192928caa0702040ee55018ede4f52a7fc7e90f5553f622d84f4a9f71dbc35a93d4a9f303d405e54f781de034aa7ac1f3251553ce0d98f6ca9e321a419d54ef89f632baa76c32506fd53ae1239374a9d31d9c0e554e78e8a1eaa94fc325253d5396192840d078d538e13c83cca9c324442b754df8eba1ee2a6ec2350709536e36587aca9b3044409d548784ca521aa6bcc7909f631b2a6ac75d2951534e3ac8740a9a307f43a6860e876b0fd43dd87b90d3a1cb41da54cf87ee531aa66c39529970c7496f54c987aa4a22a63c6f10f7553163c98644a8c70f9ca3154c38f0e0e1c1bf54c18ebe244aa5fc327046d52f634c83b2a9770c741cb8356a97309bc15c54b784de0baaa5ac7570e8152ce13786b8a92f1b2ca4b54b18d8a1b345de54af8dfe103c3e554ad987213ec61f54ab877a1d02a06c757281952a63d387e90f71529e9f483caa94b1ddc3a054a38eae4a8aa4ac74b0d9a5252a50c6cb1971527e0498030a8df1bfca37549d8d9a1e9aa46c401291950a63a59428a937084c20c83c4a933084c31054978d9a2e7aa4ac3df0f5d524e1f08c5ea5a31bcc96854918eaa4a82a47c2130c4d523613c9450a9170f84a44c74b0f55521e06286f305a552160cf81a3215d520e06286f327b552063a293f6a8ff1adc15c547d87c20f6c616547b80fe020c0ee4b8387c20f8c5c154798eaa123c22c54778a6614c43aa8458a8eb113c297547382d60ebaa38c31f06b10ab615686b8a8df10243e554618b5a1bbc9a884fb28c24f6aa36c8150ff151ae10994698db2189aa33c40328b151961f193489fdb49e40b78feca8c709cc1e25461835a176aa2fc48b049a4ddc285545d8d8a1d243d3545b813a0352a2cc27328a1515e04b92b2a8ab082415a419b925a20ac0cd545391a61762a28c3e525e9513e33893f0a89b193c322528388024a0aa25c5670bb1234e46a88d326ce49bca24c7a70d261ed2a23c64f08b61912a22c4a90dae115ca0485e109ad510e2b18782a8831fa43d4543f8dfa1912a1ec1eb042950ee36e86b8a87310f42375437a8124fc422b84a10b16057c29b54358b324fdc27d93cda79a24b2a19c7a9114e0ebaa18c6fb0ee2124c2508644a85f1bec3b8864d0c8a0954348542d84f60334175542b82224bcaa14c3e10f5d509e222888b00d5509648e94238f06508645c8916a83f114c297541d870e0d5aa0dc09b019d24669b38918a78b12949e2541984c21a2aa0bc8650ff550560ae8124a827026c06a53f18dae4fc2a08d2f70249503e3fd886505fd50361098356a8172114222540988ae14baa03c12f280b207c3f654038eaa4a8aa00c4570aea4ffe3aa852ea6bb1b5c9ae53fd81364d3a9fdc09b01a14fe6088817086130c241838088a4d3073c93453f78b324fd636587a6a7e71b5c3aa93f188ae4a8a9f7c26907b61ebc45383b0a7d703cc06953dd81fa07729ebc54b0b154f3646d85d6a78b09a41ed8d12a763092498053a584be1a2a9cac30f061a02229c0c7fb10ca0c029b1c6c50f5d4c8e2b38782a61303c406952d184ca23d295bc43d08e54ad632987829fdb0cb47f6526b8de64c8a8f5c04d27d5453630093dc92670ca48a64927a71e4c22490c03b2569247e0749380923b1d9c8f5491b80a64b4248ac5fb24d5242e0c593d6921306249b14901808e4e5247fc5fb274923f636a93cc91ef1b549e242d980a20b62474c325276115fe3b6857e9137013c44d48e182ba4ada319c5fb0c6518c62fd86308c1b17e4306462d8bf618b2100c0370401080e01b820283ff00dc0ff444b8072112a223c039088d111601c8444889300e422440af806602ba097c047025d04b6023812c8267011c0994131808e04c2095c0470255046e01a811a818f011406340cb808a032a064c0450191088e0248222844b0124112422180920882114c0490451113601c844c844f012411344678096119a234c04b08d1119602584648c5f17ec31748a5924e229246ec92711c122e649988e8912b240444a484b9202212a41fc901107d218e4808862901b2404406489f920222e2449c901113d223648a8892909324544244823922a208a40bc915102d21b6446886c90ab223442a483191ba20c2415c8dd105523d648588fc91c7242c48448d1923a246a434c91d10d1226648e88e29117222c44c48cd911623da45ec88b1199228e44588bc9123222c451488991a223d2442c8d1111121964688864909b2344426484191a221023f3c9210fcd211649088908fc7247c3f14803923e2212400c91f10891a8e47f86a280d7200c03547fb900201aa3fcc7fb00d51fb63fc806a80271fb400947e78fce004a307c5f90c1d18462fc8610a7cb01349f2534f809a4d3a9d6c60327594f0636993c0a633) (ReplayFast.packedGroup 6 0x1e8c340820d046e44b2a7dc6bf2b2d22fe93787b48a8f0fbc5ee8bf10eca16943da839d126e22fc2a38bcf0e4f1d2c1ea87a88a8f1dbc18e912d25e2049c2a3872727aa1ea435386b5262e0f3c96b958a98031afc2cc93f70f5a1c8cac786e318012f465e185790ac61afcacd8bd12b1a53ecac8c59d0f5956363718bd3179e1d942d28c01ab2249d43da4bd1ab3615e42b186bf0dc616743d387230e9256343da89391276238c46d85d70a022f44600487b90f61ed2a7dc31f07de0f3ca7d92f4ab371afc3a595978b3a1e9a5e1c59d1785564e9649278a5434d5c99b959297a31d4430093f10c9e1e5c383831f0a022f425e1c5630af2563437187bb1276236cac892a10d7e1eb43d385d70e921d2c27c85012b2e2f0c2948c010dae566625484d697870f3c3a8853708ae2f0c5eb5597979e0c7c5fa95958c025402ac9c76f0e81564628285990bad2f0e3a8831f17854a862bc86bf0b3a1eb43d387230e921d2c950558f8b4a0f6c5f052a18dc61edc49d88db0ea2158cac685d70a0a0f6c1f18bdd17ca2f345b786db254156362d285a917f9562e5b883d917b9562693c8b70a9331b64a4c5587838e341a3cbc7970f1a1d02abbc38f2aee046aac2c33503fd560e089874090232244408558182a604943ac92f325de1d02abfc277046255f637e82e6aaf755c43f6554d82b25532abcc1050235138635286af09b5136627086a909b155de43b881aaaeb1b6431055739122213aab8c80104420afc067556f806603943f6556d8c26133c22c556b8c7a154423955698d561adc26e55678056009c0b8556580d2019427381bf08ca04c4ab1c8911051558621d8444aabf1bec3e5555d8d1e556e041858aaab303fc290554580fa162aa9dc0f90a3d54ce0958011044152ce39a8532a5b31b6ca59516182c6162a8afc08700fe147a7c7c6bf1f1d44b618e95249b8b1de437e82350c8d134e35486b70569132e26584d30d710e0e1228037008e050c9ba437b87061cf41bd4677829604142a0812e8b0b162c3a8876b0e811326293874083bf077c8b28677226e161407f80f722c6120c26445858cee44dc23c8dc522be121c241916b22c61c7428f85851b8a457c23d9161090e45ac33b913704be4aec00d81df22ca11e42ba846e9b8b19dc89b8585008244b48b1847d091645848b5825f257519de33b916108fa458c6e28ec308f6457c07c912d83be4594294900122ce5514a9d46779b8a3b0c96c81df22ca11e433b91630906457c8b3953325f215d42a585530c7219048b485c52a5a44b483d916905e23db417682c703822bcaaabc823025d19de6e28ec325b203e40ef916508f219dc2ba952e8cef371476192d90b0a00ec07c92bb03be459423c84750cee17b42c552d983be459423c916b25b2122c243916322be03e426894390aea1462aaac1c120f5554e08a8740aaa30c743a0554f83d60862aa5c34702490d4e12d802b25ee0d4ca9ec61904314f4630d86909b8b077c8b284791b8a552c9e890012a7a457c23d91612a9e14ac8b3819922a20d143a0863d0aa211d2aa7c5852592433c0c19166aa9b154c09d44c98992457aaa5d16b090e54f48af55498c7a1a32aa0c36d06c21d02a9fc3710e8154f605381df22ca132629493d283bf12248b1953f01e63db4a9e848922c654fc07c8ec301e63db404680ff226e01fcaa0907b090a457c020847f22c210f4029848d22d6019c03184791b8a12c426484cf08de11c429c87770c5218e432086b9225a5524aa580af03be00440f088072242208c30d8217043204b413a8759036600c43a08115219d5526141828b2242186c0f48216aa7f12148af847f22c210f4029848922c612348b5858508f237149bc825504b6097c8969121226e0784a9f84b109a213242678ec3051655247b684710c72553435c554980c601a4163808d2a920882a9fc43d2a7e1162aa0d54122cd54f6246916b090a457c23f9161087a11e422c861b22421824244916300d211c4a9f86290c8203e407f912d1d8644dc0f082c72a79550623f9161090a457c23c954125f1233e40688ceaa8311e4244916308fe4584242915f087a12348b580690c5218e4320912d2a821c64aa7851301e603e407f84591eda3b0c89b86090c360b1c89081e12a7b0a2c111953d0401553e23c847f22c212148af80530912458c246916b0b0a37149bc851b04b6097c25884d10992133c89091371d861ae40f0828b2a963db4aa6c09d01a1552e0318069058e02341119549815e2014423554188fe458423c848522be10f4aa091690b8611fc8b0848d22d618f431c84790912458c242915f087a55043e58641225a45a402985852a9203cc07f8f6d05da44dc1638bff182e16d45795549a6f219d428f55418aae11ba2c2c4790b0a4594244916300fa12348b595412a5d551e238866f0a3d55169e984d12a87025405b55418b0a4594242915f08fe45842449163091a45ac04184792a8214cc21e86170ea211642888690aa8316148b2848522be11fc8b0843d0912458c23c815308de11c43bb85e70ab954fe238866f0a3554f64008838aa7705fc8675539903e04baa9bc4572a6b1d5429b45858af601f423c953322c654d48af848722d61614a97553588f215eca9991632a6a15eca99916308f250e496c808308ae162438c8690aa6b01f42c28518aa67)))) (q (q (ReplayFast.packedGroup 6 0x58ee40480c6abf7180430395faac7338743c08e60ac6f58dc67f86611a0d58de32986591a0158d601280b6ac67182c6e35631828204b2b17c895104958b60739380ac57012c0238d98ac5300940925627abe64d1ab12cdbf0ba23872b11c73b0c061814238855eac431284346561fac3e17542e98e60ac3f39642e88e56ac3b1804303961b84b60862b0cc6030c0a152c2395617892e1162b0ac25506f9584e0aa837ea7171cec39f938aabe700f4af956119bd6363c19a8e20ac1f1274aa2851eac1b1804301807300e21a2ab05ce691ba605e40c595f51b6e363c03792c890bf1f9c42f4d299a52351c0c38d8c9a53062c0c78d289c2b37643058e14ac1358246e78d47030e05d46c695d11b655826b048d2f02f2062c69695d11a5158260c78183032a3694ae88d74abeb39a40bc95f4ac0f053ca0bd41705f158161af82e6ac0703e428c56018e761cfc301860701060594affc237070157f62d78b3699a316d466855fb84b20862afccdbf1b720cd46ba4da19ca6398c2a08da0abef094411b55f59b6e39a40c5818f1b1e352caf9c10d2be3025499b55ef8c02180c04280830d1557b624f871d01fe147aa4cc75729314dc624a9370a9c3538409752fda5fa15b2af5c39126e615baaf4c7fb10ee4b1aaf3c6a50d560baaaf2c6d92545578e0858124a6e309549b8553fa5e654faaf0c1e70429577e07b92b2abbb0c943bc837eabb708641af825b0c8d5766195827d0789575e313825b25455756282850117dd574e35886ab0cfa1c827f6cfed24f1437e86f8ed302f6404a7f6c01b063e1ce47f6844f0a6e57460af92c88cff1d1c33f54c58ed653143a055cf8da61454ae6c0f509b9572e077941aab5b1d44ad645938952164aae4c6f7268122fe45f8916ab8f0c7ca6955c588ae4bac29755c38c061ddca6955c1a8821ed248ec5fb123956fe0df8f6aab7b055409d55bb8f4e56e648c8782ab6f18b43c1845b0ac61562adac5bd0f9556ce99b927ea84b1b942fd8659284956c62dd931fa4c616ec98f48b99172248aad7c92b11c61c1aad6c76f24fd56ae3308782ab531d44a8255a7846600c2ad2c4430c19568e49b88d10f055686937937ca5371d5494d559f84e60f9c253559d8eae084cacdc3eb06ad565e2dc8590ab2b08dc1be558f8b72280aac6c80510bd50863c194210c5956263db869d075952464688906a91f05a42ca544584b60872a0fc49b08b1507633887a4a543118c99885af127222bc277527b8eea5542600c6e30d8214143834bcf84ce0eb25b9c64f05e21c2230fc4570c3d2db632793f293771de43a0430f856a0aec18780b692371b6ca4847a389520f0e256845886ab0d5435f83c3278e1d241e783e307c20f6c3d3859f0f462f345f18b6f17ba1d6493c84a914061b6c5ef85b917c24cc449c93a7299a0e5418e812106ae05c40f980b10c22110c26f47a38e061ec43d189bb063e56243ac831f26ae05b45b689d113a62dcc60a8bf307424cdc25486db06ae4f54104876b0eda00c448d844f08812db625587dd16ed26ee5ea89bb13722db45e78bd90fca09cc25486db0b0605b40b78fed266e1ae49ea876b0e011e8e3a486bf0dc61984600875d063e1d643d187b70f6a0fbc2d0931125e91e8e49c8937274e2344307878503e650721e1c3c306aa1afc3d183e307c20f6c5e68be317ca2dbc3ac82130db2189c22b8bdd0b3e1e9c3a287dd17d52fd639e83568f470f0c1aa86bf0f5a1ea42cf87430e8a1d2cac68bf524f212a43d181690b1e2f942d0927b07ea2bd25facbf30fba2fe23d1c60108ae4fcc36b84a92812189c29b858f068e51143cb8c14883316e42ac43c386aa1afc1e183cf0f5a1ea42cf874b07ca56321e1c3550d7e0f0c2cf84190f521d0c3a2874b2b1a0c7c3d18601063e2fd4a808bf897eb0c7c22b86d7291e12a49ab84df09ae03e495947a393ae27545fa8c1924f205b495044198b3e0f8c1f0958d083212ac5ba441988321b5c3ab8457283e523c5b944198eae0c7c5b887a328c609cc36c8418a83f1d5ca0f558d97aa2f5c5e7949b8eaa507ea228a0287870d5435f87ad0f4e522c1f187430e8a30041e184ab0fba2dca4e1c2130db20ad21e1c31f16ee270c60c43558d7e0d542ce8bd10f5a1e9c1e783e30e861d143a483c316ee2fac60c831f138709cc36c949a8cff198430643c38e8a1d2c5ec435587864fdc39186bf0b321eb41e7874b0e921d0c28286e317a20f8c33f89bf13862f345f28b6f0742084c36c83550c4e0d5c091812108a211541908031272a09d415a467f87c60f3c33f8c0189562db233fc3e3063e19fc5ba946307de2bd43db85ad0d0324ec46d87f28cff0c7caca45478dae135c26f92a301f21a0433f808887870f0c2a386bf0ea230042ce8bd10f4e1d24a048be4a54b0af415c820904ea00c2600cbdd17a316741ed87ac8787151c35f8751078616743d387490e962f5ca048bce87871afcac885470d7e0f3c2ce83e30f4e1d24952831f0ea20e841ac835702461e8c60087a3063e56241e18bd10db6084c10789d7283e02249ca80b3057156261e582732b113006a318bd1a8122dd25e1c7890e811e8e5fa821316e1151e5e185790ac61afc3718bd11802151ca7d87a32b21562e30093d4a7e31dbc1cb92f08f471d243a583db0ea20fbc5e68be5289e115c9f886d70c4e) (q (ReplayFast.packedGroup 6 0x19048dd81170256089c0608892867f005c06b92bb0056086424a8dff07461a3431e833e8f1f1254015861b04320c8c3ac92df0e821e3caa447978a8204fc0238035023a040c012802b08762254abc832f04321824224888f108a243c40f87970ff122562a08047023a040c01288131032243c40f93750f2f1194b3f80d701865af230ac61508fe11ec8ef889523b1185680e813f008e00d408e861523be128444a91d908765594035888b0f2e1824224479780561e5c10c5565804a007c00b80d70112058c89a80db2d791e5e80e86150f2e477aab0c12f2ac611a23cbc323094237fc3ac879706b25b24ae1868c912b12840158dff0c36086419184c90f2e1e663bc868c8c2b04fc081802b0cee208440a861523b2186c10c832f0235185633b8821102a04fcb1795790c120cbc10c4375827e011c08e8025093e126c8ee91d92ade5a04770411d805608e4034956121261e648e68245049a464c8f2811d092a128424d91db23be47641ba901d112a0cbc10c86092c5d0dd6ab090930f32473412691e5023a12548ed84a123be150424d91d90876127c8ee8081048a464c11f91bb004a37fc1a9837523ae5594b5e411d8f32473412691e5048a464c11f91bb2ac2424c034806500c208e4081802b005a37fcb66810d06a6439439a863f13760afc3b7877b06ea1a3423991d70c12185430d91db036a476421d812b10422094422880d088e599c2588f9105be5aa477082b9097608548ee811d01e65a6ab17c43b0cee58bc22456cf82c65a12b66c7992d9a0c8c96f56cd80561e648e6824d23ca09148c98239043254f430d8536937700ac11b832913755b2e31d82370df21a3ab63c61b0d19225621d806900ca5b1cabc86091032225422456c78a8201a403295791026206440e890f112a22f42b6856f0efa5b2a449d3fb1f211e666ff83292d8e464c11d8247237647941b588930e821e643aa937091270e748ed96c7232608ec8dd836b048e47941949561212601a40328239020637fcb6684a12d9214e40978741104a149c44991d9087611a431487550d195b368ed9561212601a4032810323be15040978829117a15b42ce91e0ad9701a411c843b08ca11a4222862909f61a3424f91dcad8f55848498065020600b4b63877906d61dbc3bd91bb04824794b6491df2d96476c2a0812f1042205442296cd065e0d3408d901cad9b01a411c802b0432182430d91d908761122b65c49508e55b260b284a1116722cc2c556c7865208e40158dff067e1d04b62c75504315aee21a9134ad6b0854af28218aac308e46ff9561239a0da41b691bb048208ec8f296b523255586ab08dff047e091412691bb232647941bc96baad87007c00b8497270d5b0607a80b6ad771864ac155618216558408992deaac35aec8f29561047237fc1b4877923765ad411d9192ad7f03d49595561aac24794b5dc241049a46ec1b491ccaac30cbc085901d00d2019411c8103004a37fcb5d95830eae1d4cab0868cad7b03447c856bb8216044cb5cc73506da0d62ab0c081092a127c24d91db23ba476408d8819112a5584b5bc4b1097602dc77056b58056560c19f953ca96b0c74a5a48cf89a214622dbc0df09d2171406488cf0b6d5ace23e8464ad63098404456af90ee209a1bbd58302750dbe1b783770e8122ce45985e323c55ab60d396abaa5a3e42459c8b323c15aa604980ed016d5a9e085813a916722cc2d085f1226a063c0bc8ee121ca5a8e5019542ad3f096c95d48b38be244d445980ed2d3d22ce06b85f1226a17047c881af2d4603e48ee84e90316407429491d9090612e428488b7116622344048445001e0322b52c52b2a815a8e2f896a1a26a5a7e0c78ee0ad3b163c0518170932b26644ca8088ad37005c00f8088869f005400e8088867f0d3c19f8740ad33560cb3d5697824a1d4497b5695809610eca13569384c21a32b48c34b2585025e04b80990d715a3e2a79688ad1b186c22c55e1849e5782b45c4e701915a260ac94d8ad0f03b49595685807603d4044568388f610ec2328445113b211444e568188f202044479561096202dab3fc541025959f614580aea7a3126c9e846198c320d7ab3dc1590a9e04eab3cc0492cef1fecb3ac877071559ce4268224a9d700dc0a28047091a53aab38c245071559be2bc87510a6959b628f85192cd71b4c26f5439891e50e234fc0ff0d3d59a601c848526e9599e04880c69213242473f81771d1135ee35a86010c0e35ec05b807f01ee086415a56658a82368ab31c8dd11d539ae73285cb1cd5597e04d9336abe3592caf84d7b8d6a597a6bbcd771bb2384419b8d7aacc3036c6b3565f8576549c15c565d8e0a372ab2dc4430a694ed616282f8999304fc082812a98a319446644c4f8c02180c6278c530cb231426eacdd5276a37aab2cc01103fd595e19b950aacab1c6c3434df981da37e2b29c32f0666578c6c7438fa6ea1e041c755278c02181ca93565181d603746b35641ac8231626bbd6511afe0cc46bb565186660cd46ee438f90ea0e3ab27ce2f0baa38ca6eac24704823752b26c0e101d2350ab25c01d00da02dab24c34d2bf537e604980ce9bdb37b4706823d1bf137b612582411bd958662499618ac8f23d443f83b2ac8b1c147045643825a2446488856cac83194462e563f919215cab1ed2c900de57caaf1c1532bc5) (ReplayFast.packedGroup 6 0xd628eec39525e1476e014802d23b305c42ca48b38e720dfa449c0f50f230254959463d873a0dfa2bec6bf0e4d15c63a295c0889b3f4492b84e7249d106e36d92b309b10cfe37a8644857b155c09d4133a6ea23242b8411d8da2188205cc4d10171001e0039093021615f2003c0070106021c6ff81330a72047409f8143028a40748e691df057a22ca08ec133000e021c29c8083067e477c459878b083647340998539000e021c041833f23be22cc3be811d020637fc226824f232618f497b901d066a55da31ec1330a72001c0438083067e477c3a888b2889b106c093844d022a0e02226c007026614e40438083067e477c4598751024e37fc97b8329022d106e0998539000e021c041833f23be1e84459433f826614e40038087005a150423791da826704cc31e833f22690dd636b929a867f17cca3d80068267477419f814523be04fc80e8143239a18f489a806706ea04348728103026606d420d4375800e09848f28259232601fc0128821108a14a48ec860b2d6e113219fc047023a040c0168791203a043408790e506ea0cfc449812d104a20a411388bd23b2478429491df0b9e15b2449c00700fe009444951e3853a1ae23c8c035008e001c08e810323c60cfc3c893751042122c40a91e504b609848e69193066a046a8f1c8250f23040c097463d8f224394086863c912b0784110479b899602da113c03909064dd2003c227226a001c08690e50f2305e48f04615892602221bac479091611f48f291db1bfe120c24491d90c2a477a113c007003e056c113968506ea3b8230ac5272ad61d021bac10d21ca060c8f042278102001c0ad822703b90af63c8879b25ed089e11385f123bd089e23c8081044e4774003810b2126011c08690e5023a040c012802d028a18548ed848f23b200e444988950a720af41ba48958072042c8498145008e0474081812d104a0cfc9ba489383665af230ac007044e477430a91d90216424c2a0814508f20204023811d004a478cab78ee108a602da30ac10b2126150423c8081004a10ec449890f0c2a1192449c0390216424c0a28047023a2252113c00702b6042c849801f002e089c07e96c323be02248ec814508f2127c24891e523b6150421d91e3111e224a8f1c0070216424c08195389127001c01584490c12182c8c981210431001e2be80068f2f17a40ee43a3892211ba15ec46f09220cfc8ee40c1912201aa003d093008e03048f2800723be1234449901d006a047408191e323b615041d191350f2e476415e80d7280d1e5e00391df01824794246901d0f2e464c305962e857b407401292bb23ba0af4970c4d1016d4aee06091e5000e477c449901d25c2021495d52e1891a047497051e3a12600948f180810922123c8ee91d92d6e0cfc00391df203a011c06091e5091a224c01a811d00564dd43fc8819108a55e4226832f0c12182c10c9192a5c3011c01a92e129c244d2970c0e925c153860238035067e4bf42e081dc867f039419f51e3a03a0e8c8f19134a5c3175497e51e3a3c614e484992bba3c203048f2800723be1234449901d0206007c0ca8ee12d0a05848e6878129c1478e016846ea3771e042b7463d874640722c2c0f301a103263ca878b2b05001e80e863d112603048f2811d003e005c0b1822723ba122c2be9093008e16148ed800723c617948dd968501123b8406b80ef2ade3e4440484e7011a03240df842323ad46ee0b19502800f16148ed857d2126011c06091e5044e477424581631126407401a811d0a8a1394003849923b210ec232890f112b1fb4ab7833f81be0cfa003c4e50a8a011c08e801f002e5a140448ee101ae03bcab780071f2220240e0968a8b0b15f484980470182479411391dd0916058c449901d023a007c00b802d1bfe124cb4280891dc2035c077956f1f222024046817b21ca04542c291e3038213a406445858926058c2a585e50b0a11ca2bec57d2039089e24e8226912740740a491cd028e5aea409c33507251e3e28a84588cef0cd4b3840c1a03a030431ed1350747062c8f04375a6ea209409540c1a03a0dd41d19093018218f415ecee1032a4782159c2b30d560af231ec13f232604740818025003e5a1407a92b302c60584490828323be473419a811b1026206440f883f2a1646ec96e86410cee476a1d1c01f022243940b9817b226a3b840aa968486eb020423c8495093e128424d91db23ba477c8ec814b06ea0e8c84943758942477c24d91d9092a476c21d849f23ba11e404080250a820dd448796b30c2b139cb5e43a3806a0474012811121ca05ec770952d016e3e4425883a28183407406090930afb0444872817f23c10e8e06f9694867f5aac77040c1a03a37fc30a91db0f1e4764060848523be120c8ee8495044e44d419f8dff030e3b8400b92bb092a00ac016846f08e215f431c95470a32085c14e84ca867f120c8ee80f9030e3b82113c16301fa5a6a060cdff0c2a476c3c791d9092a40740608609044e182424a813f020600b419f844d111e207c2378539025d0cfe01284b1016e3b8426091e0844f04fc0238035023a040c00f80d70fda01ac40f888b089a0cfc1139134867f01f4b4280fd1dc212ec8ee4227830e3b84b56812a818318548ed8495203a04fc0238127006a0474081802b04320cbc19195791026206440f880126ea035c19f92e10c52))) (q (ReplayFast.packedGroup 6 0x5efe0f382b6af7b1b4cbddc4a909b9045e09c8116af731de41be57b78cde3712a60c5fb298121b6436892ea7d31dec9f457b58d661d02099c48d02655ece36b84dc96e70c843a041f1804e0c9c0f8822f03d21abcb96423184622dca3a9c76f0ea60e5c3d257b182760dfabd7c48b0ff95eb60bd8eccab6705b4ad957ab8ed61912bd4c4a511e95e9e4248224a78b1b2c37993c4af4b193c6e257a380a2014c32657a18d6e0adabcfc69b13a9212e110884b104927264e487fcaf3b05a4985579b83ce08dabccc6e10cb21d7c317488d8ee6156234dc6d90c45141e28380e10e161a6c2634447916e223422357978cb21d7c3c257958dae188a26ac32509a94d562069354864709cc191579389fa130abc8d55302e152ee3a994baaf1f5b0c390578d8bf61bac47a578b8dd64c1abc4c6e52efd5e1e11a837cae473714b919266af0b0d8c1755783810a020c34857818d7a19843834885910a209abbfc4fd0e0d5df60b990f4aef7087c1c3837c8027210400957798df61dc43235777807e00ec15957758dfe10449315773805200b40b85771835e3e4a95fc6d3257d5dbe415819c852702b43678292aedb40dc77c818722b15dae89f90c9036e41d2bb4c6cf11e95d9e7b590790382456abb2c193032a4562bb1cf77210a07048c45761aeba42acbafc1af1e715d760d581a71f595d6ebab81932eb33f5480581c11e395d5e7678e6f03823a72baac17d21955d4e139831f07d20f2aba8c19f21394d963729364a6d306bc79a5341a54e4da41e544d5881a0f343589340899b133426a86b8ae9f238c385574da1ea452c0ba8eeeae97025c05b42bb861e025415d574981ee02f2ba0c6a50d5e135ab9fc4430cfd4f66b9f974103164f62ba3c6e70e115d167d59159034e42a2ba1c40b25094f66ba0817f21914f4e9ec93d30316063c74557419fce05e47fd573fa27a408c0b990eaae7b014c2368030ae77094c11b573981f21e42b9bc15902755cd611a957ca9bb1de4a6e57338cb2345ab98c0a3012a1372b97c3bd0b295cb6173934f05dd575eaeb868f25455cae11b837aae531b0c149531ba636188493b8626a6d74a9c9b557278c4e575c10a5725812a02eab91c261092a1a425fac73517e951561389454ae434e9c471860f05121c22b8fc2352e220e141be802d02ae04eab8ec2350ef237141be864f070e1e125b9c6fd05ce2dcc32352f584f24bd20f8c277045e07c2b8dc6c50e92183ab8cc4af00615c5e256858e90b312a442c571584e60ad23fbc6fd1b8a08d432787f6adff248c34e96feae2709bc36a86b8ae23499c6e2970f892a11ba927c6f10b6a031492787bcae1b009c138830e9da702b41ee8ed2a7c30f7c13282f324e64f84b85c855125d5c26a2087b6ae0f1c9c45394c8a8e70c6c1e99472ae0b0c6c1e88bceabd70544af545478e9e151ab69c25f2da55bb61229674ad2b11ecb4a54c58c065312a12c767284949a62cd9268add70544b755671828259c22dbc0910b6d26ee98b89ba8ae31d742b84d7b8d4e35eaac0c10b2b014a8637792a0aabb1284aae54378eaa50da8a6c6a722995b860a296ecadb31234b6c56bd892e5af29c3c04f270d566e1ca959aacfb038cb3e54b58c0252d2b65c2552d95476e25691daacaf08ecb2b55f1807657c2ac2c2452b09520e2d59482ad8f096cb6356dd892a5b82b53c25b2db955b624f956caa7b096ca9e568d82a65a9a9e8c25b27a15a1e24d968caa1708eca85467f8d7a19fab00c1592c0144b61cb912c923b1bac48e550984ae5422a8ec0df2a39546e075951aa92f1afca4b544f8e9e513aa58c6bf296150263aa9408922b1d8c48a4901827e240247fc76311fd0b6612882d891d31dbc47448e1807a2382b1dc0dd05fe58ec42e555f81265a1aa35c7712abd1d5e3ab946aa5f3123c97c52e3807e4b8a191c40d10590c861918320ae070c14a5c5701910624bc3d556ffa55e0eb2b7ec6930d3254a2acec31d072a5672b7dc0c50de60fdc2da87bd12724c3c45782d70d4213da9a5d267046a1fd212ec25d26955be612b8214adef097c34856f5891203ac3f656f381f202f2312c7550c495bc642288f2ad8f126cb6356ef8a5a1d02b76c541021204bab75c78107215ba63bb864aadcf011c0a287fca9470854a518216adcb078410056e38e9e1882007c00f0195569e02895a6adc3190423856df81e64feab6ec61b04315b6e36a8720adb305443c08572adaf03dc3c856d581e2506ab69c71d2ab20dd434856d18e06146ab66c17b1d3d5b26a178686ad871a9435882b4ad7b010407c84d10112008c22c483590c620d2b5dc76d0ac102e607c80b88d3f097c34f56b78146028435c56b381fa1482970c0f925c10c861908030ad5b03cc28c56ab8da61ae2a3cd4b30a6614c4a3c855ead17165cb40c16d00614e1e0aa9386a3d703c48f544c3894a130ab3fcf210e15566e18e959aac5f124423855458a6214bc3ac92c885db0204aa242e585da1ac41724c038dfe1bec60155c38bf61b8498346718ce23712abbc26f0606579c15c493d927a1eeaab5c40506fd559637f840904f210dc17555499fa215047e3554787ee03147925539812a4d1c04b441b8836135aa70c77b0abd501e49593a70c2118f619283ff0c79493e92781c8a57703bc9fd529b82aa53642ca524f906224ea8f2c7350e7a) (q (ReplayFast.packedGroup 6 0x639463586d3095249e4501984123b630ac642859d163a073c5098a150faa16fc5f38c9722b2373c7bb83e3018a63745c74c97a8f64d4cae7808908e2056c0b181552966157a5f3c3cf085e1f5464c86ef31ca31ac36984a924f2280cc2085a1185632142ce8b1d039e373c7bb87db018a325c5f3875d2fb24d245c758e59856321458e8c770b5654ce6158c8509f61b2c58e87f32a662352c71c10d31c3026c0b8580b8eda1e92646c311301530ae3ef8c950d7e1f7464b87450fae3264c709833126a4d9c3d3893711a224e49d386e30ae21d741f08c2b0eb2167c635987729363232c70c7d719322c742da8c76b1bf16d49a856b1893e5ac2c6ed71317cd636e2d298d98eca4dbac6bc76f0f49635628086bf0bae10943d358d38eba1ed2c68c64f29a118863aa8620aa67166445293670986216ca45945d088654cac67d3f3191954ce5c78c8d0eae30aa424c8af09ed208e41188492a65633604680c6b1970a9cb6b58c985425782c63c49900820134078825cb18b16442fa946d82b64b22083c14b020e51b2c61cebf032a3ff25d8d58f176121f6254887cab8b280c30095c5286d6306012807d024962fe3888096867352541ef81fd067224a2c5ed71b27425172c5dd64300064bf2c03c6c9300d5fa639f97e8b1735fb4b885765830e5d92b75c24d2dd516de0dd85b69fdb008c7f65437a93650dabe5c6d12f95511e1f5944690fb4f0443e57f7880a5fdac02c7633009534636494d0aaf70124abd5679806e59e2c36c30330d962de03f869091cb1b24a6881fd11c962d633793f2ae7f4e9cb9f5057a0ae462480581951d9d62ce35788f8b163127428c57c58ee25f12c57c5bb1405628604298a08a0f039c28358ad8c061bd439080970622577ac55c0c50b563de2344c6890bad4bfe2d592feb15301f428c4cc599c63314c53c5ab28696296471989eb1471af4a48c6612b565244c4f58a180fa146ac4fc6e50a021c1ac4ed165034e3ed2c4dc26907594d963609364af031b942809780b1334e843d35897860a5b6ac4ac64f09f25b6ac49c43d08b162463aa95e483df14040f7588f8a021c2ac46c5050d821c2ac35c5a130d5622e3718706ab1b563417c52c18c061bf49605889831a176abe5c6f52f95621e3aa93f308ae193ca21852eb10b059421c5643828a590ac37c7590a5e14cc229986eb10706247f045818a6614dc2c08458b103079cb5357a98d965ea2c3fc16924f161f6378826911e961ee13386c311e961e60e785050b36176ac3bc67f2b56110c2b1852eb0eb61d40cc81911d8561d68b3818d1e0156ae3a395aa994b14042828ca49867141461958738b524d42b90c7472e4161c624c85368027004c100586f82460222c36c26f056961ae2b385d6b0d309bc37c830505cd4aae05686cf2555619e2ae877725f151b6a36811ab0cb196448e527d8b5249f2c31c5a90a02175a152c7770dfa191a14bc297054a1ae2c30c4af016d192637a8648b0bf1b8c3778b3cb0bb40040c8902ea90f0bcca43585b818a16d47dc429384ca0bcc1495859adfa5c22c2bc26930a161560b59432a94b180ca5258538dea1ddc3378644b0a30eb445387aeae431984b90433990d20ce243ec6d310f9613e5c5927318516136b9e864c92631bfc498584b8d7e1e9ac24c07d062d611e0b081dcb08b03147d3583b808200ec26f54f1a9e224a2a23c303307509de2528707288e13ba118c2770461610e2de946ab08354b4b6f84dcb07f127c28c583d84d2608ac1dc26f138560e62de888cb06f099cbb4c4a52ed160d632c862cb0671d749b756c1812a5b02c18c31b067921ae0fe94d110d60cf2c17c3f70f6d54a61f986f104d254a2c16d6b702e14a4e0b583f525261edac15d2e306f560a618e839506f9609eada86af26395deebbd9796b04b06bc7d358238de6129498358218d620ae2c0fc6f10ae1607636892a2b0371b5415b5819aa62605e2568596b02b1bbcc09c6cd0ae1604618182b6ae335c5cb8c858eb01f1bbc2da87b4b01b194c48a580b8daa0ae2c04c303057254b4a5b57eb86221b5498c826f2fd55e2e2fd978ab00f194ca6858058dd218d2492c3d904ce1b34492580385e603141685801ae86576411b57ff926604441cc837eaf63020c1cc97b0affb09a41d94cff8cc233faaf4c2492bd15fee254931caff30acc36c8218a5130f5494457f784de0c0cb9a57f58d7a23d2bf9c3f12e0d5fc607780d0afdf52c43d357e98e6e18049718356986f5fa461b57ed8b7a5dd2a98c3272a615faea9682b8afd3312427e8c3c813302ecb9280990b2956ce3b985bd263a164435984af2f210d0e1a18740a9cb16f42cb5357864a4d5ca7287752b655f9e0b99034afcb1bfcadac7732b695f8e37b92629a0334043298d06afc344dc84a81a71f255f7e37887b6afbb1de49d655fd849e08da668ccd10b6657f2668ccd116855c063789700afb71b8c35f9708afb31be496057018dde2ffa944d701251153fea7f87b6a6c31be49b057d7811a036405757138df25c4abeac6ff26c15f4e0b7816d266d5f46b5b9790af9f1bfc96043a782d60e9abe6c3bf0d715f2e337872090fb01ec020803b00ea59b443e57c99f6e42c40d39166a3e7174c8f9574f8a021b94ba757c783263aa2be2c6fb0c895f0e2d09774af8309bca5b972d2a5a5efa9a6d34d2e59) (ReplayFast.packedGroup 6 0xc0c300893113fe54b4c0482b707d60d7ac01cb552ffa2a3c64483db02d65fcc99d8c4b110624bcc9c57fd9a221afc686c7d51a192dce3ac86b3095e2dcabdad7b50b2d5fd69a385910b2a12b425785bf2a6264c243cc2f326c91cc62fc97f48bef17e436285f7278d1cbe43c83b28d2b1cbc392872b0e621a5299dc26931f54a4630186010d19344694886cb19761b1468186cd176e246c62586010f92343468897d9182934465478c8907aa0c6c94886c51a061b2c65d87c91a1a3444a948763316a3422948ca8f19120f6c6888a8f1912600c68892910dde3372948cd11151e3224454826904ce30545db9291124649bc99d97f71a114a465478c8904ce2edc39397fd189522a6454992d0e524a42c96c7b70e4622a2bfeca8f19120f6cc9c4881951e32241ed8881176e5ff4686892d151e32249e3857d1a06567462554b5a86e32ea440d93d151e32244408267075a64b4bfe8d0d0d7e24b43ba93c70f5252d4681593d951e32241ed97fd327a1ca449687a8b27b2a3c644831b1896343436186bd176e5674681593b8d7e1ea2ac4c31b2b1164e69e387ad1a06167c48d8cbab25b600c68857fd927622045478c890faa3444bfe8c1507e65f7c39683db31355ff6bfe8bb70faa344449d8a8f19125fdc684933b30070fd45aa57fd8faa344449d8881125a2a3c64482670d9a0f643d493c70e52340c1d997b702d234249be85a10b215dbe3268647087e5c3aa5ac74b296a312ab94c1692ff953a635f97069e4709bc4ff4a8f951e3c8c94f544184b6085a8d7c32b04fa0f32791c3ff07ca312cacf8bb724e6248c937892b10a60f3c5479803235e3054216842f1e4634343ea94411a213c8e13282f32e523c8c8735441951e600cc9685a1254f4a9c99a51af951e4c2a791c175226d2a3e1ff8a8e9ddb3f6c0d38f22951f53a4c228a8f2586312ca2098032b3e2edc77683751a0607f48d7818b20293bb6a749845151e4b0ca2081cd3006567cc9d4a8fab3e2edca74984518960f740b49803151e32ecb9280ad0b3e50a47768ed5125a0cd4bb74a8fa9d26114625874b2b3e2edc36683dd151d61161928759072a0f941ab54e9a8820734acf94e9072a51441f2827d327210e412b9844a9d351040e683253006567ca7492c3073208743aa95c532775c949e954e9ab3e5784a2081cd064a05b4c01837d06f6578c979807d0f224f4aa20d4412b3e2edc1f198032e8653a2c22c3250eb20e54ae2821706ad5106a2098448337066ca4a584582d2567c5db8cbb015a64e41e783e51896167cc225939ab3e2edc65d80ad2e4a600c1f18ef0a8830f94625874b2b3e2edc36683cf151f2a3c688980314061684a205845833650a2a74cc1516aa3374a0998449523167c65d4a8f8faa2d54c01959f176e3434c9c8c1507c62a3c6258cdd282653a406283bf1f4d2a3e5488a8f0eb20f949ab5939a91a3434625827929d23372c9bcfa722a2069c8525935a126069c7c859339f3a069c84d59318eea1d02c97c4510a6d5106a20992da6a23372c95c6eb0395600e1f7980318961d6418f945107ca523460a8b5507ee34443ba839527d24774b469470b007567c5db86cd07de0f7c3a58b55300634441fb8c1504f2337437785b532560c2cb9a8d090ec65702c95c74b07be1b3468692732b8224ac3b188e30fee3422c01ccdd0faa64ac1f78d0d29d3567c5db8325105a49cc3728b5512564c3c477992d043e600c60a97e5046a33bca748d08b0071b941329802b25b1dd4214837cb2572d54acf8bb707be0fbc131827928b6305437980c5064a1dd43ea8d0d05e649cc495930f05a2087c1be842908663e42c94c5a12b8150a62cf86cb285127fe37f89feadff025401856fdadfa6164b7f87a8b24f0fbcbf28cef0dfe1f549318d0d0b42337425286e509fa13bc22d846324ce3422c92c759007e00f41ad59238b9a48aac90c40723b9647e7ba81bf21056476329891cb2374e9cb8d528787b24a1c45393c6920717e4c1e89032efd50863b084630dd65082c2ac3db30a94c8e3b09322aeff1b94bbf57038daa5c0aaccc26502d60f5cc7d45138952566426f85130f21646603f80ceb22f05ac1d955b78ebe56dac8ac6d30a225662c89c6b709ad64462ce990d0fe5643e20395b4b21b1094a2e544b839e512ac85c65311fd50863299420b20f641c1c5582f8de260babbfc6612efd642614a80e30521641e33482452e3559d6b3a8826b20b2c54a468aeeadf7087cb7d44198e6a1062431c87510c60be2c81c4d30db6135ac80c75d30665434ad556fb88b65beac7fc5ad299d63f63f487bab1f70fc41d858f987e61eeac7bd1e11f560b1c8e258f58946165a143c7bb0f721a7414358f39272533a41fc83f10e950ce1ed816b2e121cb4a1958f18ca22d8ac77d48d193563b637187bab1d7194448e53c58b3e4f12c74c41d2411639e2d585010fe5639637c92beb1bb101ca3558cf8e721cd4bc355cf80960124c02553391de18b264cc40328a21ac43e54c9787ca0f1a64ac6d326c1321610f982898ef1be4185872098d71d7c35f86592b7530ae35f979911721e9a604c48b2ced2f9e37286e718112e3e04d93f8963b1b8c2d987650f6928562498472942731dc6158c851426325435f859d163a073c2d585012a66176c63588d911aa238c9b3989f28ba193cc674a1398ee))))) (q (q (q (ReplayFast.packedGroup 6 0x180468d86031a421df4329868707b638fab4fc6011a36180c69086b50d4e0e741ca8687064657ec62f86531bd6374c0fe8427086256ce15a8bc8ab4335b472282c91c1956661998335235553c624e851ea69718049a554e5893e4a42a5ad27909521b4c26b84df0a2a1e429f1cc6118aa194c62d53938df24f8a9a5c7552a094c7e892913d05163b3297fd01d031644d295ad4f10f5d4a36a98928c8d0b1b2c3a286592b5e4fd2341c6830d0a022294dc171004e5c62929d25b1fa6139c9294c6b8e8a31aa927c77b1a051dce3b98d02a1e7129495050e98ebe4ad27cdc6ef31a53c8e49a93671b6b1674a2e4d258d8a4df432898a51271347e37d87712f4534660d3917709ce45f2674c4e71e8919ce33997aa99970f84c9d4c9787c2522c436c86d0679305601f969e978f046c008820284171b64105970c96ab2f1c5aa85a1182a332c6748c970b6a1dec681858f2e2e29645b984189a07013c0298560992f26144c48ccb178e1684192877b192e5414be997b4992f2d545e385a11996325c6744cf9ab3e2b8a674cc1519d22d4c2d48b3c99d330542d685b519b5332e5e38b55182a326e64d85b30b5e2cf264dcb490b6a334a60acc1518bb2da462e8cfa982b2da460a8d0f0b5633aa60ac5a1182a325e3ac8418982b2b1456485a107fe5414be9936a883316442c78575182a14cc2988755083131762d88cea983f02b46664bc796aa2f1c64e4c158aea563caf192c9318a156c03e92ec883315d4acb958f0786021424792c9083214ca5e3cc790b6a2c7a5aac40716a92d9e2e4916296ab609c2d08b5516ce2f1c2d8931f19d92f1e5aa8b670b424c7c5a94b678b56168c5a44b5596aa2cf42d38cd296ab336c2d0931e95830fdc9274abf816e02f436a80968c2b014c30a47e58d6e1aacc1d47c5863e325a191c7e516ce073c191892718290c8e5b38927199612a43e28c9b16aa33e468184030b7a33a455f8c1f282603147bb929b064a1dd4191837f084e3eaa55fcd030f8a326c2018abf158233e45aa816f02da4cdc4938ccb09521bfca4682792faa5f3cb968c5d0dae2f1c9718d1903fa449495d95649a071f942e087e099f316743f24b5596aa249e5b387e5039e249c5e380ad0fca166c25885c119d2145c27d8f0d29f245f2644d20f1e02064c81f492799121f163e28d250fca306c5b347c596ce05ac3e248f1a9ca1abcada47c58fca23c460f89270f8a1f1c5b3941319d20fc4062859d1f6d1f163f28ce90f8a33e42d18d028f8b249c478990f0f8a33a460f87e516ce504c1f892fe9a13101c93149279a1223c460f87e50b8216f43e38b6719d20fc40628f5327d6034c88180ef05da433c2ea910491e31f942e082bf124e23c45e38b6719d20f5c6da8d1f24f2145a6dac7e509f62d5268fc7e521f210b4217842921d2435487980e703a2343612493929a131f942e08ce91a12165c2548d0c91e3249c47887e50b8233a46848db52f9e3436665851709f64452684c7e50b562d9a478cce90b7a33e43e385a104de249c7918931043e02fc47897f71a3d23c63f286eb082223c47cd93db16ab49e46654927aeea1f1c3df85bd0fca2d545e3826707b21b345e88cf919d224ac49188ef255e0ecc18c89272e3e087c2088d1e96ab16343e3826f12622d5436d98409a0733a43f285c11406332c28b84fb0b36496a677c325046a4c2ca6e934b06fa0b560ab94d8801f01ac3fe88911016003c23342cd85aa1a7416647e58fca072a66ec3d904ce0fcc4ffc6f111511f963eb8d2513fe2d9c2d087e5193632ee1fa816b0fdd1f96acf8ac1157e2f1c1f18cbb0e921d2c68c8c5d2936332c2cf8cdd07ca1f9266ecbc7199602b4b9283e51df132ee5e383e30d9a1f5c69289ff19d21bbc2dc8cf90eca64a2644d59f1935312e1ef95c093ff1f5c5b385911a4a312c6448c5d197627fc49a93672852305265dc3ef07ee0fd460f8c9b04f25d0cacf842d178e5cd49398d1f2b42248a644cc4b19120fdc1fa98ef183d32263ac81692e2e2b0455f89ff126a4d9c3f78c9b02de05b498883e5063e00c4a28841d06ae08241068bc71a320f8c9e34c4b8b6a33a260aca0319950c8e1e783db07c6326c1918bc696ab026c06880f301de01f4a098b6719d2332c5aa83ef0fae072c27d85992fca305244ec89d08d13056a6c90bf035245f25aac0f316aa2ede3eb81ca96ab332c27d8599081248b2548c1871de12a3e0d08fb893ff4d4467447bd892211ca396c31b0e966142323c7650b661ef20e5ca8f19120f6c68881cb176e1b343238c1516aa05acacc83f12fe6220c9438c4b125e340c3ac87ad0b3e56cca5a4647951e32240e58bb704ce1b345aa888111de05ac396864691030f6c43f892b322e1ca43d4472d83962edc3668a8f1912099c68883db07de1f1c39683b08c8f344437f864724c51cb6441892f14062a443d646479a225f946778a8f1912072c5db82670f7e337439686471a1217ec375891d2ed2193c65d93f31a06194468646479a225f9437f8a8f0c8e193424a91db08dd1cb610f8411046a3422208c7673255072e6888a8f19120f6c4408f9b2ffa27fc65d859f0f5a24ac49188ef255e600c60a8b5502d6649c1d883af2fda104434e872d1e4633bc10f823519ba072c68449ff9a2227fc37f9803182927fe36d8d1130063054be7826f0812) (q (ReplayFast.packedGroup 6 0xc4c185931703b5089e19d81d30fbe339c2b1864f0d4e074c356872109f21ffc32986570caa2b2c5678d110b3a517470e8e09125a236c11385de8fff13e435986031a16362ca2e892d11b61ffc2eb4ce783a6193c35386ad0fbe1c8430086052846125c22c84d119ce194cb1c8d8b8c0616746854ce78c06348c5658acf1a22195c32a859d1c3a351c7308e0902a2038c980478f8c0254ac96b835e867710cc19d8ce30d4e1ad430086030c0e0e641ca842904324f8c15a878f07be4eda3c7cbcb0ca62f121d2c04107490cee0e987db06750e963008605092e1e3c1d2433b8866180c3008d171a3a1d7c3a2864f0d4e074c3568721070e1ad4303873707320e541cd842904324f8c25382b519262f041ea831b24e637746ff8929051621a44688d3b06761e1cb5e81190ac614d2671c7db03a5239639d873f0c06181c1bf82d92a552306b198db8844f0534073930083b710841be41d383b6564c4608ce31592339c0e987dd0f3a089caf194bb2845089e70d864f0e7e1cdc9d18d8b2c3a313419a8de483a7338c460879d03a6339cac98ce311ca57bc32788c10efa076c70d85c103ba37343a486bf0c0616740e7945d16ca24ac37093a711c63e3c30682490b82180c0ee8dcd03aa073c0eb8391132e2d9443a86e1044e1c1a673cce311ca57bc46081db0c02339c6828b5f03ba073c3ce8dcc99cf1f744604ce383a623043ee81db0d7e180467395f71a0a16743d6892d11b62d7c0e785df0a02338a673c1d32b2623046db87dd03b6180c3288d0b0b3a517449688db16ca180c0e785df0a02339a6dbd38b0e761cfcad98dd3285a38fc20b837f1b6e363c01e95f49b6f181c3028173030e36dc6a58095022200ec01855b38e6e4c149c5873b0d6a1cfc21784370846129c71f837d07c60f6cbb48b949183564c9c581db03a61804301868711821f8473287370be2374c47695f4ab27074c3008603073a1a1c46084351ba610a471f942d832239a20edc6010c06158cad981db073a0e5434386b3285a363c9618594a85b1cdc08c853283b7076ca1685630e6e14cc39d873f0c021814af1837f2a56101498b80870106564c22c560bb13218320edd42d0ac6076ca5dd38b0e761cfc39b93052bde23949bc825b04aa0b34a5d41db8ac61cdc96b8533024650b42b195b30fc2180c30086872716010439d873f0e6e582c1ab95f51ba6076c2f584232d1a0df42ac824f091e0222b05c42f2bea374a96bc3950e761ad439f86a70c06181c1bf952b080a105cbf492d7046d57de35a8601079e0f6c2538c9295931cec39f837f2a56101456455b383a61cdc3279305118150b62b194238e6e14ba9f6c41706fd4e4607680889c2b59147344ac984aa4c5a472c6010c06020403f868a9183180c46086610ca2348a460c6010c065ccc68e486b8c02181c1508257042d18c66e9965d1b79183e0fe8bc88b0f379c3058e4a8a93126429941d38c02346c3018d210d6a1a9c303860f03a6129c64e85490b0e21ac1cc83950c620864ad9486b8c02346c5618ac70c0634841ed8e111b8637fc71f824d029a039c32986552601161e43584210b0d21ae35a81d3094e32743008d1b0c06348439f86070e6e0c1c1818217179218c41ab97aa8b0f1ad40e984a7193a180468d86031a421cec39f86070b0e2f2431886edabee0df2318c387073a0e541918c5f0e8e194c1e8831b11c9161e2a486b503a6129c64e86011a36180c690873b0e7e0c3498b837d30520e7462f832307aa194c71f45498d6a074c2538c9d0c1e1cec39f86010c061a1c1ce886b0a920df421c825506064c5a2a4c6030c021a1c0e9839d1a361ad42538c9d10d61b1432786a7080a30845b4826908420ad40f9971b274e22020e9c4170c0618040e98687073a1df43078ac3158e1cec39f837d04aa1e7421687dd0d16343c23c849f16d2073c6e68dbd1b7e372c0a883fb84924fb20e9c60f0c02346c56286031a42074c1ce83950646194cb0541d387f6074c20b8b690c1e180468d8ac9158a180c690873b0e7e0dfc2c383230ca6374c1848e4487f7183c3008d1b15922b143018d210e761cfc39b87a50646194c6e9841706fe39145b48309835a068c6b68db705a30444b2f41d395922b143018d210e761ab439f86070c0a158c0e982d1043e4c5c202837f024e05640448309285a00c409c8b6919d633ec2d887670822118c460854885a31cec39f82cd882e0df20e9c3cf082e08e42b1860f0c02346c5618ac70c06348439d873f0c0a0dfc1be821f0456093c1288c210dda508c19187dd1a1e1b143a493c712564e9c98788ef0c62195416681d31c2a11642bc968924f10b363008d1b0e7e1cdc6dc860b1b8e14a41ad95f918bd074e0a693010722074c06d80e710de0b34168880304d20fea318ce211ba638343068631029a039c9c854238ebe1d1c32994230c5d183e217860ea88303bc175460f839a5a7c3008d1b0d6a1cfc39b84a72e1a327419197fd0c9e21ac362874928820d5c0f9860f113224a41ed93c6a8831ad4353961d086e0ad2435c64f0c02346c3038bc928821b24a5d8c5f0e9a35dc18d83d1023221aabfec1cd2d3e5c3419186b5094e32743008d1b15921cec39f87370f4a108c21b837d2ed22f2497197e92f570f646ee81fd18bd5da60b186b50d4e0ae496b85872d095c3635a84a7193a) (ReplayFast.packedGroup 6 0x13c029855e9b070134a4f41db8e3e556208cc1191b061acc0ed8e4b0b2a384469fc1191b0606440c78e271a7e5a449c595f29ac303d40ee41db8232360c7248e130d661a9c39b8e4b0b2a135c297810d19c657c4b0c8d6103b6391c273859d19454c5ea75963ea5af0b24b1d52b582be4a1e24e858a9f1f0fac62d4e458c02180cb1b4e3f82164cda719c10b2cf5388619795e29c371c643434e138d66163a708cdc71c1b056c9ee4ce3809a338a3dec6030c0a1ef2703c6ad0d6a4c5c70384052881381e39d873f03ba0554ab54dff8556086a6f5c6070c0a00ecb7f4de584a20b6c98b487390e619de0a486769bbf0b74a0d41198232376639b85369b6f21bc1c54d8b812602d26c0c0db01ce3562692c25529c9345e3298651064534462d48d2499eb013402882ee99cf1c24790993a99c700f43038605013604340184cc582f205cc95a4c9387c20f6c6184c5babe601b43c84bc5978a39325d8cbb11b91315662a848d0916395a62ad5131cc92f1672f862b1be92ec66dd862b1ba52e8e3628749280e5172460c8c11ba5183e68d860f18bd2e561f183db17292b2642a82948c870d3c95942278942089a1acc359030e05d46b8422784be4a420edcd3f097a39220e9c1db044e09840e986b50c02180c1ce83950d1a5394afd84a10852190c2538ac92bf610a46ee86430c021f7c21a8dc32c9e341462681fd1771089e0ed82270d6a2e8c1ca84291c7e129c5644ba383b6074c35a86a7072a0c4421495fb05692b2656493968c871ad4353864295930f7c1ec8c30955b1804301826109361a322b5d3bb136d11966978dbd051636e21a4c21706920ae220fc219056d0ec612a823686b34efc6ba430989424a42166c08100fe4a420edc1d303b60b3439d873f08ca107c1be42cd83b6108c0ed82cd044e074c39d86b50e7e180435386030e6e0dfc1be81550fb61f7c2178357056a578c6bb8b8707c638fc12a95030d19076e166822703a61cec35a873f0c06181c0ed83b1050615ac184832f07da0ffc99a837f06fa578cb08871904aa0d6411b808127f64e4a2b5c73b0e7e104c232837c86130ec40ed82cd044e1cfc2b59925082e0c223c7ce091bce0a2c6a346559bf619546ec4309a716074c39d873f0e6e0dfc1be84650fb60c2412a92910936331232ac28b1a6d18ce12282491bad0c261418e211c1a37ac6e98e45029a4b1c145830910de352c401955f2b420ff22b5c3b10506076c9c5822703a61cec35686b50e7e281c1f683ff266a0dfc1be8111266e026c23282eb17b64c5c12a95a088cb180c3038aac8763076c16682270f1e0f3c39f86010e6e0ec45e08b870d8a1d24c22835b172a11941f784050caa2de45738ac902d65a349f785390b3a167c5dc8bb1174511963018bc50c022f040e9873b0e7e0df410f87490d8a1f6c3ef93c717962ee449589290ebe4e9c47788d10f061e1430686330c5e4c8c2b58151320e10ec375886f121e11921d8c3cf03a61cec39f86010c061cdcacd959f18aa316c61886c50e920ec41bf95e30fb64f1c630892b12521d7c9d388d10f0618342b1965a8763180462a87490d8a0f3c39b83ef080a19545ed8b11159209a40b595e3076221fc9d395a50a6d1ffe18593928f1f1ffc3c74aad86260c2c11b47ff8e7e1cec1f7837d06fe0cbc166822703a61cdcaf1961104aa1f6c948849b094214d23c7c32f03b60b3411386551592578c20b8ddf1c260cd46c04655882e39121acc73b0d5a1cfc35387210fb6105cb0a929083b71cfc39d81d303b61ad42538737059a1cfc1ab86010d4e0ad421c83ef080a0d6432a8c5518622c440b592868cab180493983df1246377495781fd2e0a324a1accbc1170e2de45ca86c52e0d0b3611381d30e061cec39f86010c0e0b34a93821904360d7cb0e823905060df41c08e211c1a105c2118e3f1ba62ab40a6886110e6594c1c542cd83a618043038655059a089c6718e3f2bee4e2c39f873706b21a9c0e986ad0f1e054c71f872103e61cec30098bd0ffe4b8c1be84230322374a3ffc6b50c021a9c10782b90ffe5af4a114ce38e6e338c30196c704b64a44662c4a10a5d0b3639d873f0c020fac97182cc95971cec39b87190f491ffe24e873f0e6e0d640af87fe955b0924073830095534c5ca95422783a61f6c11347ff807e1ad435382b9041e03e4044465d89a2116232bce510ba639322efc6030c0a154c239433b8d9616643d642278676193c0e9873b0d5a1cfc30086a7044e34743a285df0e421ffc32b8563093a17b46828b5f0cba4d64b0081592ad5197628a8cc48caf193c35381d30d5a177c3908657092e508a32bc7ff0c9e1a9c0e986ad0bbe1c8430082271a3a2aac19d87df1a0a195c3c0856719ea588c9c396248caf074c32786a70d5a180439086051c0e195c9ac851508b2508a32bc6010c06345c32f865d155a2aa40e987030e761cfc09e8acb1b9a039cb16940f0cae0afc98b837c95971cec39f84232c251ffe2ef8227067618040e9864f0d4e1ab43ef807f010e1c8468e938b0ffe2b2c39b85370a321acc353962709bd2b2e0e987df010e1804359860508b213449a3858f28f65a3c96b96088fff18040e987df1a0a1674b1c46578c020ffc20b8c9307b238cc3c08e108bbf0cec2ef81d2844f0cec0e985df044d195612b8311042d177e39d873f03b7))) (q (ReplayFast.packedGroup 6 0x3934728891f00e257cc0bc8dae9b232ab430086050232126c22c84b10706047c32e961f0e76180c7238d9125221a2c48f8db11b8e57cc2af8d9b0a821f645324d9188fe012c0a780710472096caf98da7006e4bf429c85412d1a3642723caad08fe012c08f814f0c02181408c849b08b212c41c1865d2c3e05e40bb8e591c6e4e2c6f38037123e08e497e85392d1a392248fc6010c064a44345877d0e06247a556c11909360e0c08f865d2c3e1acc5568e21abe61652556ce5700e20134029960d252235a472784e70fb229321d2c49b0c02180ca0c83a5155920d641a82f89c03201c6a58d451a8e34c40a785d1048e4bf26f8c0e701c234d26dccd450ba2351a6cec14f028236726bac54125f9315e3828d5909ce3802627c04b009237c24d9ce491ca1201e01b80331a61177e074966086b33994b328e548247180c62791bb1a2e198462b411f823e046435981230b1e17ac72541238c02181404092d2823f048c08c87371aa60d6408f86310bbe201c29946318f3e2ab22efc1190246354c08f835909361cdc2ef92910f3a14ca2efcdbf1aea052430286010936116402680410d661a9c303825b1b7257e426e80930062040c08d96ed1035047e300860506b2126c22c804d00821acc35386070a5237342ef8dcb09ba122407680930062042c08f81211b264de4b0e81450472095412f8db91b7636f401b81e101d655ea2efc65d1a5e373c67181831b490d667318dd3272636e41238037009a01046e5848b06b214a46e685df1b7a18c49cb80eb136620f4b738d9302164cdc049846506d236ec710950a936703ac45b8dcf0a5237342e7850d096212f4b548d2e8bbf0d646e5804d0082181c30285df01ca34bc0498031021610cc47245dfa72636e46f28dbb03c203c41ac85291b9a338c6e98dcb0916091c01b804d0082181c30285df1a5e024c018810b1b260514abd45df9c8e36921accdd31b96122c6ba85df1a5e03941ac89b30292052c6df98c71b9926ce9c98db91bca36ec0f08dd3048e00dc9df8de51b7603c404d957a86b3372c2ef8d2f01ca35d46e9848b272636e41238037009a010435686b50d4e36f4318872108ca0adc4d9835905a2364c09f938086b30d6469745df9aea013402085df027e4e8c6c945df809a01046ba8dcb0bbe03ac6de8df905ba4e749d1c2d11b4a05fc6e7539d9bca1cec39f83848bbf5aa46e993931b72091c01b8dcb0916177c3fe88b70ff2205402686050c0e01040498031020635d42588dcf0706046cafc98c70c62167428645df8e6e012c0238dc91b26123c2ef8532a7271acc3538e631b9e4e4c6ba854909ba065caaf82ab1b854e5e6df8dd30e761cdc2b187810f4a4e5a9c9cdcf272636fc6e98e630e76180430387370a5237343d28781272e54244358d2f0332370a9cbc6ad0d4e18c43908322a727398c12c964907064e4602680410d66180435386050932059422c939109b9398e4038e62a5cb0984972538b86a25872403c529100e35d2969c4590d661a9c07e95cca377180cb208c4e9c8b39140e54e63892e1cdc29986010c0a116467192789ca7397c2738e549c1b17a4706480f909a203a725ce1f03b91c7630086030e3a4e92724ce610a82367a2a4c6010c0a1cdc2a484589c8f060c6e74e3b8d5a1a9c21b87209c3f01043008605010a020c037807d02c6387c22c412382464d1a70fd86f0e6e114c299815b2d36049232ec6010c0a125c32e4da18e921b14b054d999b42387c29e853f1b31387e72785451b39382e0aa94d88247048c7094dc7809e04446f548078c02181424b84591b9e13446e341238246046430086050e6e201c24b84590a66134469f8de99aea373c6e3c1951a5d34fe2f080fd102f058c0ee48078246046440386010c0a1cdc40b84590a661acc35385e502c6358426e48178e6e1522403c123008a046435986010d4e180c3028d751b96037c40384992c325a3c22c8dcf25a637246c984b109ba5cc40cb84e7027e04146e180b51b7a205c45b850b0e0618c462dc79d0d0d205e01a86010c0e205c3fe811b0472090c19782191b71201e09183838e6e14ca091c11900821cec30086a70c0a1cdc294810d1a7e048c70983831b9a373c6e58807266e57ccb988d2f08b2066425e849b091e370c6e98dc92d22139c6df87a50f02329a403cdcb1b9a013c0298e111b264e746e44383821a1acc30086a70c0a056c964838308b21374b988c5b02e2108ca2c438382b64b2439d873f0c06181c04393530b7253648ee8405072a57fa091c529008a18043018605092e116425884d125f2048c7318e671a9237447298033011a03640cc815b08fe38ec964969106a2387c6f48151048a1ff4403967d0856382a091c4b1008a1cec2f38e0d024637346978dcf1b9214e42af8033011a03640cc847f2bc6370c1a896911b7236fc12281510ffa01ac40388bd2cfa15bc6de87812bda374a091c0450c02181c7068dcd1a5e373c6e4808d01b2066423f8dc32d2236fc0a88dc7010601f40a981230432147c6c98db9159615041c19291119246ec6e94dc79c1a5a446df815108fe00cc96494d906a2364c6dc8541048a0e0c3fe88c9100e15bcb3e877d0f0236f4b698dd29b5b056c0ee4d3f8b42384a08cc6b30b1e391c6d694231c9604642f28d3f1b8d391e359948e9c4f124c2ef4e118e76) (q (ReplayFast.packedGroup 6 0x390c19b83ab03462bfa318c6070c0254246f195f31b12595c14196d68adf046408f85df1bca035c39d873f070a024c1d2425d81d20464303811f0c0254246f185df1bca37d40f080931072018406b95708233181c08f86012a12036c05a873b0c061cdc1c581191ada3554305854904ba35a42b782d91abe18c46e383691aa21e946ad81a30f022d72318cd5f1ad2358c39d86011a9e157c2a081a9168915be06d811904ba15246b180b5023e0e2c6b686070c0254246aa860b1aae18ac2198d691ada1cec30086030e6e1e946ad87811a29097606d81190a92358c05a811f071635b430386012a123554305803b01ae180c24e86310ade355c3158a9f04b918c624e80b501b604642a48d630876047c1c58d6d0c0e1804a848d550c1600ec03180d7009e056404482511aae18ac2b98897089115ce0f080612ce515be028825d84ba23922a4c6030c0a58ba1d2c2dd019d0e2e24f871c85fb212c095411f9be2360408cc04d01db02d422186b30e6e388429b40b58232047c2b780b51be2197417e40b5823e046405a852901da34a21a4c2390496093412383491bf503b60768dc7074903b608c865d0a92047c0768147006a15bc05a857310320e2c72c8e091b3e17340238e672c32195c23e93750496092473486311c390e2e08c865d0ae6206c43b88190a92047c07681470ade02d42e985c71c0a366c72e80472c32195c3198e190492197c1c54633823e03b40a38035023218c472f88750c65197e19786010c0e0ccc19a8e2f1bfe378a2b9c0ed023e062c2a4811f01da051c01a856f016a39647048d9f0b9a011c0828e670236073cb0c832f0cae11f42b99375104a33222b9c6010c0e08e412182191bcd152608f8119016a14a432f8807106e201c17e86a7023202d429485490d66137408f80ed028e00d42b784b1074a15cc0c58dc70916382470a8d9f04961434023937690eb15bc05a81190d5a1ad43018607047237b49c89785046d20de076811f031639a2403c0b50c02180c62d82fd023e03b40a38035023202d424c85290c02180c381879d0d1a08e412a92f9189e201c3fe883708fa15ca41bc0ed106e047a403c2fd023e03b408c80b50a52152425888b7100e143423e883783163942403c11f023202d4294857285fb15bc08f80e901ce3812076c1190c064be408f8119016a14a435385490d66361440384dd074a371c6b78141012a12c42b78d7901ce362423e8d8d0ba621d428688a3106e22ec43281d9034e353407680cf2abe0afc14182fc90eb15bc08c80b50a5235e430086030e061c1462d8d8e900f047c08c80b50a52197e32e8d288c6712049ba456f823202d4294811f1a520e94c65856f1b1a06446bf456f823e062c0c48e36874b046405a85290cbe047a1c9c6010c0e37b4a848dd486931ad430086a70c0e375c1a495fa86b303c46ef40b5823e1cdc05a8533074a36e40c78175031a36cc71b969106b2047c1d281d503ae1cdc08c85330c0600cc0c781751cc239a470e8db3091a1e041268ce31ad601140359375117a21d42b78393065e4be4af189b2874b1cdc299811f100e00cc070818f02ea06347308db31c6e053c67196911ad6387402283591cd212343c0824d27050d6608f818f0e6e04641ac84970a6605d46d98ce31ad602340c68e372d22387407086010c0a1164258871d074a4e2c7048df70c66379c163828b2b1a59f2403c73702320d6424b85330c02181422c80b5023e180c6a28d47029e05e40c88d2d1a76338cb488d271a6e011406d891f0e3a4e2c403863312821df49c1847f25f235024a0c6010c06386a48fcd371a8a1cec30086030e6e352c3d2848d0f0209340e593830a222adc68b8aa4874b01441d2468b84c24de21d2c4970c02180c6928255074a2b2c3454359816a047c1ac8e61031e35121acc11f06b203a408c86010c0a1a9c05a86b309ba1164247849b08f202142a4961f029e247c2b688c91282250c0c78179032235046968d3b00964b241a88e009287351c728803302ea06340258db31c6e4dd4b48824d1c39250608f81190c02181435386b309ba116424d8073008257d248fc11f0232180430286a7016a1acc26e8459091e02143598595123e24fe728818f1a81247e29c854129b234ac0c78d9e86b3046430086050d4e02d435984dd08b2123c24d84790a92047cb0f8e571a86397c726814f00660384025891f06b24bf248fc24d048e3864b248de286b314e42a0968d1b3502d608f81190cba0d6407480e70bbe39647028093016a064471743598e6e0d64299465f8cbe36cc0b98d8c8cbf05e40c58d708ae739640c58d8886b3247c08c865d023e4d1c6718dc72be6014c708964b096215cc6b683591ca629222b9c0531b8e367462a961f0ae624fc32f88a3117a143472b8e4d1b3615042b6465f808618044a186530cbe25040354943808618043018a9f128619a4035493f8c02180c3308659153d15ce0298dc71b3a3154b0f893f114622f42b98e571ad2393c2738508927f1ab402980510086371c6ce8c552c3e1a9c3018aad0e4237b4035893f128a250c62b8bc4955b371c6ce86010c0e5424c658dd5155a01ac0c880371bb936466c8817902ee38da6d3c04f1c7d36466d981911b552ab67308de7262e367a48fc1190c064be408f8aad0c02181408c849b08b212c41c1865d1b22) (ReplayFast.packedGroup 6 0x1d6437785af1896280248bc8370e6e29d44a085e103a6006c03c807b124e1a4452f846f094a13f4950943f1571178641b803d0076010448b85e1147d245e41b8917189e34945174917906e00f401d80410bc2074c3ae898d0ac615d45128917124656ac51c93bb134249cc38e89ec944b28940e9926f266228824c6c03d008214c241bc1d3136629f44c6875d106e28a451a864f1a56316c5104a35936620dc53e898d03a61d7403b807500f201ec3198dc5146a194c696483794fa263441b8a830ca6193c0e99481124649bc62d8c549a6b316c3f49480906f2a0c0e9898d0eba29f469a8d2b18b6268c2cc8837317a1d6469bc1fd13e134d60e987b127761f82699c1fd317934b6695937c950729f44c68a4b1a662a0cbd281d30eba01dc03a807900f634b2699c1d30eba01dc03a807900f6194c696cd2b0c663e6a695c747007a010449b88d10f06349e2b1853099c749f493a8f9a931b26cc51f81d303961ec453e87e1277626d42cc945d125a20ac4c68c1b07c62864bce926894fb074c3d88a7d154e2f143f04a7d99c6349453e4ce399c634963aa88ec906f1d7401e80410e8a520441b89289a2b1414ad74ce3936628bc0e99481124649bc5278c5b8b523e6a62bc5a90dde570262acdc514a92a7632c8a9c936701d401d804100f612a4b3684d88ad7168450141d393662a7c0e9856b14861f84627c03d007601042f0c53109b217845014acb80ee01d401f804100f201ec32786610c4a4d622b5c9b303a62a7c01e80412a6a2b343a28ac50ad6612c49588e30d822aacbbf8a608ad712c45628acd00ea00f401d804100f201ec29b875515561a44530851b0cc213f492284c11e21074e4d986f903a615ac5658a428ad726cc5e2856b15552f1601f80410eaa1b443134acb8fca4afa2b5c9b30ad600f402085370eb2281c0fe8aad807600fc2cf80ad1db92a7e020803d153d2a962b387610f0d2a7e3a88536948f401c765817b21ad26ce3eb84090fa201dc01e804100f65f942c5853092e31ce429b47bd87ce1ef24b4c6bf0f59258e0d181a11f6525160dd81b3210d250e7bc81b71e61250601e8041123f1cd429b48bba19e53cc83d4875a0125eb486c486b8e9e51a2425ce891ffe05d47f54835829a40aa3cbd3590b5e293a319c63301121684bba8797106a265241bc8d1288614d241ac9630b5216bc4b8873712d1206e3bd88198eb25542403c40b02e11ef618197768f2f18cc04485a12eea1e5c3de85b50b5a292a3deca610b562a523cbc63301121684bba879714c216c439b8a788f2f16cc2da8a470e6f00f402085750a611c7618e83953249195e1fa831b07aa6162319c5a12eea195c53185a12eea195c31989948cbf014402686b70d5e0bba32bc6570cbb19744b685af12c919762d985b51491195e029804f0b424d0a319c053009e16842d8934314f518c607992ec8bbf20d40ec4545891e624a218c7050916503a215c1b92ccd0e2e03f80832c524aca1aec52b0e81097649c83313235047e08f924309ce48fa08fc4ed09d248ea02fc0b508861cdc12e805f023e09741d280d7102d0b463c095ea823f17bc297405f85ba097402f82d10d4e1acc05a844301ae047c01284d7016d047e0ad873f0c02181c39b811f024a0d74a84842b06ad0b4612e805f05a2047c218835daca2356406f8e0485a3592412e805f01ae1ad401284270862248212ed34700be046405a84430c02180c303825d1b960b446f5811f00a2014c6a980dd1b7a54241c588c117622a7a168c0b5021a0b4212ec11901ae037c0758d531b7a377c9ce411f8076181c3028d8280bf047c2a285df00be038c08c8dbd01ae36b41c1405f91ca047c06c811900be37942188d5280bf239412e838b0bbe0d743de811900be018c03080b50c6210c46e68dbb1762372421d854108d2558445080112ce518c647281190862364a1aec73b06ba157a12ec11f01c6039408c8dcb04ba38122efc11f0bbe039408c8dcb01c610dc70245df8a8a035c40b849d0a8a047c071811901ae36f438f851e8a8b047c07180d901ca046405a84430d661a9c30183a50c62177c2f787bd0bc2364c6a98dbd1b92373c6e8838b1bca15142608bb109be32b22efc0e50232177a318c5df0e7617842a485608bbf17c46e5456f816a110c209c6b30d4e137a1d5c8c30ad90e9605a844328450d762489622823f047c16ec0b505a3110c6ec411f823e350c0758d35023210dc697411f823234bc08f8d2701ba34d412ec43111c9047e08c8d2f01ae1cec39f873719c65ed40ad87968233018c06b80b501c2036c08f81192c9a349c1c58de51a9634cc2a48d41087618ac12e8d2b2dbe34b4084819f05a211a4ab1963085a315246a080b508861acc2a285411a9235142f0849d2cd909760708119023e59341c58d4b01b6349c6f28d330a92350431582dd009a0b4412e42dd816a1804301803f06ba2a7212ec11901c2047c06d8d271bca34ccb26838b1a9615246a0862b0d6a1cfc3018d2d04ba34ec1e58a13075634f416e93ea86bb182c698425d8232038408f80db1a4e3794699964d0716352c2a48d410c5602d44358d310c16104c69686010c0634f40d18b588233047c07480d70d6a1cfc30086070e6e00eca8481190bbe362c6f1804d012637947178df504ba18c46d883cb0ade369c1d2835d1b12)))) (q (q (ReplayFast.packedGroup 6 0x23f401e803f00821d2c16087a90f4e12dc26091b1066e411a25bc03d007600fc74883371db10b0e01d80411f7e130473c42c189fa1b0437984a500ea01ec39684b10a3601dc00a8017019e23f400c80791256248c45788e30e161c1c32782c309e2359422d98232f8a0b0411b8f88858713f4360803d007e0b2416182c7304637cc7208d871bc20d8c19a8e1680ef23f439684b7002e01dc03a807900f627945628a610dce1d2c35f8737152a147c2808959148612949fb892b11c6627c385895f05e6178456689b7143a1824134873126b1256601d804109b11cde25b872d158a23f44ac892911a21cda4afc4b7002e279401f80410c9e198455586a30c46290c36c936505e626da39bc74b096e00f402093c30e6e14c45668a790ac62b2c3b0878292b312dc3968ac511fa254e3a58cca928f1d2cc2545e1896e005c4f282f105e626dc01d803f0bc1250635f97f2924b06b40df907491fb1cb44fe8017137212dc5038075002a01ec3eb89f7019e254c28f89f10a0203142d588fd1f9a16f44fa48fd896e281c3eb89f70fa22504500872d13fa1afc01f87610ace168ca48943513f20dd44f647e58eea10349d5472d91fa1cb41f38947079e12dc03b807500f201ec3ea8959136e09945e2935903fa249452194292e164a2a396c4b70e5a1f545e28aaa8e5b1f544ac894711fa12dc50e83ed04d212dc36283cf00ee01d401d803f00f201ec36a8311056e1f9439683f113291f9625b859f0fca290a4acc4b7002e1f544f248fd928e1f5425b803b007e23f44db8041178a2aac0fe8ed3296a290a4a3c4b70faa281a481c18702e63aaa47bc6bd120521fe43f8a9c91db0c941c248e784ca07f41ee928a823f047c7df8fc109ca3ef246fc75924f521fe33086531565215680f8ee3030e44da41bc31b2a511a8e01f80412f2918961f9895e8bc30f9c15944b78bc212dc38187b1153e1f822f0c5e111d917de3128a2e8bc31d543a884b7007a010429887370ac61a8c49185e124de17da351c0790e0601ec3a887550d221d643a1803d007600fcc9d984b199606640cb89af13f117de53a933114bd1786491926f1252234425b87b100ee01d403c807b0eba60ccad585e0896f17dc38e89fd0e96005c4ef86f1106e12dc54493f7124649bc3518a710f7b1d9451246a3802e277c01e80412cde0c8c4ac8984896f17dc25b873714e112de2fb88370f7a2962259c3df0d9617e40fe84b7250212cca4a892b10a623dc47a44b38966130456486a2896f0f7c36588df11ce2264983885512520a5425b94948bef2f1438e887f106e005c2fb89b9133627540fe8017155a266a2fbc87f0e3a17dc4d4899d07c24f1c491926f128e269c99889a2928f00f4020966f136a251c4acc75d305d17de38e803d008217dc51a9273124649bc4ac875d0eca2a9cb378a6692b360bc4bc45f787c620dc05693c71256214c41b82650de217dc25286cb1a6e0a5247bc4b5052921fe38e86d5106e1b2c43f8959134223dc1d4899f2a2923de01d803f11ee0f3c47e48f793422564378887f106e1b2cb84875d0eca1d8c47b8a1114ea29b419286032a0123de01e803b007e010447b966f143126863a4874b1469256643f8837002e26e43a586d50d9600ec01f88f70622267c4df82b70636098c2cf985090ff005c43f83f307ea253243fc017007600fc43f88f7137d21fe1fb89b112b121f63b285a52b8120de00b803b007e20dc38e887f10fa27144f689a113fe0fcc4d949ff978a28bc3628017138a00ec01f9707136723dc50549b1807600fc47b46738dea19ca43fc71d106e28e44fe89b1007e0dd455086c50bf221fa4afc26913fd20de38e883691530f644544925808252d241bc83712821b3400b895f13be27f419186f1124a0f7c5aa857092bf2954939892324de005c4d993c112bd26ce939892324de005c4d9895f947e27143ae982f12bd29563668017137228044f686f10ad60f8c2b849418e8a1d2c500483792821d243a58837146b2f144fc4941802e00f402087db13be2504b3786f1124629c43ee926f0eca2a24512c5a50f6927ae505959f134126be9d78e82931b0fcca64487f802e277c378803b0082567c36d8a1704d20fcca64887f11ea128c26f4941802e277c01f892524e6285cc2289fc924f4dbc48bc7e9309520de5508a390e9e20da435d2af24de16b41fa8286906f00fc02086d70c4d1e5e37187088d9f09e420597348c1300fc020886a802f2a7c00b45e18f2e299a2c0c74927ed074e37186bf2b81005e30485e10d9e23b43a18759002e1604491926f0eaa20dc39b81d28b0349cc3d483d913d5074e0e982830b021bbc25293311422299c13393890bed16060e9807700ea006c03c807b0c665c449be8a54802f074c2c088ed0e861ce439a85e10c121b3c3ae883700ee00f400b804108024a0c1e787a91252234429887370276158ca6147bda66224d49b388ed0e861b1e2cf93f48c13074c2c0875d106e00f400d804100f6182437c93bb178a26a43a289a30a62250439b8563134e11bc99894211a5651344d746099a4a074c2c0875d106e18244d889a90cc234ac4d187372662269a304c03b007e09bc3de8303056e1aa400b801523b1160601e80410b0254d455345818bc21b1c30488370962074c3a48917277626d439b8a750eca00f400d858114be) (q (ReplayFast.packedGroup 6 0x26d47e549bf937e26144f749bf8a0216a40298985147a614c51b937d126a4d9ca4549b9935226144b049a992b216a447e804d009e166427d887f217e3f2c2df89b512aa1d2ca1a93f70ac6248c4d4926f18b626424dac053137123f64ac860111fa16644da89650b5226cc43f49b591fa25642cc89b500a6013402789bf09f642fc7e589b99372346247ec9b512b223f44b289bf9836283a47ec9b5003e007447e89610952476247ec9590b52014402789bf0b7e23f443f49bf8c02206a4dcc053009a013c4df84e7137242ea4dfc053009a013c85f89b9837e108c1e849b592b201bc0368053009a26d44dc8a2312c207742ce81cf137e45dc2738f7693732564300804d009e16644dc89650b5a206c2df8fd3218a06fc1ff9236937f01bc036804d009e42fc7e581a703ba45f24dcc9590b3226d4037806d09f60774b2583e5136f45f4786818d243926d6036801d0dae5eec48d92b29367206c2df49b18b7e16424d7c541249926a6029804f13412616254935c92b325d452689590b7e261451689a303961d74c07893526ce269e3a286c69347014c027857913431db42af44ff829e05343c340c3894a13fc06184f2933f1d74ad1980e933b014c027852f0e6a157a4c2ca4d00a6013ca70806f00e201b403984a926ba4e144ba85b50ac615e44c281cb32022a324c2c4a924f225644ba801f003a013436997bb09ae110c2948527016a4bac4c297d902e2274c1e083bd018a0fdcaa38fb7032e3e9a4c2c06d003a4aca4acc9750b6a21fc4c28959115926162da804d130a3f345018a2d097a592c73e499b80a6013cb5d498580a6013c0d38979a17a139c860495f835a06a47a3495992ea014c028804d086e108c86882e507ee274a47ec8fd009a013c2e98fcd034e43024a6c051009a013c202837b08660b9247ec8ad084610d41bd48ad80a601348bf8f7909ce45e2442c5cf22fd21fe029804d24a51d3600a827d2d011cde18e950086b71d641ad4731a7ce034c068851f0a32027437c96aa8e5b0054b58471da6a6162a096c19f02591a8e21d847b08911a6e01980e50ff5182697085308bef04ac44283f88bc34adc23a84930a5d13c63b693a889c3020403f868e896f1d8437284630cb218b445684ee896b0deca5f837e87a3489c7db84e724590dce3a8853283b712740ed42c3806a00cc74042c1802a5f4c3a042858ec2159cad542778dca238c45784fd04ed047e25286e509dd01ee16482c7238d01e67cb8f8b058a3eda03bc6c304ca0bcc148407587a2099c18d81fd0e9a1b2449589291246214c43492af052a0cf40bd83b280830514096403f8a0a13f463a403d84f20b9a01dc015009e4e7a00ac71d0029006e429892b0f5900667b382cb2251005e3a583d530ad005603a807b0e5a01dc3eb851f008200ec00a801709b228e200bc07500f61cb403b87d70a3e1f4400a803b0082005c26c8a3e802f005401f80410d7e005c32786610bee01dc3eb86bf002e193c03a807b0e5a147c01d801b00821384351887f2f8a643c2374017802e01dc3eb801511fa0064514989f120a4d9c939857d13d5006603a807b0e5a01dc3eb851f12b1005e03a807b0e5a01dc3eb851f002a00ec02084d91441005603b88fd0e5a005c01f8041002a272c52c874b0d961b9c3eb87d11496297c28293f7003224ac4d188e30e0e193c330869b149d006600b801513961cb452c86e70d9623f43a5807500f612c428d803b008201e4141826507be0bcc18b8ee523da380c26084b51a25005616080170e5a277c37288fd09fa00544cd86cb094a01d403d84b10a3601dc01f87d724e6274449585992642238c263870b050a0a2c6f088f4802b005c39682c113be13f437286cb094a01d403d84b10a3601dc47e8019007e01e400a85a1007a12dc49588af11c613bc383845b0c9e13c4be2823713b618ac8c7403d808223f401f91b1007a411c19a9207066e10a490a4015802e1cb416089df09fa01d403d84b10a3601dc47e803d007e010408f946b002a46c48238335083a481a00ac2c300ee047ca3580170e5a0b044ef84fd0dca1b2c03a807b0962146c00a80cf11fa00fc25b892b11c61c1c32784f12ef23e0c1b9908f0382253225bc6cb0e961ea43d384c1096d13c600b803f0082193c305979e858701dc08f946b002e1cb416089df09fa23f403a807b0962146c01e803f20a246d419a98e8823f005c39682c113be13f437286cb11fa1d2c03a807b0962146c00a80cf007a00ec00c801b007e010403c823708e2276c08f84f1058613b47879051236a472c26085e08587005c39682c113be13f437286cb11fa1d2c03a807b0962146c00a80cf007a00fc7c18f2905863e242f0c3370f5e18acad744f1802e1b2c3a5803d007600fc78490492366130419b87af0d0a24ac4f188e30c121c1c30589d4858301dc39682c10bc213ec54484f107de1cc42dd807500f61cb4258851b00ee005400b80cf0076006c020946b08e2047c25d8e7d09ca39da278c2c10e5a178436588fd2e0e285c2788077002a01d400b80cf080600ec0208faf097639d22f0c72d058223f403a807b0962146c00a8017019e00f42f087371e520cdc19a8fa908523e8a39bc2c10e631cb427845e18e5a01d403d84b10a36005400b80cf007e3e0c278c0c513090b0627e86c100ea01ec39684b10a36) (ReplayFast.packedGroup 6 0x1b345298039016a0c7c47e8a6b27aa1da455d9331126a4d9c3d686118b3a0fa62cf8a3315010b5e36c827307d25d4c109891b05750b4e36293c704c74e84308400594ea098c5408037006a00144fd874b07aa0c6c19e8869125215f43ef8ab0800b0014a238a9b0d8a1d24308889912520f6c3d44263ab3e284c0028037007200d42ce8ba31536511c4fd874b0636325a002c9d912fa29e455b87f10faa2aec00287df150100161fb870314a603143798283000a015c02d8c5b12724c3c4e1826305a60b5c18097a710c1270e3a280370072306c2ce8a13174627dc1f389c315351fc65298ab114f22adc4be8a7d15061afc3a287d7150216ac2ce87f09507294c28087d7150129f655886bf13b2294c55d87010eba29f449c93a70c222a6c544850115062a02544c6bf14a629f449c93a70c222a6c47183f70b6a031437988b10e0e128c32782052932284cbf989fa9507294c27e8a33a93628ca53cc7db0fba29e253ec5b507ee63b253ccab10d7e2764529897d15021f4455d98ff12724e9c45788e30c22520cc4f8a9b16da28ca53ad59f1425184601b80390e9218424e1c31113860f844fd4a71836a050c4f796af258d005600a8da68d0700543414a6d802a2dca30ac0150c29299e00a928c94c300549b54a5f802a4a6a52cc0152fe9295e00a986e94ab0054c264a51802a4d02527c0152a61292e00a971894870054c0c4a3f802a4d5a51cc0152e7928d600a9386945f0054ad34321802a0c82514c0152d151a7e00a869e944b0054afa4a21802a4a922a3c0150a8d287600a914c943300549ca4a17802a4c9242bc01510ad078e00a81e2942300549654031802a00c2044c0150111282e0a28d74940f005436a92a494030ffc0b849ff851a4e024fec2b904ea09cc0b849f98e924d8a4fbc75d29fd27d6c7e993a93e71bfc37d823693e3005424e8b8493df050c095419b87c2066a364c6c92e41141e36085068e3b058c38e40178636005a20cc5b9083127b63a3942093d71d54ae243398e960ce23a6c0a10e99047e27e811e93cb05540ee49e38d5e5dba4efc7451855225611d889493b71dd4c9049d78dc62f9a4eac0d9319924c62048930822f0ca408b49d38eb251c24e8c7592b350d5e3ac83568ee716f43b949cd8eb254f24e5c26f3011271601397c0937f090cb3c49b98ef25c7a4dac3f730b5267e3a59288933b00e4b4a49998d825e4a498c26f1261261600a84a104be4e324acc351319118663ac86188d330a8cb6b43ada6ce4a3c18d87270d320eb247ec76d29a521fe00a816f0d5e4d3233fc0152fa64d1a324c16b26751836977835c897f06847a243d18eee5e8a1e0d833279619fa0f2c57906e507460e88a6313322a640f28a4509520f049ae8aae8783074454c899914c616ac037806d03ba64440e7859d07a212fa0f2c4fb0b3226e20e8c8fd12b2008c03989850b5207440f2896108b20f0443f85bf133a268c2b18ce313210f062cd896083cb23f40e8897b130a25640f289891a2226041e085dd8b7e280a1e0c05300a201c403996e913461a420f2c8fd03a225ec3628749095225644c285a900a6014436984d70886280c2df89a313223e6c49c93a70c1a193c3298649130107464ac89850b52014c0e881e5095216544d784bf078222b42df83d10b9e267c27391751b9217724cfc04d1aa63dd42eec4a900da007c00e841b02e2149ca8243d1809a17721e0c959130a074447e850103ca12a42ca89af097e16a4029801f003a01342e981a70352175443f8d6b1f9e4d441e885bf0a9a24d49b3899f0da6135c26483c102e1267ea2e8aa2897f12fc2e9899e935f01bc03681dc933f014c026804f1e6222ae273907e897f014c026804f19d242ea0f2c1e512b226140e88501147a01cc47e802308b228c42d4806f00da07740e788ad097e16fa2eec9b51eed12fe02980511346267452085630e8e267c32786530c9228da0e8c95900de01b402781dd039e420403988fd004612fc22c81d103ca25644c285a900a6069c0df93511276236c2ee8563133a16fc4d78a268d4306b40df9080897f12a42ca88fd130a074406289590b5201b400f801d083605c422180b5140616fc4d184bf192a1f8225fd91113ad07464c289590b5223f4011804d00e63f342df81d11f7e116493c89a30fc21b4cbdd806d003e00740b8959f25650746036801d08860744254841a83a3014c0268fc308f610ec4ac89850b523f342df81e50dde23f425f893912764c3c45788e311b613cc350869703a2502c42341d19462014c0268fc308f600e40278f4100a23e246b38043004201c440d877b043227bc2af8f830ac607ec0fe860b0bba225438381d1035258b416944bfb1fe25344e341e592b226142d486ef11fa014c0288023009a01cc25884fb094a11644dc89bf27b63f347e18f891aca3efc45588af0b7e12fc21d847b11f624e429c81e531fe4df42349573045126fe27d89b90962013c4df90b70982592c75149bf89f626e425881a7037e592c4df84c122de108c91249bf9dfe108c76449b9809a013c4e2498591fa25644b2898514a126a6766917d097645c24c2cf23137123f64ac88fd135225944f9874b137224d49b393f7130a288a4dcc5ad00a663fc9be8a5724ce27324d4c9590b3a26e44d489590b5223f4026804f10fe16fc4df89c5a17e))) (q (ReplayFast.packedGroup 6 0x162a673c6bf0e8a339a05cc0f90171359e51c84409acb4f1c3a495209ac7184c36e4d41828e3502558c7032baa2ac45f94d5f81ba3dca6adc47d24a13566029848f0111355e0d390689aab35542e985d524c1355692e85d124b1354e0228f3e9aa303740718e6e9a9f50e429b4a0b808e282a6a6c1af034e431a6a2c1af034e3f8a6a0c14b027e420a69ec141029e3f7a69bc1a7035a3f72696c1a91e910d3e0d381ad216902e61a780b89a57181c353873f29460d6a1c7c48d071d0326064813a9a4b06a47924a71821229c268cc6d90e9e4a8a689c42927d933d62bc98d689b71a9c35984da99d31d641a3874099c7338c8e882432345338e12282492331337666e8ce3049608f48e14ce399ba46e412091d499bb08fc12682492381335e120824d22553346898823f229d332e19983372341003e02284e708fa003a64bc24d2f5d204e122881290df0914b38886f10e2207c95896590255315609f96751991313e19293e89213212c0c6890898970c8c2828501194d30ae3bb855e97cf3dac86681b320f12f6e0be81811d01212e9de884a978f418c86781a71ea52f165e281b9034606d47984bc5917606840cf8f3a801b0b1c0064945928625140cf81a51e8d250e5e2894512852f167a5905b0382436a5e0c44f00612efe2208030977b0f6413386cd265d2eee32c95b69767180c3b89790975b1d6430187792aa12476231891d312a13d2396c16101fa1cb25d3c26f1747180436c86b89153099c45443438eb20d0a5ced7f715f52e5e3668cdc971b050c082833302352e1639c852e9703052c0a781511ff92dd604d80a105d52dce0a48335178d2dc626880f9092e056c97096f32c96022401482112c2d233e07c8497119d142624f952e888f120c2238508928b06844a24b6d8106612256fd30f290d2b367a690c9034e4172565d167207e05cc8834127824e4f3c0cf81a71eb92b268b784c11d912abe2828aae958b03c40444abb8c36511255cc04f00a20dea55bc05104aa02220f5c1eb04352ace0c9818d201529ae820921103263c0a458c0c511610b061608ec322a2064c80042c1858206245354ab1982613f45ff4aaf89fa2e92556cefb2072061c8ad4aab8eda4cfa553c03f29ae321a01fc03f18ce14046314aa385163bda54fc6ab0d4a33d2548c039006e00cc76b4307abc2087418382e6951b16ac2d38cd695132a045a08b570b462d32540ccd10b5a16a42d28b3494fb450c8908335200126ae83781a71ebd20de5e683f715fd19fe1f88bda845b19fc5c683ff045919fe56f8a9f0cfe2f021e9c3d3106d269e8d391f9066a40ba116cadf153e2f041168b8d0cff05ac1fa8a890fdd08b6116867f0e8a2efa33fc22d0e962e0489692e3308908b6116892324de19fa116c22d177e23a4971984517020f84a45993b0b3a2ef43ec8bb28cff2a7c5e08a8d15bd0b06548902e845b2a7c5e082c11766167454089350cfe4d9ca4587ab2fde2e041e7822d308a576410b42c1953e2f044d383e517020b045d68adf0b6629f449a936712a61f7c5de49a7905a1aacba18b75064a0f1c54f8bc10eba26ac3a68adf305e24d49b389a7173a113c2894aa187e6267a54fca9f0fae2eca54fc4070faa1f445df87450b3a5fbc49588e329622ef454f8bad174e627c32c984317752a7e3ea87d1177e1d142ce8bbd0ace31ac5dd946b0b4263545d34a9da5c60d6a536c4ad14d92a0e2ed84250f5919fe56f8bbb126a4d9c49c88ef15062ecc1608bad134e2e7433f8bbd30ca2e9a33fc9ab0cfe2a0c5d982c1175a2eec25499150da6144426e8c95256e2dd46fc83f7174e118c0628a9b87fe3ec2160c3250ef62b7c546893526ce0b0254ac52f088602d2160c9ab2b1e2e742cf86cb27ea1eb43a183cf0582529a546ca7d151316d45d34a8195022b7a541ca811276236c49a93670b5a1d14192859d0f560f3c0e783e10bb22e042b384a70eb24fa45d64a818b5a29f6a67937d16ea0bbc5dd4a798ca2534229dc76126562344a60862d0a761e0a53ad039066a46b2535d001031a3a2a177c6fd04f2102c11a930b2e5a026c1774a53890a112248bc91731b528ce2b393230cb213fa4fdd8710a6519369e896c70e1a19324fcc4590eaa14ca4fbc0f9053a1e6e04b879a93b3011cb70847f28090eb61ea83ac89ff03a43c3878309fe517a4e1cb71172e031456b487f84f24c2c205865f10fd208e3ae876316c60ffc41187630eb61d745b1832513021d441604823ab3e23a4192930b235e0f343e282370d562c2caf082552dc62d643ed8b6115c24f8457b4431863a0d5a17ec24b0861003611e88231016031c005800d05f91e3639e89eb27e61e34a0449ad82a259da33ac24f2f3508b611686752fb9006e36583e30b3e006c945497d85e65d1a47ec451024200c244cc6bf2652636a14ac74b05291e8e10687a28fe302540b846f3892e146a324c8a73275098e362826313f113160198039094a1b0427e84c48c23247499c933087d3118c2d88fc685a70f6c3244295806e00d41ea9830800b00144d686cd07c600cc01b83e90f5224ac429829504ca27641338a13125a20ac01a82d32f3a0672169c005135a0f8c169861115350fa600289ad07c60b4c54d86cd006600dc3798a1304ce0a54429892b0f5a2f441f446f38e9627ec3a28ab7000a26b41f182d31536) (q (ReplayFast.packedGroup 6 0x3a0e49987f08b6f10fc2f1803f086610dc3df87c70b6e0bb465f8e43a4f261842ca45b78e065a3c2db9431285e22cc6a74a5f85320aa435c45b7861a0c0cb4788f6887f10fc0af87d70b1601cc2c892c9021a16dc2018a5e9aeb1a9c35a82b89a9b057c97b954b06b91f063e08d4d1dfa064478b4d4d831a063c91147c19da245740cc918a8b6f516452f443fb1ba3a0c3eb8703007e10fcaae9891093245842c58165080e10e221fc7030fae0bb4a78803f1d0616dca18942f0b16353ca1c846f01061d64014802f087e086473e82b28b6f3a0c38187d705da53c401f955d0f82058c0ac85b72a5a32fa2dbccbf2d461ec42db47c18fae00fc3e0952d0e3a32fa3e0c7d70b16126448f87031d060bb4a78803f1d1a1c7438182ed2d46557416e87b10f8216de2db8d4d1bba35d23e0c58b010e0bb472187c09d1b379c65f84230f953a0e2c884370fae0bb401f96a3197d39f620d80b68f83134cb61813b24c6009408987c1016e132420d4e71a06605cc87c4e43827600ac46f82189beb37d4721818903224162721d223031640ea70dd1350e0a45526fad15d201a065c8c54df18d5251fa6f3c6a5304132fe6f88cbf1bce3a040cc90089be337c40c6818903223a526f8d76d0316063c7444de7832e5d947664cbf9d825d947ff49fb8cc2196465f403f8e0627ec2f187bf05da53c401f852b0a52057c2c5808707d6049401292f70d4e1acc26b80b7085a287201fc9fb0bc60bb43e182dd007e35fe158829f012e1ae425480b69aeb35d46bf911902e641626bfc18b02f23fda6bacd9b21ba05fc8c54cd79afe335a5d9d00d1da205ec86e403f93f61f0c3e385e30e0610bc214842d07ce386c5d9803f2862476c2ca846f15625f14a1793d12a6900fe4fd85e30f8e1efc3e18703085e10a42168e1b17660bb4a7883e707d655746f18df323b649e44988d75007e084425a403f81d200fc6f88de71216414a6f1c49308e92ece1f383eb05ba0bb438193fb1262378ca18977308de50bc3aa86d92d6e2eca6f1c2ed05ba1c0ca78955d2ee6163423b8e571aea0ab614d82ac9aeb390c01f8e711ada37d46ba8de3039e33fa6bacddd1ae937d60728df5227139e626484d89ce3126422c4e1b93f6178c21683eb2d1e386c732cab10b29398e0bd8ec88b6f250c6ee90dd2302462c7bd85b7231939860af941093f71f5c17689fb1bab5a8c2c849fb87d627ec0af92c90b2127ee3eb83eb085210b420b8dd513f6162c04181591cbf1dd4a35946f09693756381946b2aba1cd429387cb0d4a1ac415b8dd51c360dea72ec26f28b5395e36d84dc9ca7062c0c78e989c9f061c0c58e7a9c9b065475e4e4b832a3b42724c755325e00c2723c37f149e113c4b84e438eaa55d2720d193239a0cd480e4e3f881a53b2717c97106fd0abe15791e295631aa4bd0403f8d7e1c0c01f8c33154e5fcc5584e2187aa2b52625cc4b039535a63ce8d689c3705646b4858b010e126470c802b02753866b6296b49c2f1afcad78e109c2b29f489381c527723d8a708c74b327538160258049008a3e1a150d52704ae0a84a1e87409bd700d401c80331d1936aeb5a954f1b5503960728dea9c0706a40d38fb29aa7012c6a94e018492090c8084cd799ae3f540a18ffc9beb37d496a917322de45f47649147210210ec26082490286509a6ffcdff0346067c84a4dffa1ce06a482e4dfb9b122ca26fac04b008e42e26f9d3e50b2937c60748ddc98671c0c61b8501186537b625086912d92020c6f243c3888602d41e1943a81cb039c0724deb81ca03ac0718ec89aeb414c0c38f109adb00d401b80331d0535364a28d6d1a9a1c146ba48c1918211941164de7807e37748c04de19ef637848444ddd9bba2d7432c8b589bcb124c9eb4de3a18606a49184de1837e45aa6efcfd5200206fc78e4d8d8352427a45dcd8d048a09348db40e981d222ea6eec66131e13676355991291ef1dd425a403f807e2ac46c48d9d03962ca447b8b369a9b35347b04dd9836a43326bacd75033e06948604dd7a27a1c148c54dd5abc262441af4dcd9eaa069c8324dbd835e3cba350cf410d4242b26bad115035641a25e2c0e71ae922ee45d8bc51e9606fc82d4d9b9b3640126afcd5f1ae936ee82e81a5213136e60cf81a9035644226bfc1471afd36c67a087051e9136be12182492239357e0758d5e9b57181c3a04da7848a09348ce4d9d965614145a74d9b9ff61c148064d8fa2661c148a74d8da346091c9054d79808e35e26c5c05104a202226c3cf9f03523cda6c2cd8521ce06fc82e4d85837206cc84a4d79808a3cc21c7c24d071d20d65c088349adf41ac0d49104994b1c0c6528cff99fe072a66bc149028e04fc83b4cd199ae33426b6cd6d0f8e35e25e3c48308912b160268ac481d32f145e381ad03523cba072c0e501c203a477240e59d7a039489c40d99ade3d9c06c8ebc81b7036c6c38d849b1314142808b249b07360c7b94d8781ca037c7374d859d9203647b940db81c203a406d8e789b071a848b14d81834e06ac7cc4d7f829a05047ec4d79928a2b326bad51d2a363e5267fc65919fd32966258661194934de81190210ba63fea692cd2523e647da692c5d50ba247d2455cd371a4a3c6205cc4970171032e065907d037e22ac3504d719ece41d40e0913e9adf038406d8e709adb2f145664d698942) (ReplayFast.packedGroup 6 0x2b266d7911b048a44ca485c6910d0e01fc12a957d019d0c3e187890a93f727ec62849a9959226a2740ce8122253c1e7a08f0709723c3a7a0c4bd0982490a759c6a50d560b9a564cf8715913aa652797b89d1f432486e870521a9363e6c791469d0b3a3c7548e85201205dc7fa4e859d0a06147f24ea99d1e3d040c48f489d1f3a3c7ff8e85206d3a3e7a0915902e643f24dbc3bb03fe1c143e043bb936e0eec7594e81a1d61c1488c4dabadae32fa485ce8f031e412a43ac875121636ac75481951fc936ae0c1817f1d01189e3138dab20093b260b28a9d0e0a3b24313c627030e062c7864ec982ca2a743828dd71b3606547644f89890e12048224eaf806a4f2243dc87b0e153a46977837e998705fc7574c5198a2330a725ce9124952a7654e918b1c9640326c0cdeb192d35c630986869aa336046b840d99aa203620c6c18d2eb65d9a0c6cf89031a06246a28e6c9f135d74baf8aac9b0336049b490989db3415c76c9763035637b276cced9035e06ac0c58f189db35d5c0ca97589d2313b47e54e639db205d40b98e869c9f398c7f88e4f21a9398e7318e4f02ea3a42731ce63200936ee6dd976a9f0f12f425c8ec49c833ea40d390a686670ccc7204f83abc20dd27b7c32b00613d9604a83bd02e1136e26d91629e83065c742817f21993cf636d829f0d7139fe56983d915fd240e481931486670ccc80d8331201d242e485887502f2063c73f4d5181ce3542757c195032e3aba794c17b02fe05f477c4d5f8db60ae25e2cbc51abd315619a8c54801b03740064d5787420d5a5edcbdb1e5206846ab4f299eb2067c7a0407b80f641a47ac81bf220501ee794807b1e813ca60dc81b321593c5e7c890e50366424a784d0a71f5206cc87c4eb39d9206648aa44bf897e3aca726cd2b1c9a456277ec17702e640ea772c52b15893b4e039806f0b1537367b78dcd0342067c79e44bf897e3ca48024eb9854e5d22290c49d0a4112fe25f8eb2959b2b3475c81a1033e3cd275ccf67036641d25edd0811ee606cc86a487597b621d2759d113209e05cc8be44bf831605e47f841279e12049c25f93ce9d331abc2ca407b836a3eca03cc07b00f23d948f34e8d835206b479c4e7985ba39e2742c18b032205e47f54e61a10a06fc7bb4e5fa2c642040da90d49ca744dc0da90c889b73bfc0c3903c83ff07fc26d81911f05136e75e8199227907feb5091e0814b229c5e8400d8286003201fc7d7014a00fc3e882ed017a280c01f80a50fa2178c17680bd0f2249e2052c7030fa2394c05284db03fd394e2f6960e9a5734ac7698ef902ea43f2717c18503323aa2695c17703223a320ffc1ff2d1a276c05241ff814a1d6471787d7014a533472987031d321f440ff80a5007e10a469588de9ca7029424c92db11bd38be18e92b889b738bc26d88de9c5f029422180b511bd2a767299059030e3c5a1ddc191031e3bd20b2c1650776063c0c58e84887f2a74c1440a5814a14ac0af92c90b22057c96487bf268e3982052c0a5140610fc38187d70fa20bb4a7880a5007e1efc25482dd09b2132465f972f07d9046e08d8e2f1fed240e772890302ea3a12717c1871d710d06880903b02f63bf2052c7d7068232fc3e880a503fe00fc20b842907da397cb4484d4814b029465f87bf0f8e1f441769161086a279424c8e2e9c9f05cc0c38eb2814b1f4417680a512134fec6f940a5885200fc1f687bf121202921e1ce4f1e550eee77481872045029601f83ed0f8e1f4438180a512e24a741e640a58f8e46bc16e87c30f7e1264264858b07760cb403783c31c9212bc0524e1b8d4e1acc26b4bc19c3645720f1c1e317822efa7c1c18d1dd13dee53891e09ecb0b2c8de4f55abc250f41be4f4982fa4362794c17f21a90cde19092de8667390419b8333232137ee6c48dfb09fa2cda791c4170f95354e0238d529e23012c023907e9e13049c83649f383ce27ca6ddcdbb0356067c8764dd79bae45f25edc90b1fea05d474a4909ad1e38fa425c90910962f6cbe38fe49dcb240c7f34ed99d5a061c7f44011902a004276bc3db185d3a663ce955c83ff021caad411b82e605d474c4011a562046c008810503fe41ca769c18f02f23aba562cac506b93a8e36c95d6958b0d14730425f84be2b12746c18d1d6d3936766818121b137b675281871fc136ae764819522f936968429167036a43626b4cdcf1b8606146d2407b80f601e2652c0830969296616282c91ec9189e748818f209d10fe2f883418fa21c7201fc7d1007d0c3e0c3818b1e15059689e8e4d1ff500fe01f843f0bc61f1c3df830f0db216dc1a0862702ca058c21c46279ad2162c24c98908b6f1d5430085291a9a189a1a0c43f0f860c3c36c86010bc610cc3aa87bf2a6a5a6424c858b00de38fcbe88a58861f10fc2f18703007e0bb4a7887bf0f8e37b42db852b0a52057c2c58087061e32941a0843913ca276a1a0c34d06820d7435386b5056932960928dab004a0acc2698e7c861f1c0c21f85e31bda16dc0af8de52f8a14ac01f82ed29e21efc3e38437194a49e42ca93470d521adc2578d4d061d3296964810d0b1a51643f88e570f8233fc6ee8ca50b3a073c8be45b7887e178c01f87c70b6e3a34a189161310a162a746c43f0bc61c742db843f0bc600fc17687c30f7e1f1c21c81650b16021c24c8cbf12e2518ca9694b71c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0c85781b31f693d0e0da81b91e852e9e8da9109036a3d1a4ffcba704de581233ec24913fd19ee33e867b011144168cc8f68a0d746448b2919121ae06e47ba4f5b9eb644140df906aa36b06e48844e7f8d521abc3904e219c4239fa8d9c1ad037243628b7d19722dd44267dc9109036642ca8d8c49b156d46b6246848924b944ae895991e951f46b40d18a8ea35b44240d68f5ea32f465c6dc906f0362418a8d4c6bf2941468e6f396daa3431aac3588720a33b06dc0de907aa333432c0dc9142a15b012c0228f70a0d341a40d1819f215941a688181a920d1465e0d1819f2165464e0d0819f1e7135bea428d6ea323464488281a11f6946460d181ad1eb538861ef8e20a2ff35147965127874a0832827d4750061083610685bf224d3bee1398c8c93633ee485981a722d1083610689b093ef48848ad818f1df51ee63a5904e841b16fc10687e120a20dca106c1690b7e08344fb917f177a1f6c3dc81caa2ff1d6484cc53320a30434b4e4bbd950233c45ab85b119bd1ee68bf905122fe42643dc8bbc93ef163c50189f6a31f24dc4688939274e61da5c5c3e307b62e2a7a2d59f02e139867a28e612f912ed61ed83e118512abe5cd8aaf176946367608183219927de18889f6a3170e54c158430a1a7434c21c518787b618928c0c59f197918f63b7863ca0a3414464547b987ea1ee25cbcb1916ae2b745cb8af2a2ff45fc1ef9398a2ff30a41ec8b7ea2eb0a8c21c47b98eba1ee28b9c74b06361cba850c145214144e615780f922e65bca850c15120ed3b6e0a6814121412a8e76d91a91546477a7e7d1391f9d45cea2b84caa2df436c0da9086a2733f2c2ea8f769e2b3c5478985cb1d99434e1ce87e0841b083486948b38e6a22ca106c20d229a44c62df858e9a4b3494a8791312271453ea9690bb813642ea8a6c4a90a2d366e0cb81911b3544ee2e981c8a263173c89d4bc38f262f0a896c0f92a85446e2698594a07f0204c5b4ca9995240fa81cc3d916453ebe11a837a9dcf40e47d74abfa2362afc2e785d122c535566aa91812316173c8c34edb9db63b9c14791969db70a341448edaa25706a40d68f42871f05441c751298286420a893d311094d4476c5f95dea0771b3481d511b957e48ac2e99164a1db0e6c1cc808896f70f8c5bd420d8bba0834869c5bf0a2942ee0b8810d197d08364d885bf2e2e163c38c84af11fa551424b961713f21d5408e820d25912afe919922d0baa459a45fc74529a91e163ae88bf0f0927de36a86af095a134c6f88abf13ee01f4b6d96870a5e14c439a875906a60492442d41f2c2e1c8228ac515110942de85b90baa18f0a2c88f50c39952343a227c44f0e9943063a8852ea17b1b2c2b850bba43e45642ea921c910b221485e85cb0b9a4952442d183231217248be4515a1762212287c5150a1e022247ec0853151083610688fca16f42dc2e885d3243509c61388030a17b496c2ea925ea1730434c164885a17222148c250bb8b86171c2e2917aa17317442e99256a16f455c2e79154a1332b74c0a8b36a12b3de40df9086a0cf1c3c83350939682216c573508f8b9a174c91b4ded9bda42121e1c3c31eed3b7e76f9019030e44ba844ccbd015a2ee281fcccd09f633aa81cd03f07ea40e2840c6d30d6e09fc6ce84df0a2a4aca83ec0b5098212e46a1473181e61cc2833c7150d7141962a297cb25f1417624084872479416682f8f4f034e432a828cc4d20a22ee2829c6cd209d336637486ef2e02499c66c4bbd9716605463a47b98f7224d49479367309e0eb45de8b7e9acb359468250518e8a1b3418d904f84ce1cba6d2d04f1b493d167a281a9034e3eda7a2d0b1035a3d12827d04f0352067c883504fa0da068c8584cdd99ba44f40718ecc99bb039c0708ee8917722ecaf08cdca0931274b565047816a121c23d8e54a08b0fc44cf493d910624f281fcb1f07e62be281ec59d291510962ce85d9084a522a81dc6c5045940e61fb8be8a0172cbc27d8b3c9f5f32745b483f1184132a68058faf0a0232a27cad7631f2a43140d38fd2a0571afcb3f8968a0431ce41be501f8dc61b845b2501183763db2805c5051f5d3cd694a89d49b0b361479a4f57887611ec2344a438b2e12bc5214dbd921e11a24d5d07f0366434a4a2c9451eae069c83349458342067c79f4943928a250c4d581ab1b79091e123824d19ba0d7c8c8412d821204b27ffc9972b9e25fa7fdc5790e06105cc1387e09fcf293c1bf48ab831622aa4fac6e313e93f7ebb09766958b1ce45624835828e20d24a2c169128935963628d64902705244094a8d8b5a2a324bec6c312f904b60a0812c9fb31afcc4f4cef881633ba11dc23b2a213f0e09f95789ecb04547b24e3f8eea38fa6d3c2491b4d3f060ad8d609a7b051c69e4fbf84765b920edc5ed03b527ce12789f29f7b0514c5d4cc58e9633127d9c26f30213ec61fa9432820f00d408342fd81d60bf232bc74b0cad1a16370868494ab1ddc52a4faf99be13f465e4d8d9b1a47fa79acf931e6a06d47a64f97835e06c47db4925afc2249479a81a91ecd3e560d581af1e8937860ba8d469a5b37841a78d2c9f2347a4bb891369f17012c0228fc49f0f03f428f45618ac2124c2384f499d3a06547ea4f419cde065478e4f0fa5761642783c35115612b1639f8ac49b5f122c3364c519e0e496c78a84bb2491) (ReplayFast.packedGroup 6 0x3d4c2351c582b646d6af18e9091cb2394154c2a901ee5d2c2548a5ea35746ac47b4113827600ac0899594a357020c7484da793fe57820bec17d1b4d27764ee940ea12f4e047f8d41707e237ea7ebd0971fae062c83a4c37a082061c8b4417782ee30da7f3c77b1fcd3fa637a903088af115c3aa85349d5b14046134a479fe2291a5d9c17f1e95046e08d8bb29d0f05d4789417d82fa06040c98fe882fb3a1c0be8eaca31b1cd48db41ed83da5efa1d8c641076132969618ca52591458e65f92c30871003e809902f1f564564854921d2356485c16481410486003a76bcc2719261bbc3c283e11dad40be993920ea04f3bc40ca902e9dd7409c775819523f545162148435197d39b60c7818b1cd917de12483a9238a37b41e1963b001617da3cdc0f90f35448eaf18aaaa1fb47ec87a81811ddd43ee36a978ea06b108c2efc4171a5513a607385de82ef05dc0c49754888f13a422350318ef612d280ac42306f5403e0a8814920693c7e06e80eb1f51350601c903092e3105c4b84001806a00dc000900f202a4b5c78f4d3d9a7a3502872c5350e6a1ce4689507f830e3f72825c2c9281d3f6e98093c902863f6a800c29f05621ae27dec7350ab93be677c90e521f93bfe05b802908e139360238fbc9c5f3bfc0c791629a5739346958e2f23193fe68b381751e013fbe867817f2001392e2728e4a82e705cc0c581791fdd05ce8258173221d3f567ea819103163f6a7ead88321513f1601a80371ff1315683f9003228a315489144e589ca13a47e24d419a8246d40a28fd482671e040994ff3970243ec92c848724813fc67f88e9302ea3fca7f8c18702e63ad2738cff11ce12e06244923c906b20d45c0923ea187430c8ab5013806a00dc8094b7b87c22dea850c14f2141490e017802b08e202140924ffd9ffa41e291fd149200f05240a69006a47b120c24592469f0356147c050fb890a123492250f9808e011479c50c7a1f63bdc0bd90349ce339c48aa50c3afce43ea814cfdb2d9a41827fecfdb030e3a7a665cec1218e44d20bbcfe902ee3ff2198cccb202a0cc48144ef5a1f240cc0bd8ef4a00b096c10a4ff78c721c02654cca921853fc67fb817703123fc27fbd0d502fa401277ecff71df9471665f8d23078610b48e24fa1809601147d0523b89124bf261bd0ef204e05cc8a04c33986630da918d66f25f213c2619c5c1186652b2872c17b206d40760ad94109dc34074770817b21c948ae0ad9696899b13342984097812e1822669d22b19421414669522b8a0253ba8bdc2672f15413692a904d031645ea912cecb032a401a911d24b0a8242fa344c59b0d11415682a9183030e3c4a790c65930963c847ec468989f61a2442d493d87e624f4c4d521b89f643ca90ac2f3205507be37281eea417167434a51d386365ca28cdc75d0e8a249a5bdc3db16f540968e9919b066a4092903c6f12691477e1f083db17991ee618d87b88f4b158c3d251d187c60f845c351c5859205928a5c1731e5544ce7d590a923f6478400691c4817b02ecc6080bca037406c8e84ebd804e477a755cebd2266063c0bc8eaaa26743ac0ba8ee89d7b432489e81831d793afeba68ebf031e05e47564ebf9d7e432a816d133205a062c0bc8fe8a05b5df48165133a196452c0bf8ffca03744cc0c5901aa3ff47fc816914b030e3bba8ffd8c30316063c7434ebf83063afa691c87507724f4a239c02f08e51d9e3b387611a4547f63a2874b188d2df61f083e316f947e636692d099df1de467751f7a68a539ca6d8ba0917309e43fb47e98dfa0baa3c1c75d0eca320234acf9b0fd2539a316c75d2fbd140e1ed859f0d29138e45c986488bf17ec35f87450cb21d7cc9d8ce7125624a447788e311a25e6431687072f2e1e0c11e845f0a06138c0a887fb11ea2134134826b044147ce491926f26fa24ac47188ef0ec618b4272988aa3db24d49b38354984f0f841ed8c26a3cf1d54c0e51df8dae477a489c5fd0a46244a8f1c7d10395477e22b87552e4d4766b9d8384a3ab1984a6851cd895e12b432f803084ef1b0413b437583e60dd229ec765278e1b1449589292b8223bc468853ca3971de411a9828a38f087c20851c3a78e1ea4366822c8a7b194c29e990aa383196467348ff8d7e1d14371993b2b8224ac49488ef11a2196447f853d8a7a1e0a8aec7512609398e3b5874f283900f637f803c9567398c5595101861e45da508c33f0e26180ca8b833f2d6e28448db46958d2a4f1286ec7452b72539a806c9bb06f53fde7fb817702fa40327fbcff70312437277ed1011dfa45728bed17d222605d4786454788ae151a767c39d157129d653a91fc95673ff475f817b21952ab65598aac9d2f12a4b354ab395663b3c0c48e96a37f0b2416591bea34b43dc817817b1de1369e775902702f643ba123cda7048e469412191d4a37b167c65c4971879a0fb248fc971123e0dfa8cbc6a90d5e12a4ba550cda19a06dc83c516fa2de465c8b451bba33a433c0e1905aa3731f547f251b795723f9a8dacd3d1a82401a8ccc1e913993ed67da9000848f092c1235009a296402419a91249aeb43e490681b5214d33a66ba8ce90565464612c837aa0d300d40198e88a017096410a4fe5810a01f428f4e5fa0d2397a7dacf1d03723f926c4cd89201535be6b790d722ca06d48414f5b8c021d54aa94f439eb6)) (q (ReplayFast.packedGroup 6 0x42de91db268e1efc3e187c708720fb41c490011afe12a4040807d05da46d4a3b438990ea578c2ca84af236d0d0675a9117055b3a1c8c14009800216f4bb9858d00124d4c8b08e0b08de0d0421187bf0f860ab404a91b6855b4d4c7c392bb28da51ecbb982ad2f8a51dcab482eb11ed0ab6a36935328f65dcc34897b328ed002600080090f8e10e2004c00100121fc47b281110f7e344a004c54d06821634bb980010b7a0fb420b87bf0f860024af195d125920434c7183a5010a60b4498846f0db250bc65240099cae0a0c072816523fe189c9e98249189630cc1c48009153a1c141808861055a325c5458a5b09f628ea156ca871306073c1614009954e47fc1248283001202040428479092a126c9fd94d91bd6354c84b4009954e47fc12482832ee611bc12396c9009611f43008ba30db20ab472e8d6d1fe200222a6c3412ee600042de8fe50a2e53641f6856f0db6105c3df87c32d6e46da1a0c7d500010c3e7708705068107b661585be80031f84000830f03da03d4721454b87c20f6c57f441f9f4e42940d990f687071bd481885be83db0c3c0f68383083e2dec77c84c999863a240c18fea897f4d4c8ed927928ed107e1c18df1061e165220ac3f307c220da1c1c42f00010c3e000830f0fe207b407a89e52d820254211801f01ea205ca598e4686674874244921e861f5dcc000935303da0cccbde947722c2153c000947b061e559c10a83332f7a108c0f6891f05ba5dcc9a9845913f21b443aa862122c24bac386811530590cce00093dd00de4d4ca3d8a3503da34fcbb9871508461c3c2988e1f2d6e48fa187c58d000251ec36a8a1d2e260c3c21791a313fa0acc6469199022226ec80a430f800251ec50e86d52ee64f74037830f13fa0acc015802504321c6421183331d2e187453385be8667000469f935328f628d4bb981ed13f24634af2430f80024d4ca3d8a350b1a2874b8984150b7e3fa420a93dd00de4d4ca3d8a35143a1b54bb996b71fcd0b4631f868680130a0cc1682ad022235b466b8008848f44041879003032a3b1a097d477093614c2080c2ed28ed025e93c96a880031f84000858d03da025c65f841707da1b54bb985bf05ba5c4ca0981010e1e60b4b5b801f02223f9a080c6d52ee6395c0e8810102225a3c0b894770a62009c050808708aa107a080c1010c4e0a0c0b291ff04921c0c06c830110c21b5466b8aa328f2152c2bb8d53011204bc6b682b700121ac4ae9848308fa2214187916c825f096c1088a9d08b2360208dc29d17460d7a04bc1ed00021fc40888cd702060254a9687030b1a16fc29c82dd012e1c64387912d119e5ce430491391e7a54dc80b82830a9637d41238d53023604bc9c0962d01ba3c747b581971eed04be24084871f1241740cb92128237335c7eb8333203659d409740978b7e00043f88111003e0254bb98097082e3f9a04bc1ed00020b743f88111022a0254bb985bf012e02eca5a86d3023605de2a684c8823752cc2af92f9315a5b741c04097aa5a2f1416e87f10222045408187032ee614e4141877b07023d6c1af90fb2dba157c26480970236338c700819707a1046e80b8cd700120c0496a88612aae3f5204bccd702063f5c003901b025e2ed44108d37102a2e32000c0010fc10026180938110c220f4025804500123e847c08f26800316fc29c81ed24f2000438c870f11fa025c6f2854d31624124322807f01f2212c20b83ed296e153c81840978e1e1c6438a8383012e291c4818ab30236123412482d0800316fc0f68001170210e40bb952d10e905de1f682830a9e20d42ab87030a722f140bb8a4712062acc727848904920c0443088c70ada175416190ad270105de2a7838324f2476ca3b85950102465a0b9c48b0912356a000c7030b7e07b466b8aa302ee37945c2843907da0a0c81693d910ea12fc124952d0556546c0748d5300024e0423e817318a92e160f68b81882e3a120bbc1ed24f216fc0bb8b8120ca53825c0d0e5087105de20b884b2a5a39c4a8d81770ef6157c83285350e721d541c0835f26e2405c87d8efd048e3fcc5bd90f921861e047ed4aa38af6059a0f6c1ed021a5744964813d010a51b488d8ecb2bc616fc47e87e10a7205c404d80d9004e5dcc381877b0abe41942388b850dea5f2caed8d1307020acc54883bb03fe4dc45bd8b8107a243e485b92fd15464e024bbd0a11db644a48a441ed83da108c0ad81251b5a01b4012802d2bc648fa0f6cecb12ee07b47658d2b082e3994af1824f06f507b676581ed12ef0fb469543d18492090c8cf41ed9d9640d43f081ed0dea578c8ed8595095e16fc1e88fe683db28743f095e303da4c6437c826f05d25c4c9f280cd248507b63f095e32e561b54af181ed06f5098e1318976a2373b2c3f086d324f2574408683a52f761c3cc164dfb9bf62d4a765ceff017a1f84765841722364902921c5bf095a3f9a920ceff2bc6592c2ca91db095e48fe7f385bea2373bfc93c40bda4f202f277fc10d0fe13b2e765807f0106049493c96349d971b5476586030dea49e4ba5807d01f20494be5802b0432446a765cfc1087249e420285bf2bc61dec765855f02be4d1c3064ecbabc6490c76592ef010a01f477f4ffb9ff600fa91ec0fb1b593b2e11b877b07013ad67658eb5031e435a765c17903063b2a90bd2cf08e1133616e84cca3f7) (q (ReplayFast.packedGroup 6 0x72c9ae856f0eba1ed449a9367238515be6858d050ca63592287c6d12e4d134e0a181512105133626681b50352432a266d0770346417a25fcdff1ca641d2229c3250ef6344a0b9c173259a00021e1cd0d2762263c1fb8ace870741641c18f69036641da1c1c1a1033e3cda1a7d1d906fd05ce0b9833328da0b72199d609074907b66948de882e705cc1a781ed257651ec00084232bb21f8421a956506660e0a1c4c0fd25790e0e3f28e3f07060ec4c1c8e0a87071f9471f82371c16155cbe2433380021f84ab284350846114a0f6c34f086e0e0c1a7817300020f0c94280010faa10d4a368efb2b9612fca3d80012bb208549a9935b0a620f142219569234214cca3b864f0eaa10f434681ed13ca035c19991d10712065c0cc8307099a3a2a1c4cc8907120fdc267c3e107c62b4a1c4c3e11b422f5a199cd6d07123bac1998307099b16748c083f70b3e2fca199d00f206e47841998f8b2b3257a225fc001086a114eaec947b2d1e0e1a1e1c00102e60d3c1c184352bb251ec9a98a352dbe1ffc1c3c37b2bba08da1c1c423069f00040b98cbf25860d3c3f095e31c7d0d4e3e387e0869f05cc65f92c900de020cae892c32bc600043ea820d07fe458c18595dd206105ce2178172860f16741a742ff90aa1c14782417385fe00041dc83bd07ce16340b7842d08521f843df85bd0f8652acbe6817325925bbc03e8fe50eaa106c36e4173800205cc9fd807d29b238fa0b9c30702ca4f4c05e95e701b20114164862723fe09243aa86dd09b239e42299439106a5b240b98a9d0e0a2772183cfe50a2e4a1c267853085ff0bfc964807d2bc600041dc83bf079e16842c6842d0faa419c1cd97bd07060d4c9fd87ff060d0d4ebde8387259204f403e95d12bc600041dc83cf0b424fec3ff8e6106a634947e78d55008a0b244a582fc86a7072c1a98b2907862d5a1c1d2c900fa5744961800107722afc0e584bf27f6460496480832586578c1dc83cf0b421ffc1a984cd07065f32266c6f10d7615c225fd23924661e049004387a59204f403e95d12586578c00083b907ce0f3c2d093fb070e039438187ff097e0c1e2ce81cb060e0d4a25fd0bf24aa3c347e588bb23ea011c8d6803320950e1e717922c869f167c5944307a3020fdc37890bd16510bfe00083b9077e0f9c2c6816f02da10b421487d520ce059407297bd0c4e0e1c1cd8a9d05fe14cc41a85310eaa1514123804b01aa0afc37c83071ada0bf217fca9d02ca47fc12486272f7a039400083b927a605bc38183e707525a3c1a780d5057e0bfc42e83f990060fe21e1c6f121790d3e66b91ff04920f0c0e7859d0586335c24591ff1bda011c17e95e9058a0d3a1e1c48b078646041fb82ff10ce228c2cf850c878737b402381a905863b3417e83f721110e6e38687132f990e1e8ff82490c4e5ef49e987030ffe02f402282c905fe21841c3967b0a6620d429887550a8a091c23e84e713910e1e9e980bd059247fc66b8353070a16742fb4385817a4f4c0d681bf1e9239821a9cbf315e6167c730434f9dbe57848044123859202f61e18e6d1e81028625f856f1bb241e2007c99d1c5500060008123001e02841a7923d017a34aa1a7c0010866048caf18311069e1f843e188e4869f0004091800f014248f469540a18002048c08695d1074a0d3c05092c9010a5dcc77f8169247a003c3f08b7b0b7a1f0c2378fe5305a0eec85b86bb03960d4ca049783285e1f0467f8d0086a730cc55387b9155d0d3e388871730590286091810d02e202849648083010a1634bb9800108661084af1830306221f842de87bf0f8611bc5d1942f09690bb6c9991408553390c69542999f760d3c8b54123800210dc0078e850002003c65f858d2dae0a8c14c831108660bb43e182a91746180c6bb9655024637d2176c3110fc1003e2168001800218248fd800f2bc64b0ca0a815d017a49e4016802b004a043cb5480b7010203e41768d7b083a0d4c2de87d50eea24c42379411070a1d54a17973a86a7505401292c324f235ec3f085951cfe0d4c26942ed88520002007c00f000210a4742428195a22bf4c098afa82370da432081ec820341840d38f50801f1824007952d0f861f542de800108521fc408880952ace5dcc08087912e725c945bd900b05da001c87c90131a7a046c15f98b909c237d417e9155243a062c819411b85021332080c00107321824007952d0f861efc3ea85bd083a1fc400f858d2ee624c4741811b070e02040598100870f0254aa190ed1cfa1b6c24d92cf2f89046e07c92bd0a121912007c7e100020e6c1cc841d085218243f88111022a007c2c697730a1e003c3c897250da6135c0bb91270ef60e142af811b242d05de22180b502ee0bb2007c6090fe2007c000839b0732143c20e84290222045436a800f224e1decbf583850abe24cc08dc6413159003e30487f1003e00041cd83990a1e10742148111022a1634bb983870b4237942df952d2fd61dec5e28e83070a18a437a8a11294a0cfc08d80b30e86193c30e8ed7001e001a30ec59d0396460466c87848a1f143c8964609800210d42149145258634aa2b7c1a90346418225fd151214a067c87b4415992610548ef43538b7e1dec1a94389a04e483a187c30f1de900260aa8112800300041c493530b7a458400484230f7e471425f454d81aa630406943898012) (ReplayFast.packedGroup 6 0x10c00a8e3b001d010e389800f074a07b4359858f0e3a16f43f040158e260e9400782cd102d003e0f686030e2600540288053087e003c6e78bb10b3a2a12007c01500a207b421f80b508861c4c1d28ed30a72010c04986030c02113c0768413072612c4027805f0c16014c0c881d506a6003a076c59b0e75024e00a804f00be07b421f805300a202d42218da31caa050404984b108260e4c4ce4093802a07b438983a51da614e4021860b0b4201b400e80b703b5010e0f6843f00a6411c027805f00a2010c05a80391b3e37dc7288e690282090421d862b1b7a1fb200ac0b5088600540768412802b1c4c00a82dd03da1accb1380931a5e066408c8dc281271c4c00a809305ba589c09685c703b707b40c8818f1a760d4c6a4412d8e2607b405a86b30a9213040c88d3b02330d4c2c74093812628946e940938e26024c166983e81270e9400a87130232374c1d2830904b618040f6860309425a4c05a80151b9612e411387130d6a1cfc353809308ca0adc5cd83330b8a0d5c1a98dd082332894184825b047218040f6860309425a4c3438703044e024c08c85d3031e350a08cc6b50d4e0adc83e8119016a00e45158b9b031e19546a1814d09064ddc387409383da180c30086dd0d0d00561d2871303da02d401c84431b9e046416e815f078639a424381db0962386c209849d256a03e4af98539011236cc11c80151b3e011c0a094050259005629c80b50a9e389c00a8e671ca2024cb4184ed1ad5076e1d28713088a12740ed96031a8e111405a83a505ba057c1e18e69090e373c08c8713007218043038e0906920f2cb248e1d029a086403f824f0a4237dc3818049270219f4141821b1c6d086616e86010d4e181c3028219042e04841a88a20879702d42218587079511161d282dd1cb2057c1e18dcf0e2602d43c7863f2c32394422284bb1a8e18a43a14445816a10ec72c8e69090e04640f686ad0c021a9c301871913f611143908845116a142c2738d6b27fa5aa46f08db28f1f396473481ed016a1ab43538e450e42152425d8d470c523ae46c8454983da072c3008603196a194c65b43c39b9e04640f680b50072180430182270d0e0b3425083091c121c0cb498ab70472096c70e8df7029a01242a49381281e1e3c15f8df90785152605a847b090639442a48e58861307b4184474383da0d4c6c8473b83da18043018a41146e194c518471983da180c30089fb1982345c6634713874a178c709470f8972143236ed347016a110c70d86ad0132550c07b82cd2db5182e0f6843f00a60144027873b0c02180c6818ed31b3229dc5328a6914de194c7358bb0859b07b416644df8b0607721e5c6b50c021a9c15b878f04590f0e7048df7058e35aa10dc351043504ae084819f02550aa6039806d0a3107b61d281ed086e1e843ee873f28f6108c703952483db0e943ee80b508861cec359873f0d4e181c1e1849d05ba07b4154960909be1e843ce81db06ae33a4a51807f2cd90aa60f683cb0e7e0aa430586991aad182e16e81ed07860f2caf98071012a371c07c86ad0d6a2484174964915510f2e6c88d6885530b741e180f903da58f415441ed8d661b741e581ed0b1d0f2e05a86030c0a0e942bc8a1505ba0f0c36e870f08f658241a8834b08861acc35384df00721ad4300805f2c560f2c3ce81db056e230438983490c161c563fc88450d451c4e6a5818f1cd1182e05a84430b0e182c0c78d308e1f24fc6e446dd874a0b749a38f8f2ba10f0e1d285790d660f0c2c7463f9cce39642e68dce8c5302d4221810d0c7d0f0e1d282dd0c525824b4687a10fba0f0c2df46298c520b7231fce1b2be118a631480b508861acc0908e1b2be21652314c6b32c7a16521e1c7c70785187608887f08c1349e4b2545f7a5e210c41bd87792bf915be78e81931cdd155e0198eba89a70d4c0008453872a10c2227c1cb14fe194c542434f8faa0d3a0f6c1ed1c660e9221fc07300e24a421e5c3cb1b7e050c6c943cb828205346ca4353887e0f2c2a7835300021d6454a443f86a610a420b800107965a341f5873b0e7e180421f43cb86a61cec20b91dd00010f0e3ba92f0877f36246fd439b8e8a3c821a9c00111be0d3e4d9800085034bc43bd85be82ef1ac435590b882e70c8c2b38b48823705342694001800205cc08d86030d4e180439f86b50d5a0a041e583c502ee5b5c3c89739010201fc346872106a50a0608d828102e61ad439f8001258a557c39d86ad0e7e180c3038dc70772632c32d834e85030f9c000411b8502046c94f8000850300041f3811b02e649e405d827f2669083639e8ac4823700040b9811b2b3e224a0bbd59f0001046e0b980012b3e0c943c8807d02361f843df81771a26129c00081730f2201b4b9c9725089e36720bbc5bd29b1046e0b980012b3e5ce43c896d72e4a0ffca9685a10faa1ffc08d83cf077e0e6c2df84532a0a163495f968f0e865d0436f86f508860a042b78abf1a4a0b242ce8fce82371b4c1ff959f26fe129c21c872100da01fc0408325210205dc1068c4f0ef6185c346811b0fea545a1cdc1730002567cb92952d0faa1c0c3c8807d259201fcb9c96d7178a0ffc2d083cf077e10a42df84530ef654142c692bf2d1e155c7aa87432e820e6c36f86f5106a110c2b781cf157e34946aa8ac9215a3f14974904b1ed23dd43c083c28adf)))) (q (q (ReplayFast.packedGroup 6 0x6e00d8b532b3e2c641ed822b03961d1493893c70f562ca45a7830712360002115d59f16320f6c0e5892b274e08ac583959d13a22d3c0f986c52e361894327865309a62bca115c923255e49bc49588ef12520c440e587452b3e2c641ed875d0daa25d4197831b131a56240008af307de09bc37c97f705ce52dc5a8821f04561ba49be94c1301a245431a8b4f0c9e150c8f38c77168611540798a690111006e5a98add00362c6425981cb11ea2d3c1eb8af307c61d144e9892b274e0bbc5a886e9300e14f4583881b16850f5e5a78add07c61d144e9892324de1b34378862d0ae20fbc2d083d7160e0f94a6688b5231523d656e83e303961ec4366801b163223d457986f10ae24d2c5de48f595ba0f8c0e5874513a624ac477801b16321b4443386f904f210043ff830b27ce0b9c63b97cb043e193c48a8b5089a737145a844b396a6006c48e8b1887af09942598a0316510c1e501830680371f6c56e86cd07ae099c1d487b103961d145cb89d3125614ec594801b03e6134c47a8b07066601d40b48b4f0b2e5edc2518b372f1a2d4247acbad16a217ec37488f5151f128c2c7453b869e280a285c64f0ac6602a236c8d10a76142c5a142318ef61fdc11a92670dfa08c413d846d14aa293c09c94dc8a1f1d5401884510a1d0d1e1a387b895171224ab74a87891205443fd4911922204c2542c1412a3d11ce24a83b10c8211ca4ffc2b31bce37c44ff449f893e2ada53fc02f2d4d29a609b877b0af615724bcc9791e8d184e3098a03283d299e1f3971485231b344e9970b0521297e02793de94b70f942534a5989e622bcc794a3b8d825e22512c66f275a578408e494b8fae252a301c94b0c061f5c6594a158e8a1d74bed46038c06319451d8a25142928ee1f1959f17312856657860318ca0c945938a150b6a328250ac6e30d7e15c450a4603964e0f6c5128caf0d7e1b8c3014a258fbe252a50ed45d03224f1a50ac86f1961252e5938cab0b3a289461a83e1142a2e644a5892324de4abc51d8c6514b232cc50e98ff26fa2fc41778cac94b332ac2ce84030fa232c400095c928d632bc656839b194128ee18d8267322d285661a83e1142a28ec6594a478fa228fe0009774947732ac2ce87d5195e25a44968ca119a6236c518c5ab0fe5285650a8caa944b2c9c6558a25173228bc6598a1598362852517c3eb1457533445a89da944b32ac5938a2507ca28aa512ccab144a28ae6328c1b0e5232ca512d48d17e20f8c655859d0f1e1d6c5128cb3143a481a512c759144e28fa50eccab0b5a2c9a50ad59f18c921ae2d683f507aa21ac1d68923253128469be958694171db438c45b7a81216dca9b49fb8eda15e40f2870f0abe0d14af149dd8cb2385a4ecc3950bed2036a8b868c88572034215486d8e960f542be831b10d9203e40789d493a71b343d449c983320644bab49b3a4e64e848ea499d8ebe23fa138c27504e1006652c8018874b1d14add4227a2de0e9411346758cea0e02428c7f927ce4c62395c3f330fa1cac428494b9732525461a493f8dce485249eceb103523a6a458d773302d1e6e1fb88b0882716cc20946078582181c556444fa4d6113a007c00f0f3505de0078176869f003c1a74933801e48aa490c00f2039247e0079410923b003cad6460d801e1832485c00f31c9240e007911c91fb003c5e148f7801e297a472c00f20cd2066007881891bf003c89c48c7801e3b92460c00f30590dde0078376855f003c15748bb801e35321a1c00f0685032600780c8916b003cac048a9801e325214bc00f052d1cc600787309147003caa0435d801e0d7240dc00f1035221600796a490df003ca804867801e4d8242ec00f2fb1216600796b69093003cbea483d801e5f3a401c00f257d1fe600797128feb003c42c47b9801e5bba3d0c00f23d51e3e00795c68e87003caa94741801e560a39fc00f2a7d1cee007927e8e6f003c96c4729801e237a265c00f09951c6600793d48e27003c97d4555801e155235cc00f0d711c3e00787408dbb1afcc4546b5801e56a233ec7450cf91ace327980a8d5b0c8c7cd8b3c8d4f4df459d467daef6277a32ac723309518fe5aa937c8c570f6c1f18b928c531be4c4b460b801e1cda1e1c3c316d1181e0e18ffc887710ec160460587b6180e7d887230e524a4a300c3e513a5174e0d6909c8adf0f8c2b745c7ab3e2b9a2c3c849125515be1ed8ad48a930fd41fb8bea8a430c741c044b98ebe12e2285c77b2b6d13b657b83f31425136e00795c7282113068bf975889731b84c1a447f96964cc459f443b88762ab2232cc2307e2327a227c24b282d0bfe16084db085a0bfa222c46d145d069686681a503564182113d16f044e46ec6dc9062887706c40e2843a887f2cc427e8b3e887715bc7b544138b6a33521e5c75d0eca2d2a1e1cb3309fa2d021d2c1b123750e4e1c983a5037a06c40e28f4a874b0e4c54790db03723de21c9c393074a404486743a5834a06bc7a94393951e45a21b7c00f06dd0d2661b8f0286670f548b943098de224f216ec7d723710b360b48ba6825b05040964227834a467210dc151200d08661f38efa819702fc06541ed8dd624720edd6f7121504b60d4886e823305144ec40ed88fe282a05ac3e11989024e6d58e8480bf2ae475440438d9a22a200ac24516e5003e1d28015001e058c38993dc802b) (q (ReplayFast.packedGroup 6 0x1dc32f8ab514e627841f48a5c89bf01b403784de8c6b01340298a630b3e134a319c65d14c616c453d4519837e41ba288c053009e445c887854120d908663ef8218876f1dec3f54219935e0862139c051009a013c89942198a22163c28882190b3e16742548a2d0c8e18d210cc8a90a321b4c31983b704e6007c00e817112ca1f644c8869507c608644a448a9876e1974288924e8a3301cc03685110c66280c28c8053009a134c4b2482b80a6013c8bc9087230a22b49cd46d38a2201b46ea46338c6614463ef85108c6b167c00f8273003a05c44b08a230c6a0edc2cf86030eca007403680b704e605a40298051009a28dc23193b3138e0314560818f1ced14463ea834f134616fa1dbc7d5076e14441494633809a013c7ca45118faa298c1db8a990b3a09cc037806d003e0074026807100e605c44ca84a9039e22a44f480c51eed0ede13987d500de01b4029801f003a01340388073076e1b4c2888a6302e22654ac784a914f65eec454864313d21fd406286f5157a118c4158a9a876f1f54522859f04e601bc036801f003a01c40398171132a0ffc026804f1cc10e5e0d58f6c85d3167c93c896084e70ba499a8633079e0e5c17483250c6a1f54037806d009a013c038807304e60edc074938f132a26044c889490ef61ba4366865d0ae118ce94f82e8872f23fc174c6350faa01bc036807100e618cc1e78915132a26044ae82e90ec60e5c4aa8ecf0e960c6c1f796fc922b18cc026804f0f6f105c0744633809a013c48a82e912861f7c1a742e98c6a1f54037806d00e201cc4ca898112ba264437483db0f6e006c4b7895105d218ccc09894892df0f6c31286cb0d8a2584a4d897a8f6f0f6c374876300de01b403880730b3a539c491926f26fa1edc31983f312a124561cb806f003e049474248ff80a223a243dc6e310f514762d287b131b62842182c51d0f690ba613783050df20ba247ac053009e48a485985412469197e207865e90932b7c49c43e9818a014c02683e88cbf197c54f88489057014c026804f1e7e06a47b847eb864a4e3a386c5cf22551a8650189608a43347c3b98a6e872f0144027876f072e1482323c57514bd18d602980510dea545a316c403064a1dd49c74559a79a1eb22a2d25506e64304b4694392445150e372988e8a7b52cc29985310ab21d542a24507822a3dbc0b844d39c96494a228c75906421c3a1cfc3eb29321d5ca06839f24ed0ed61f1893e871b1bc432342bb8dca129427e84f2842316d437780c514b1082e30c870e840b1bfc20489ca8153082c63082050151082e10580a9924602a2105c20b125a02a2105c8db161e082c0e58001140630ec3ea83230a0a1fcc2d58c4084174d7c102c7eb076902a628384d328ba314c3aa80a9140a072c0008a0318761b2ca6d8bd1079e0e34617820b14a209cc0b7816d0576215c0188211040a114470c8bbf0e1a18e424a8ea28a0f134ca2e8c53293630eca6d83db071a567c61744d38b3a167c0e58c3b293662bc6298c61278e0e343ef83232b1e311c3b28b0f163a24e449a88ef26ce526c93c8c4118a605a49e398eb28ba31640c892c115822f621dacb0f24de4abc2698c2f02d60ed2269cb0f299e4df45ec82ef18b112ce2ad8fbd30ce14ba248cd831c061a82236d0b11d4206547ee43f9892254ea1ebc249049a1c221bad0b503663eea183c0ef1b590aa689b8f930342439a149c2a903a10676855819f22b5006e1498b19064a006c5ab886f0339006e1498b19007a168400d830716a24df449a936712a62c1c13ec3ff14b60e54a4683e50c0209f445a89d8860f006c01e85a1060e2d0cc6c893526ce254c5d68b06860f0a4c58c803d19de2bcc3bc801b064a206c58380012b162d3c9f0959f15b90a4e1ed82930c162c1c18387d116ad0c1e3a583db00361afc01e85a112ea1b8cae0862513ea15f43b2876315e60fbc4958b4316a2238c118429380361afc01e85a1039600045d68729203e15c45ab419d807a066e394800080ef15e401f403d80ee2bcc01e8b1907b6006c35f862516ae101c01e8b1907b6006c35f807715e618945ab819b28d62d420cdc01b00ee2bcc373803d16320f6c35f897312de18945ab87d10396117c59b4077807a2c6400d86bf12ea01dc56e82672eea2d5c371804307de06745839273066624ac491816911c60a4c0cd8b508527605c1189710833b006cbba8b5700ee2b7401e8b190dc6010c1f7819d23962d420cec31d10de5dd45ab8763003601dc56e803d16321b8c02183ef07b6072c47f83071686277c3bd8c8480ef5dd403b83eb0606006c381840521a653347e08dad01de55da03bc077160d066ec7a95c280ef1d2c01e8b1907b6006c35f97752fee2d5c5a8901f0ec6254cae0807703960e740cd864f0ca22d3c3a78cf51501066e00d86bf23e62cda03bc01b12a624ac47789290e9600f458c831b0cb211b201ed59f00362b741f1807716ae100c3e8946b03962d4418386e12382277c17882f3043e00f4579407780ee24740e5407780362b741f183a90d7e25d43a28a150f520fbc183892b125a4c84471882b00ee2bcca468b0714062ca40568a6102d2066c0ce81470a0e07641fc883280ef2b741f1801b0d7e1d143d4892b10a60a4c1eb807706ea2ca2173d0990b21006e5a9801b0faa2d5a00dcb530fb6006a115d1232461) (ReplayFast.packedGroup 6 0x1f5c5f647d3a3da2c72396c7cf17c61cfc3968be90e8a1f4c5ee8a032ff616845f68bdf0eba60cc49c893711c62344bc0988717c91f4e3e78be30e7e1cb45f494810b32141449589230d0a49bc509877717be316c5f686fb04ee16ac57547cf8aea563c2dc879f896622d429e472d8e5a2f8c39f87d317da1d743a2958f17ba2bac363892324de603c5ef4773a9322dba396c72d0faa2fb23a6c91b16dd1cb639f875d0e8a1d3449b893511a24d9ca408bdd310e1cb23a6c73f18b62f7a3a0d1ed31b51cfe5f587dd17d61cfc5f487d117da2bac1ce876f0d7e1b8c5f185ad17be140438c831d179a1d2c3a08a130ec6477cae0474197be1f445f68be315d616b43a0991117c91d06575944f1cc62f742b198a68e7f1f6c5f5472d9b6a2f92056c16f015902c605e81c520ad01ce05880728da7065c7ef46a1959620bc7f7469f8e861fc2345cdc50f3e3eba341d22f211e45a233dc24f23210dde18e87592d1a5ae41bb465f9eea17247bc465d872a60a41bd877b2d19192e1f189d28c8f1694991950d26f9190eba7892a8c6b1dd4c1440c98af205640644633a7ce163a316d52d13fd182637898f88b771d0439f458bae2e16442c7870f014600722adc8d1310d151e93c816f1fda0072295c759231d141e1348332803b00742834451803a1142118c01d0461143e00e850e84e300741384521803a290a28fc01d0e59146e00e85468a23007433d44df803a413a26dc01d224d134e00e90ec866f007419b445f803a39220f1c01d03c5113600e868a883700743a643e9803a27c21e9c01d140d0ede00e96ce86cf00744c24321803a4b9218bc01d0d050ba600e8a6c8527007452b4273803a293a10cc01d1495074600e8320815b00745144089803a5a1203cc01d0d3d01ce00e8a2080e300749bc406f803a2862036c01d142d014e00e8856806300740184051803a0222027c4cb0a29013602692350baa48ba026c5cb324500f6916908f22cd007ebba877515de637459d801f00431f4459f401f8dce1f5c3a286bf007a167463587a70ace24ac4948b3511de23445dd401d809a014c00e801f0042259405684d280471404541401f803e0084011801b0b3a08644c4896d003a074401f82930a022592011c5a1004201bc036807100e616ec4b28995004208644c4801f12da636449a936712a625543ac86bf0eca1b943ee89910e8a15c436383e312c2252448d918f12f5007e4d18773004201bc036807100e626444ca801f12ba0ffc1db401f8eba00844a6895107a6206c4aa401d809e179c0278021043201b4039801d12a209ccac7851a803b01b403982190a3602b4011804f003a0144026958f00f20bc400f40ad8042167c350401f804201bc038806d00e626544b68765003e1afc27c80ac84e70084037807100da01cc011899512da1d9400f86bf003a13e4028804d05ca0bc4056c65d10f5008e3eb804e803f008410c8988803b007c011801d1401008e011806f00da07742f9802280ef1b9422f402380de007c01181251701008e1ff802112ba008c1f583db05d2107421082728047105c036801d256634aa010c023015a01bc036802103ba01dc00f801d062e4acc26f81250f7e1e3a18bc023015a008403b9467042f1f4400040ad80420744010804f843201b4039851e8047007c00e817100de01b401081dd009a013c074807704321f1c2df89a30fc1008603b85e3015a0864037806d003e0074011807100e614440b88021016e137c092954507ca523422c82d7062e085c1a683ff0871085e037801f003a01b405b84df08a60492010c077015a144400f858d003a05c43ee85e7043201bc036802100e201cc20d949b0d220fa4092852d09b60f9418f844d2566085cab4835706ce5142226c01f003a02b47a2851087d30fa4056821900de01b4029805100e201cca59935b089a192c32183e70fea4a0c3804511809a013c07486092069137e00f801d10ea05c4226c04d009e21d465f83b907090fa62dd80768527014c027922324a902b62f5807780a6013c03b855b00de01b400f801d009a02b40ee894302e20a4c0368073043202b428f806f03ba014c02780770ab620ac0e78a65089a2932056c077043201b40398a030a3617d45018073043201b428d83e909be1134511801d016e01dc00f804d009e108c16688f50a2241bc7538171015a567c4d2451180ee014c02681bf2a91113603b8053003e0074026804f089a25e42a08fc7036606fc8888a0111e9137e1f48073043201b4501851b00a6013c03b855b003e00740268a27149229cc4bc84fd1f9a03140d981bf139e445440390d087d308645018053009e01dc2ad863307d2252c5248a730a4213f42cf86850f9e29da1f4c053009e01dc2ad86330b6218b4507816b140616c451180770b3e007400f81710a210a4e316863280ef280c1f4801f003a013c026894302e218b4039821900da146c03b84df003a02dc14985290c8e18d432e8c5085270074027804d00da02dc76c407780ee01bc039829289bf01dc037807309be0a4e2c587730525137e027804d00ee29041f48943003e00740b88219147a01b405b806f00e63e5476c852b09b6191c3ad8603007e146c51186bf0e8a16c452286e52b82064445643e980de01b42f881dc80ef013c02684df1286266c00f801d02e208642c182931a3e))) (q (ReplayFast.packedGroup 6 0x38c402a96f51c5a125c51a803b1b8203e405cc1871a71019e2ff85fb002a37bc1128847256200ac712802702ae016471885f91bb63efc1418067091212347168e3d00f209846fe80b9051634e2033c5ff0bf600546f78225108e4ac42fc8ddb1f7e009c032884f119a21346be8035005638940ab804900aa1fec06b844d1c7a19ac17b806680cb00ac712802706da0d843dc402b804e0d947118157002a37bc02c8e310bfe17f42fd85f9090a00ac6be810b029e090411e8e3d1bfa112444b888f109a243c11482cb1aba097c24a8e2908d214e409d402b80b238c4242802706ca388c00a8def0bfe17ec0328897109a0894114823d057e0b2c6fe8d5d01e2506c6d4817b1bf234e2013c0151bde016471885ff0bf6383c11f8225108e2114013814b1c49009e70780151bde08fc2ff85fb044a211c02c8e31109e23340a68e3d02a635f4a6592b102fe376cb53802f2d0e186c015802704b6553c55d927902e221bc3fa96c70dea4f420bfc5ff0bf20cd4101415380b238c470785ff0bf600546f7823f044a213c466814d1c7a042c0a9814f1c4a049424d8431068e096c30d876f0f31053e2ff85fb002a37bc1128847108a0164718814b8bfa17e4529401580b238c42fe85f906d20dc41bc8e0f002a1ee471284850892225c444814d1c7a082c1b4801502a6042c2188124802b0da4707837906e201647188d7d2996052c43888f3002a38940a68e3d310219dc6ed414d8bf617e43c0824d091a19b200ac05906d20dc41bc94cb1afa383c71885fd0bf2121422488971116210440e8014829735f470785f9102a4ac400ac0151bb60d7c3aa870e80cb17f42fc844880b301946e08059028f35f409fc18b1c69019e2198dfc80cb016403287591146532a032c0591afa01542ff85f9027e38f41b38dfd028e222c0328e250a4e019c4518ddb07a2383c19a8203107e4b1a0a3c13f1c7a01646be85f9103a210c0a68da9028e389429380671146376c00a8e0e828f0444aa68e291c1614e42fe85fb00ca11ec44e413f828e01646be814b1c4a0194447814d121e36a409f8e0a829b05fc71a414b8bfe17ec29388a31c1e09341128def06e205261bc870e828f01646be85f9108e213c40a92b1108a22440328e250a4e38d44518e0f002a376c0338e3d027e382c0bf8da8827f17f42fd85390aa638a4240846880cf12641b396a71576096c01781e9076e357cb43406582b217f42fc844908962f1c3518479090e12c47168e291c7a17bc07e96b30aa60c5c8b0405980b222147078159047e019202cd5e302b217fc2fd805910020894032cdef06f2183202cc885065e383c6db805580aa37040a3814f029a05046be8e311c1e22146cb405580ca17fc2fd85f900aa38c40a5814502a235f46cb8e0f06d237bc11288472562578c197834d0291015602c805500ca17fc2fe85fb00ce365c09f81431afa383c3ec8def044a211c95887871b5204243f3882b8122023c403cd5d2a5a34e23c3c5ff0bf251b447087868fb3019c6cb81431c1e04fc6be813d06d618323c3c32f0293080c6ed406780b2015403285ff0bfa17ec3c38d5d00ce040c088810b1b5235f404881490fce383c42383690f5f08946f7406780ce019409e85ff0bfa17ecade954d25e614e471484691142213411287d88f0f019c032813d0bfa17ec07787af2b7a553497985391c5211a4450884d0f0e1f666f7836906e2383c1ae81491af91ebe01280d08f0f17fc2fd82248ee71f442df4771a0823f740e08f248e7f484485281c11f4d1c56c2e818b032e4542389c07d0f211af635e8713035606bc750952d1e751c4e4d8952d1e051af68b4907b1d860704a968f6c8d371cf41a2891e87431d443b6891f0742282c1a284388d0b44240ddc685037606dc79d46859ea607048314561a20a068c0d68f4e8abb15842ae4665916a0d742ae45818ef21c4a279c81b083113be2d48599060a1c8ca1a44c58d8216bc3b2887b266224e447186dd0496129437288af09e60374277845d00964c84262893526ce16641828581133215a438a4655925624e432a936e8cc7101cc13453d8e0610621bec4890a7e2442021c3f500850cf646d9460867312ccaf1853c83fb1af43d7892910d224ac42993a7063607f41338d3306724754c84833d0cc6199475742218442213434d427786f650ac1be42058fae081413b97ed18f909de3ea8599040a09dc39f85052fda10243e88c8129021a144968a1311b651ac2d087f28e7f0814bf68c7e84ef5fb458b82058fae09dc8f182770fa21f5419185050b321b2c59085a7039e64445418c91079e18ac36c820484ef1f54be182770fae1cfa13bc7450fae1bfc25884a50e9a2a9c64384b714261dc413b892b0d8d1cfe39f8c748e9b1d142b3874c8e7f520449688db0e8a166425885670e7e1d362d194348e7f170458a85a70bae1f54553472d8e7e1f645f1872d17c2169c575473f8ee61f645f1859d0e7e1d14212832f0e5a2f842b38761138226f42ec85d703aa075c3a6892911a21e1c991824d18111d363ec8be30b3a1cfc3a2842529025174a4e8bdd0e9a2f923b9c7d917c6167439f8745084a1cb45f088d711aa23449b3932328ba5274327877317c910963968be10e7e1f645f18567179a2bac2d381cf08491fae2ce94528fb31f643ef8be88fb31cb45758be10fa6) (q (ReplayFast.packedGroup 6 0xc24b80151b2e011c2ff85fd0bf213448968da9021205e46e0815b16e2022497094f91bb608e4045828300250036001800b1c4a00546cb8035006e00cc02d805d00ae35f46ed8d3916e2370402485291c6238d42e880611c99000e0018d7d1c6a00340c58dc08007000c718800b0a523892006c0031c62058c01d8d39001a15d46b0403b800638c40058e251c6a14a4013c1951af900360018e31001638942948d7d006a126471680151b2e011c02a83b72a5a08e46ae80df287238a423e80c100c9000e71680151b2e158c01d8dc1000601a40138105021204a46be8da9001a38d2013c03b1b82000c00a8d9700ce38b401d8dc10006018c0138d7d2a5a01ae69c81951c69009e71a856300d2122400a8d9700aa173c0068da9036635741d580151b2e011c2ff85fd0fc654b4013400d8b9e056c244805528da0cbc006856c80d3002c71280151b2e00d401b80331afa376c69c80f52a5a35740d98da928da0434b6080950a5a0a4c10384de80cf35740df84231c45000e01d8dc11c5a019c6be815b091200546cb80551c6a173c0348003021236a4a36832f001a15b429f8e390bd6006a006c5cf0912002c71280151b2e011c02a88c3118a23244878805113e0034714848f00d602246ac8d3901ae03ec07784bd26ea37f46ae850d05ea5f5a035c8cb108222f400a8d97008e01542ff85f9047201ac10180eb1bb6095c6fe40699c5a38d42e78489002a365c031964280cf002c71280151b2e018400a8d970912240441488bd00ce173c71a406780aa15b201dc0151b2e00ec0d38d5d1c6a54b40c78d3880c7002c712801500c2365a01dce2d0baa12240058e25002a365c01d80618a721504a1c8e28807700546cb8055122100362fe85fb0a8211a2005c5fd0bf2002c0068a531c61003600585fd0bf211240308e2d093a018c6e0816301fa014411c800d1afa121c23d803b1c7a38a4423851f182a4ac4707817f1bb5012600a80491b2d018e006814680c3002c2fe85f9178d003600585fd0bf2003471e848708910166466884e801b002c2fe85f9089212840af85ff0bf201a4031848308f638b471480791bfa00346e0803b01fa211c0288c152562376c1018201065e0a0c145838b1a71003600a8d97001a01260cf81a7005736a4b6f8d5c801b128402a800d1aba03cc02c8801106607642e08508801b057c03c8dfd094200546cb802b06422adc707800d1bdd00ae2ff85fb01f234e40158def058e203c111402b81f234e400a8d9700aa1904b6e8de3005e14e41d882bf1e6a04c2005c039002a365c44b888f109a20240158dc1001611e403484850906121c23d8e311c5a38f471480491bfa01846be805901e603e46ae8d39034e275415f82c71bde5b7401783b080c3207c00a8d97008e17fc2fe810500ce1f8c0d3808b0b0a357202cc5ff0bf6057c55b87ae8093002c2438e3d090638b42428e310056370403c815f028d002e0158dc1111e207c44b8841111600e400a8d9700b2002c06b80610119002e0388d7d0072222c0058e31002a365c023805500d601246fe8249047a092c1218e0f1bde38f46ed861906d622ea024c0151b2e011c02a888b007201ac11c800b1c6201c46be815f0056370402c888f103e0fa471680491aba03c49fd808d950a36a2024c00b1c6201c46be815f00563704447890f00720194714804901ee34e40c78e3480cb17f42fd806480e300e4445802b1b820164447881f00cf00546648d9680cb139c2334059802a365c0238055033e069c0d48da91aba388c1ac8dfd01ce01ac124823d1c1e0d8c6f7400b805637040a385fb002a365c447890f00ce38a401c888b0056370402c8da9103e202444b88891082011c02a806500fa0574707814d1c7a01840358245047e09246ed8def1bfa079c32083b105b20afc16d8e231aba06a44f7800b018d019e2a08f5680c317fc2fc806101ce03846fe8d390f221a6414182011bb50196447802b1b8201646d485630886551202cc81f002a365c02a812a8057225c426803b005501264458897002a365c02380550bf6124c30a823900d603ac6fe8d8b04ae37bc2b98dda807717ec2428483090e11ec7188e2d1c7a38a40b180fd093e30546f7823b1bb500ae4478039002a365c02385ff0bfa00ac6be81050fc600ec6d480491a72023495d8d5c809300ac445881d002a365c6be85fd0072223c02385ff020a1f8c7e1803b1b520154a9688931aba01240b08e0f066a376c1518dfd049203740354049807636a4b6084b12a5a357422185fd0bf235842e08d271c6217942f78e391c5a037c223403b9afa05ec04888068057223c01c80151b2e011c2ff85fd0056040c08687e3105636a2015c03902b6222c092802b1c6217c401d402b8072056c4458125005638e42f5803a8057211446280151b2e015429f802b0ad900ee00a8d97008e01546d6923d01ae37f403582490486383c1a68dda805717040ad85c927ba38b2013c08f1a71005600a8def004e055c0158e2500ca35f401d8239048208f471e8dfd00e203ec07b80b91b8100ee0328d7d006a00ac7128027002a37bc02480591c6201542ff85fb044a2004426806704b2042c6fe803b1c5a1224ab787fb1a72037ca968d5c8077125c07f803a8217009c03382590bfe17ec00a8def044a20040328d7d006a00ac712804900b2) (ReplayFast.packedGroup 6 0xd3c188842d01261c7c38b87d50e361c44210843306160c4c18a85150172057c29487c1077634ac26c806d0c2a0434964885900d2163cb8b821905d21e84aec8bf525c6017c01e868313ee31443158b950082194c50983f317ed00f626c85c509ca173401e912f1eee26a41658bee826315ec2bb806c809b01348b28b6722d104b65b4801b0b4a2d22095c10d1dfe27f2094d20f215206fc7d541259d3e3bcc2a08ef68247627485741198eba60cc3a2855b126d042e3c686d70b6d04263ae852b3065041607589ea820703aca1b40ff84ce0cca07ec75928ea1d6407e8271024214ca07ec6db056a0ae410780b3052503ee3a28937126a23449b3948109fd03de29c85dc81e71dac078c5470e3103ae254851b0b125022070d2dd04ea09cc1c040df8182048c0b240cba39247a41638fb8805b0fac01640c78e2a40ba060cd23197d02e638b8902815f0d0c15040698eaa01a2056c7390d35027e3a390e880a7014c056409d880e18d204bc5e90711024619497fe811f1d7c519408d8196031a03cc775235501c637791f280d75764ba1838680d31154288981c80cf0f54591406580ca2c4433f8c3080cb018441b83f315d1018e8e6859680c30fd41fb842480bb22cc806405b8662269a02bc735204101562a4846480a31cfc3b881931e0639d40e08ea08093070c0e28f3880830f8c116403b87b60f8c5c84015812e0052016c453072a45d2015c575096500560208015005622d48368eb721b234ac016832f06a20d2c87090f500760144755828b025a441c17093eb222609140708141008e00ccb3b8489222e0124463405185b64c22024c24501c205040238033051659dc096847d0916441c887911905c21544239403b802a00ac695802d069643d41a890e1065e3adc45a90e30092445c46381e120da091486c80e10282011c0289113007611f4241910f221a1544a1c4051893a17b43984049a0da438c1228eb721b203840a080470066012488980f327d60afc44a88010fda11e406893eb0052027c04e8050809307841228489007708844df82bf261243aa016c0151d6e43640708d2b005600cc0168029004a027c04e9415024a43d4042815f222e00ec02488b520da0504023854d00a2444c2ea923b01da14e4237910e80a3011c39885c101da443c1d184710a720a9431c92fd0d721214ab6910c809300ac00a8d2b005a0094a0a90f5007604940af911700fa021404f8eb721b222d4836814100923aac2a682bf05c20b8c6d28da721c20a2c27485c10baa1cc4889404985b6034a01dc23f048a092487190e112b243aa016c02b005a049403e80d0805b0054028910d0b22161488990d90092445c2ea802b021e00b475b80e1116a41b401980d100aa020429680ed0076443a028c0150b0a444c86c8049222e1754244802b021e3adc07088b520da00cc22184bb00a20154b7388b680ab34ac00a934f1d5610a412490f480a3444c88b84890a1a1c0c9a780d11d02020403f88fd27fe1a42024c5911a5600ac46385e30f160d4a00ac0150082177a01dc55508dd005601580150092578c1a2803b2bc61d640a44049802a00ec015842f1b4a01540848057055a051402484291d7e01444f78ecd104e207c43b883307221df402d81d9085a337202dc5c106a63c52024c04908523afa02bc03b002a10bc01584291d7e012401d8015085e00ac02a8ff9085a3374755820d06ba1cd40af81091b4a3afc4f78a71104e0cbc432812500ae0afc16f82f9050625c202bc025323226ea028c015085a00ec00a842f005601540238ebf028604246d289ef104a20844028049011e05d440f8a8b22fa014402b8033104e21947558cdd263e59f408c8301096245dc381863080a303cc1a889592bc23374141829b27ce59a405788e522e212c43794049848a092402b89591d5500560158d2b01de017487e88b50092050c6d685c10bd617cc2f8843700a200541f0805a80bb10d4695403b8056197401d4015a1fa012400a81811ef6483a01dc02b007634acaf1842906f500ee01595e301de056c01d8dad024a17042f585f30be210bc21b802500a2012406781451d6652e45bd805ba41e488490e81b506f9015e89281751db901567528175210901467898181243d01267528181215101060778df2807703bc0ad87c5024a009419694e3019d00ae43a802b085e3be479481811d2900ae7fa8eb703263be42178874804f08f49da40159d4a3ba475b8f0114e23bba009d71708a100361a8988080171c0c8af400380a200ec7188063002a365c0098d7d020a0034001800b1c4a011c2ff85fd0056010441087e7004e022c9708d388057000c00a8d97009237042f48e39038206dc0154051802635f40058e250006233c035403b807634e4013ce350026009a01dc0131afa000c01d85ef027e370201dc0030016233c7124013801638942948e311c6a004c69c803b031e370201dc00b1c4a38d40098d39007636a40318003092e01542ff85fb0bf203f40ad946d1c1a01441978e390472170c02b8ddb040620e44218801117a15b42468e3d236208ec6f740578472018c00680151b2e011c02a825b04b2095c71e8e0f1bfa038c099403b80c600340058e250006125c00a8d97008e17fc2fe810902f2023c6e087e7104201040db81b31c7235742f487308027002c7128e35001a))))) (q (q (q (ReplayFast.packedGroup 6 0x88c01f914d09522a9c004801f16261d3400d4009895e0afc06a84ad09521abc2d880c51f9a16343df87c71eb201ec4b1968d1ee651dc0978531086a021c24786450011005600a812710e906d62ce8cb8829f1cf43c5814e834b07041cb419d84f2516a0c3c179032204020c1c8b51cc1049e45a812682b701ec6c2870502b6060c7b081b51b61060e0df81b920e1056e6c2807b0e0a0dd40c34159834a067487f4153a53a4cca033c0671621044e742869f197d02de853920d037e3ea2031c1390b2e07c4031404f87922dec18189fe805b0faca66802d0faa16fc1f5937f06221abc6f38eff0b2d00b61f584ab07d608240cf8395005a17dc21183eb0622013c6f894cd0fb61b54095834f0b2d013e1f5802d062253340cf87d50426083c3ed86d5053a3bfc6fc85bf1286006c40c87792a72013c39092b509b5013e34696210102013c05b402da99a5c0c2028fc1005901e60ad815280af42c4859811300f2280cb608ea108da066402b41138d7a42c40c7907a815f0434b4e80918b1e21fca094079827e418ca9681831d41015e852810d28da0f94b4e40198fae101c3ba946b054634243e887d5054a0e4c04880792d1a536416a8085010604f416e8e1508ea1a3c08989f31eaa381466887e500ae0a0c3f88159015e0b0c07281bd282e4e0400c82fe80f3101ca3587750726024403c82ad064a344c9aa42ad880e0e4c68486b10d4a1fc40ac83ed085a10a415b89f306f501e6a0a8078854b226ca09822682b30e4c3f8843a8227101ca3587d10eea1f54089808505ba056434792e8854751ec21a800909690a8615086e30d7e1d045788bd30b5a18143a583e10ae21cb448e828e85430d54491926f0d7e1b8c150872d0c0a2bc49988aee85430a8c3ee959f05410a8e60587d300350a863d882a305422bc2151c355124649bc35f86e3163a2df460785710b6a2ff2150cafd15de47b499842938dfe1bec60e428f8f52248c9378b1d1256238c4fa94cf26fa0fbc60788b919ed0a3682d81831d390a2e05f89451355097e7bb81271eba22d48a540d384be062c5d940adaa5a034ca09945b1a5621d403e80ad079909d600a812684e70c94205837e84bf3c740bc8f1a84b748940c5818f1d2508b6085822c84b3096412d8ee305123b5212dc28f051a465212cd1a723ae0a2c778425780021352129c1ef18cd093e25784ad0445093660f8bc884870d4c5014241aaaa3db211fca8d177908f65718b1f161a0c6c5e7423b895e12b4139870e847332fc20b93d2845313ec37784ee802f1b2c2cc8016844709cc437420786360fd41d741bb89222afc3868e60832706ec83b8f69037e450a07fc87f0b1d02d603a8b5e803f03fc00f8001016a0d4c515401f803e02d607f87c8803f03fc0e5859d003e2b94936892b11c65dd40c9401f840e03fc0e5859d0d7e262c4c78d09003e5dd4acf8a2f0dbe140457d8b210a9602a42ac8a83063609a48158e17091a075c0ea8333276202d2103c0ff0396167435f820716d6101c00f97750a02168c57d8b4b076a23c440d8ae502d202a4acf85071641081e07f87030f621f8207fc0ff0e9602a43a48b5d0e4a1f5c5b586e329362cc459f843f0b3e206c5a5847f0b5e24e499088af11c65ea4986926b15ca511c57d40ff8fae2dac07f8207079e0f94c9d80a9124649bc111847e840f03fc3eb8b6b2b3e09f4253929f15ca02a435b927311f2248c20d8b4b24de5c5c2d098d881ff1c0c3eb86bf16d62c841ed993b0c4a24ac4918afb24de08a4103823901fe05a4acb847e84731014181826f13fe54b417598b308fd081e202842907da5fdc5b1937d08fe168447c95970ef61aa4357820706fe04e446042298fae1afc5908b6b07b6189457d86e304162d8c2fd937d0b4208a41f58ae5151e61ea114c7d716d61afc1ed862515f6082c5b187630bf6101447786e3299a197410f98050c5e3774a238ae530f613ac59f4223865e14f2110c3f710920e32106c3db074d07260c881c884170e5418e8779080a5e1a103c327022a0862101cd67006106ae0d5907e840342748a181ab240506560ca85d50b9a3f420f7c2050e59057e1ed864905a503fe19180a915ca1afc07f40cb82be032a0f4c2cd0d0a14647af41e78dfe196a0d0d1050ac243c40d08f9e83c3363c0f08d8d0e0a48140d490a283c342440d491ce83b3133487897512285068e0d681a31e9906f67c881bd038a06c47b341bd9f3206b489f41bb9b0e069c2e941b7899644b20cfd68d299906567e685cb1f91064e3618afb03de2cfa0c3d10b22061c14873418183020b2481241819f4a3cb419a8f8482ff00e44d641638b0643020b0cfe1034e3caa0afd1bf1f1a0b147cc415d84a6093c1ab415382be136a0a7ca0b0ed2136a0a6c5790eda079445a855e82974ab4c4489688293167400d4147925224dca24414181ba09240a0414594fe5a1a0a1c7031fc905061649416827f06ec0e181c5037a3cba099d23703823eda098c5e927b9043ec7b810f03123ddc89782c72279043e8119019058e3caa05ccf9513923f7a034d7591a8a3c640d584c080bf4b0ca0a810f078d0106aec9566807b0c543ed8437085a1f7c3ea871f069e00f426d8dd52f7a1e7a01ec7db0fbe00f421b834f062210b404984210262006cb468227021a5c5cb4e95d900a500f621b87db0fbe) (q (ReplayFast.packedGroup 6 0x7fc89a92ff2a5a5a34c9a404188422db4219809325de5a3474880a106f61de402092c902ba08da02cc7030506082c0f1805907c6010c17980af03ea48848f08437084216448ac96d51f2d07d62cf8a03199d02be0f18417085e10b40de955f1d5602bc0b2405980860a0c36181f50c56189414181f50c56010c38181e307ee0164054881b011e088463d41f984161f220fac0430e0609f405483dd03c60fdc02cc2650dce0bcc36192730e964f8449582912fb64c3c47181f503f21d8c167897d0e1636bc02c82248087082c021872d18461c0c1f181e304fa0a8410884190395084638185ad0b3a073c0118c068087082c61186e30e06010c0f1420b880e56c439480010d86101cad881cb04161ca405483df1c2224ac4718775180e627c32793a71a120a4c53c8c190bf61b7c3aa93f30e762fe4c1b872c84171dd4141820b04221e3c315421187be02a2105c4072b62082c5d6820f800251aa105c7290416099437382f3080e56c40e586c30e0602a43a593e11c220a4449581f311c625f42a1988d18f6078c32795b10152072c6708ca70dae00040e7862326aa006497c8ffb1119082e39480a90e0625040f1420984163714c6880a8839b09a41f986f11075023e0478b4b0422104c67e408f8412072c5a5820f06461afc0e68cd50dca084467e860519020a3c391874923fa603c679948d1272526c04788af0576180a108c209176d073610481cb07c20f8c05481cd175d083e10487df039508265a5859d039e33542d5820919020f6c60d8cfd0faa008e19186bf004508265a58209181e33542d585c1041e103c127420f841e24d4111821284132d2c1048923255e0b4c640892d11b649bcc7f8cfd0eea1e3c2e080012b920c8cc738cd4841316741088c8107e208244cf80a88423084481e80a88423167410840a5814a0b4a14ec775193109762d69506849f1dd4a57835325ea0002106c6e30c0907361278b4b039a33543eb8cfd08260834607948d19763202106cb4b041a0aa2127c2a3053a0fac2e0824f033e2d2c254825d054a179c72b952d2e8a0f6c154c27d19010a962fa85932dbe3e52151c6030d961f7c3eb832319fa1b8c5a586052b3e320214ec5e3140509761f5859f0c0603f650185e301f9093e0e587d719fa0c4419186bf0606303c3738b4b0c0a32042109458844752341f080a884274d9c9e38cf3286e0cec301420f969633f49be94cf041e33da108d45d24da33cc16b8bae841f0bbc60742098b3a0f6c936945d29b62ebc679891b0c0508163aa8a2483e353ec00d41e3803e0c8a0e0c5670e8a1d340e08b61165a628c0858b58838350944f68b2f02162d6a0d1c27f1472078a0cec2a90346432415481a303723d9a097c567003e05ca047cb4b181e031466a407b833a504c1e640099626023c0048c7100f631b43ed8c6f0e8a1d740978a1318c61bbc2da81f12b8219bc3628c68825f04bc301881b0ef60024638807b18da1f6c63787450eba1ba4631980f038224e449b864f11de2344adb85b9000107060978603011e0024638807b18da1f6c63787450eba16d4c0786952b8224ec34b86cd10622e2418881c109f21e6c396840510a107060048c710b6a206c03d8c6d0c5239fc39680610b2a23e4062821102d244ec633412f811e0024638807b18da1f6c63787450eba16cc0e0864f025e284c374937d2b8224e435d8697115e318c23192a109ee13e463b80c50e5904be0e0864f001231c403d8c6d0fb631bc3ae812e8383002463885b3011e01ec63687db18de1d143ae8209142608143378c690d8a57043778c62811f0024638807b18da1f6c63787450eba2c4c0e086030b66023c1048a13040a19bc6348bad184a0f7c5c497f70e5a1bc4c17825d0f0908260048c710c22318a102c00918e21d7403d8c6d025f07c4631408f811e284c5d6812e811f01ec6368205001231c458981c10c0616cc3ed8c6f0e8a1d745048a0d26fa24dc46887df18ce159c104808f0fd508263018c67001231c458985b30d024df2102c64f001231c458981c10c0601ec63687db18de1d74998893911de07c45098463300a194c10f8c690da2479c22a82050e5a10141858c7705ca1f7c398420588c64cc449c88af0dde16cc06284f70fbe128c89841f18ef23714bee833f2df61cb20e0c81b025f0f84612407b825e2c4c3058c2507c201ec3ee8c6680f7002463885ad184a1d2c37186bf0f5221f4ae089f51256180c3b183ef00c2238c03d412f962631bc0048c710eba318cc07893526ce0704301881b025d07060048c7118de1d74631980f126a4d9c49c88ef30ca284c5d6812f92a63092043d45d1b4224acb419532807f16a4905400980121f5c63340098fa231bc00486030ace17043ea8729000200fa004c7d518da002498e403f8c06318c63385a318da2a9c28b803f24ad01ee1188a1280131f5c38184a90d5e021c03d872d03de318c00484092b69021e38186af162a643c004407b825e12a403d808718c504be3818c750cc60022043c703229a12a4553807b0b32021c639803f24aa15142b38c7a810f1abcc87407b895e0afc06a8703229a12a45538009018a16ac2de8fcc801345342548aa7095e002463e8603162e166410281ef018a03547e5400989522a9c25684a300121cb412981ef0b46093c63784b72e22284a004c4af095a) (ReplayFast.packedGroup 6 0xf3c3d6892b2642130c22195453122160c5a2866103c502ae27e86bf114a4d9c261894728ba110c055406d8056180c27e86bf0b3e01b448288a526ce130c955894728ba110c56d80ab960a1d5c5a2406d8c0600ac2c784af09fa1afc36e93650c9e0bc40368af110f2461c097406d8056180c27e86bf00da2c1405583db07c604be58b959f15b502ae3ac859f094a1eb490e892b2642130c26392ab0886029c56d8f070a6d01b601584fd0b3e1abc35b86a9094a1afc19783e112a6487449593210986131c9558443014e2b6ca018ab106be105cb96405380561b94381801b0b7e1404029896b12ce2d3435f8a811406180c28b82291a6a166472d81e30caa0e7499088af11c65ea490492ad09864aac7ec936507ae49ac0a880e3090e505a029c02b0036140438185a300a6280c28b86bf0e921d2c3a281e3073a48240368b3316be16640558905121a22949b388db029502ae5888993132e3f649b2864f29322b9c34482f7071d01b628098db098a24e449a8b2b1602238c9b38fd90c9e16749368063a9322b5a029c02b0e06280c28b801b0b46140472d8a030dca1afc0a4984b122e6354495899713262ccc2b48565264222bc471885b255a5ea49b28a3b0156113a015c02b0036014c031806d166a04bc5a085bf122e280c2cc8b24825f1f44010802b0eea100c3c7806d166a006c0318703025e2cfc2ce800118d651ac59d406d90362c0c03180210d6a4d2cacf8b3f167226cc56c406380c61f6c59e406380da2cfc59e802b10362c0c000803d14062c94015801b207a24ac42993a700424d2cacf8b3915b2601c4738063167501b659e8b3500a60084015801b0faa2d042df8a8114062c9401e86c7124649bc9be87bd16761bc4031c6cf15dd014e010802b00361c8c3a4874b0e8a2ce45818b3f05ae0c7c56c8a0b00a62cf43e6861f0cf2479c5a08b2528722a042cc867316761ba4a32405380421d1459f874b16060c7c5058b350e922ce416b8ad90056006c2ce83e311321f445a0402180c6014c3a2802080a7018c3ea8b3d080e00ac00d81f1125224b446888db00a62cd43e88b3f050a4c8c59c864f0cb24fcc59d8b25077e51ac2cc986a80a72c540298aef00c61f5459e86bf080e206c58182210a0d014e03187d5167a00ac00d87d1167e1d140f8892911a2014c99197ed1669014e03187d1167e1f5459e864f0cb2014a031cb41162a084c58183d50056006c81e892b1246238c0e68aef080a018c3ed815d167a617c2d08a810d7e08c41154063962a084c58183d50056006c81e8923039a2bbc202926f1252234449588e306361d2c59f80010eba280c45896fd164a1b2c111877b028e29a43d9806d0aba04e4b4e806280db101437e8dc524ce08c4108849500da2cf2111c02b15025c443534213962a00ac00d8213167e1d143ae859d07b61eac4918bad103649bc59d8a8126f508860b488f080a7371459d402b80561f5c5a0402b8fbe2cf435f985f00562cd43b2822116061d2c4a983e10fba24ac49195c1167e49bc2d0899d0b1e1644b8b8b3b09461de4b8889e315de08cc3958053162908860158b350fbe2cf43ee827d167e2c541ed899d175a2cea015c7dd167e206c2dc802b0aea1f7c59e8b030672578c4a994010a6224acb9f8b3884270884c8287db167a617c3ee86bf00362f44109881b150108863ed8b3d0d7e09f48c38b1484271afc495892311c649bc9be87bb31b2182459d83ef04422cd20aec15d0fba006a0aec59d0ea21dbc3ed839d167a195447182130e461d243a5936f02ba2ce45818935164a246c13e93670ade25a2109c59d0fb62cf432a88e30d7e617c4938213122e1d8c4918b35167649bc35a98ed162a0fbc1f9822184622bba0a3c59d167e1d743a2919b028e2cf4468803d0426248c937937d0f6a537c59d86df0de20fbc1088aee84275274a2e948b15b22ce4ace8b02842355fcb8e9735046a0ca413d8a5482032f9c8c98100826704cc858420d881a56c2105d37d126a4d9c81e41f9806e155a039c6db28aa01cc01841f58062048419b415d8dc6300428285990c9e1e94182402d805a274207ec7470ca6191a057d3c71232027a052d8630a16627a050cd1527ed023e2af95e308ad01661d6893507aa0a1c45392968047028438181e300b2567c0478a2f080e02a4ad881cb039e1c0c35f83e12fe6167463d85ab0045023e02c80a12b3e1c0c0f180550d7e0294054959d011e327c68e874902bd023e38181e301420164acf80550d7e029405487e1015e0bc48c3959f00aa567440d8c91011e1e0c3a485b32952167c07e8008815f567c1f580a9014b254cbf98923193e49bcc6f8c7a81430164acf86bf0e06078c39680a1041a308a050c70303c628bc20380a92b62254c0e5892d11b6639c60340598e06078c02080a1179601640e5859d16ee1b9c1fb81cf31fe097449a850526ce2e84a2e822c814301640e580410e0602843ba878f015240f40f1892d1752236cc7340a180b2072c02086bf16ee1c0c5c980a503c501663eb80410d7e2ddc5e580590c5618945c9405980822f2c0208b770e06078c1fb8ba931be24d49b3895304fa02a2021d121211a069c7bf404185061c0c02182f307c607e40f18059008210b42dc85eb082e0284b46816527b21c4ca6c40a1924a557ca098eaa808316e42f5804123c2))) (q (ReplayFast.packedGroup 6 0x99c0b941f799f6348423185fb193a0f5418d83230ec230845638ac30e8a346c343991d1a2e23ac94788dd0e66601cb8d85230a4a2f240fd81f7060647c4c8b82fb04da217a0e3d26525f211d46f18595010a4b24298402f880a499c0179723319e3ebcb468d4e82e733ac2fd86eb02e605a42ca84a30d6e1abc25788fb2e5a23ac8e3417387aa0c6c19187450e5d054e02187d70fba0c8c1d4827d2b3e0ffc5aa815302e633ec6758c5f18422f241778d21038e346cc0396633239071e67d8ceb1a42118c3aa810b0bc23334b92824d0b3e3c2a0b9c3230e8a1d7411b86ef0dd230141778ce480871f5c15f80431dce052c3ee83230e8a071c5b48ceb193a08ac1ed8503110633344978172838f1d143ae97df126a4a3c9b386c7038e0b4c63c800924f2042c0b48c8f143a2b0210ec03b057e3b9c10e892324de4abca63822b0479010e3eb814b057e1f74191827d2b3e0c941ff807b02a605b40b7823f16d233ac02180c52bc656f409d9519017908fe3a2875d0de208de3da893526ce08765c1864b0d8e470c0858b9e80870ffc0a98325057e01ecacf827d0fae2da467580c5047e280c08582370bd6183c10e8042847f5c941268e7b0b3e333211bc7d72926042c307821d1efa3ccc0d48f630be2109ca3688b30a65087610e808329b219ea115c2d3193905ce9e38172838f2c7c597987f0fdd04b60968ced038e312400d822b0fa202ac00086df0dfe1bec66d8a031826341c2d8846319720314a1484a50b0d08ae0e38c4907c21d2c00d8d0f0b661d94115886f06320c9464383f52df908ae6878c4907c21d2c1918001140632e48d4859f303e22fc60983f5047d071e00d827d0e52321c687816b07ea16cc3f7412d845609f45d6860b0e522064191875b038e04b411b8cfb183631fa11bc1cf0e8a16742d3856728961facc86822d999a05ce0858d1a825b0c8c3a2859d130e260c5a48b69025a05cc0e0851d11a6175c07d87ea838f071ca40892324de08b45a4851d16d108b6a40892d11b61b2c3a2859d046e33ec2d3944a845708ac3e883230002280c116828704f631143a68c3e850f2d24142c74d005508b63e88b2f04f630e2115c22b16922c345b4903d124649bc28e87bd0de22be417797f7163e1f84338822c84570a1462f8c1b045630b2142c74b050a33ec2d6886b207a31fc4948923064a0ffc468926f10de4df4c7f83232b0e30343ae971c850b08ac2d3903d125a236c3f985bf140632a44358aa684f7073c0008019aeea006212ec6ef269108d61fa8058805f5fdcb889267046a26e437e802e849f31e45aa8f9a847f321c68782ef1a0e08de3d3933d12460fd4937863e845b40ec393886b15c621ac03a8b5a84570c9443787e084531f44ad88000805f50e4014802f0e725c9c355972c829f1efc0a787e0844708a41118fad035a4842114d1511ed607148ad4225ab62006c35f892b11c6627c49488d10e8a2a9432c88f1168d0176088805c844706c4c1242219f46427c0d391468427447c7be81a72115084681c8ae6820f450c0ef912114fa09140834159aa5a05644258f0f079e54b4695809b021a05c4ba1941280274794009419b8e5a2c8c56a86f105e6066c3ed8ee683e32c8c5888ae70e96047a0f1d8ed29be0c8a0cdcad530262c820aec5f10e3a1dcc0ae4163847e2a220aec5f10e3a1d443b7858a8297326c62e4147989e20b206cc0e52dbe0362097c87f10cd047e1ec90528233140401540f18f1e280c078800082131f44055c19b1a1101c6471823080db014c01586e50e0601b407980710ad602acc6c8939126a4d9c3ee81e30232254c35f8571079e238c9d38b090cc20f04364971b0dba1e5c2218ad303e613e4178990281571afc0558b0480e32eb4079805300da1afc381802b023e2d1ca4d8b450ca201c49e383e1160a1f740f1856b0211047e029806d293603cc0159331126a4d9c49c88ef00a6047c5ac86110c9e37742c189530ea62c2208fd8eb278e0f6c4a98a1304fa2c2a079c11f169a014c036802b01e6526c5af40f38d7e1b943a480f316ca63ac32888eb265623749b389072e3664ec38481f305120bc457386db14cd03ce38180f303c62eb458889b30b8d047e5a6805300da00ac59183db2936047c5af8b11278e24ac47798eb175a2d9208fc6bf0e4e24ac477949b24f22d7c0b498eb00ea141c5b28ae725822bf2036c06d16661c0c1e180530056167c35f86e50e06047c495932111c64aac261870715ce110c327989116be19840b181e2823f254c4b4945d24da2c441ed8b5f15ce0b5c591406d80da014c0159331126a4d9c4a9811f160204bc3088bad165904be998893526ce254c08f8b010b5e1afc37287030c9e04bc595949915ae0f8c2b8860b03c504be38186610fba078a031d45d24da018c595411fa66224d49b3893911c622bc99085af0d7e13f4879811f26ca28ec2cf86c708ba118412584c328ba1d1422496f10cd901b635f805300561b945a6860300da16842cf812f160a04e44b4926d28ba0f6c56d8b4505ae2c5a09cc4fd094a24ac4919321115e238c93784c3098e0aec08f936526a24df416489d510223d5a097c6bf01571d2c1f095c10fba0f2a036c02b0e0616442c786a90d6e01b4c5086030b3e44b40558adb265a49b2055c4fd0d7e1c0c05589050dba4d9432782f10572) (q (ReplayFast.packedGroup 6 0x423f8b6315ca0c9495481c710b601ec0b68b31047e068c11980cb15f502a6054854b015208aeacf84ce8153006c11580a9047a09bc58486c5278e24ac49188e324de10140fb86e331b62c141188b0b1a2200aa137c22b0152006c1ce81f70d7e1d3c2ce9591113224ac4968b0511c6236c052802a847b2ba40fb86bf0c4a2bfc1378b09047a2c042828599127e567c569426f8d7e189457f93c71256238cacf8ad305e6150c581423d95d207dc35f862515fe567c7c188e88457006c01fc03f005508169be872d0456284a0f7c1ef0e5a20f400440179666005c57e407580ea081457a40b5840a02d211dcc5b00550346137823d03d60a440de82c501a254b44e2823b139a0b32169c6ef0055078e2d4802a804f1c0c013414f8e06053a097c70303c500860978020840b0814010402d805a0082168c7031ae1070638181c0859f14ec01042cdb0360082165c70307f10b1e2878020807b00f401042c590a2008204bc703012d0af638182d085731c0cbc142b5869e0082156c7031f0d0aa6bf18020854b468401042a38e06453214ec7ff00410a66485802085271c0c81f4291a6260082147c70321a5076e38181da85131c0ca7841ed83da0082143c7031ac509ee381931a84e71c0c5b6427187a60082136c70309c1047608e802084d71c0c279425bb0d2008212bc85d0041093ebdb8020849b1c0c93b423f9006008211ec7f9004108deb6d8020845b1c0c9e8422ba086008210ec7cd0041083698c802083fb1c0c95e41fb8e061a3a0fbc7db004107ae37c8020839b1bdc01041c78dea00820dec6d5004106d6368802083531c0c38041a58faa00820cac7030d2105163ef802081a31c8401040ab8e8a1d2c05440418faa009e3e88403041a009c3e28256804f034401380210fa2100c1068775036a0a74a3580ab079e0f9c1de8181028a01045bb4145a8d61f2c35f859d028a5644601892911a219f20c0cbff0cc62f540e58c0b1822138c70841458e8a612c49688db0a020e6c5188af681a35d0c37f8403085a10a40a2930b16ea1dd4bf2816d01a201f409d82728253483c854812903524aec8ac4027804e10b4055c1cd26a901366968298804f013421780ab253e10d43e887d7004e180400040ab809a10bc9aa404d881a00840d282f30fae0afc3ba80ab037a1f2ca3586b10fa20a74acf8325078a0f3403d8ffb08520444af187e52bc2198ca6c97b1010a01f416e868f0f22013400d8b7f17562e9417f85b10301013602682c9032a197c7b941bd81561f5c0e387d106a502ae05595d906561dd468940ab8eea23b43e882bf015651acb9d8e3e836b1e3c00041a5857e06940da81bd0f8e07ac4929413097d07ae3e387d703cf10bc21a947b00d5009e013946c837b06d43eb81bd085e51ec201843500d506f60da81a5057e36eca098d50836b069415f81b5039a1034192807b037907363e880ab8f861f5c05541c788724a7c2de82d4836b22d43eb842f0fa210d4300800126a9069601087d70036167435f87d1003e1d143d38643005505ce12d905482a71bec791414b838606920a2c40f03cd030e3b2876680871c8c0fe403b8ea227ea017c4450275009e3ba878e8043009c40d802f161a13cc00d859d004216f4bba840728d6280c57c8b610056522c59785fb1256248c36584a5307a47e467c8b1e8043206c58684f3003616745b4948b124649bc01083a90d6a2d54356402190362c341f084f316d2006c2ce948b12462c7c0e68af9080a49bc01085a926fa00ec5b0839d10de1d442bc85811cc61a2cbfb926703d604dcaf183ed057a29d2017c66310361064061802f0086317c6168c1b1891010e40d8419028a010c43783290ea215e498282bf005e3b9ca3e874b043a052c93c86db029a3fdc460414b829652244cf892b124624b464e8c7918da321c457926f0679052e2ce91bc828b16845aa8a0307b605ac99d8883125e0514a1481b52911051662f85ad189104b63bd92ef0cc9030e02187510af24c14437839d103600bca3e84190ef6030caf192ef1242157c042807d1fca01cc0968405082e42dc609412d86f603a4bb996dc818707940214073abc603442a68029080a3ebc238406f90de0ca43a88579260a206c5018a6911622aac27891230a4209c430e84952cde01bc3098145056d010e40d84190fc100be40d84190d6a1f82013c12d02a61f5c3ee83230296009c017803b126a4d9ca3e875d0e8a49c43d493c70d26010c0858072808730e4597865718d900ee19194df0d5a0fd4127402f8fba0c8c013875d0fae052c0a980430e8a0c745d691db005e1ed449a93670d8e00ec2b893c700e6042c1cf949680e7323c65d8b5a80770f3c1ed803b299a1cb40048303024201ca017c6ef0dd23392013c7d70296054c02187dd06462da467d8ceb193a30840138759175a178469083db08c600bc5e486cd04ce220437585fb11de60dcc8e822c805f0e54202830307d610e42f59218804f010c3eb8c21080a1f741918cfb0ec2054c64e8ceb158e2b0c5b4814b0e8a317c18d83d5005e34842fd86eb08c6071c0fb810b199a1b2c252817305060c0c2cf816b2852489c8f79647125624a4135826d115e23bc48994c101861044292885f004d05ce3eb87dd0086054c5b48ceb18be30840178405193a071c0fb810b199a1b2c6908cfb1792) (ReplayFast.packedGroup 6 0x9ac0364005828a000e00f8005000609f4591831d0eb2006c00b8b6500422d7cace8ae704221b34133859d17a224ac429881b10de04145a68b6b01862ccc2b390dd251631ac32781f30239008600f80050006206c5a6801716ca09f4591831d003621bc5b583db0ace02ba00bcbad0007001400f801716ca2c443a5801b007e00ac2ce903d07c224ac491932111c64abc016800114d2280c0968b330d96424c956959f2fee2c8c0108afd278a05ec0ba8003085e35ca016c01f005a07da010c01f000a2c44591831b00ce52f4010403f800a007c00b8b6516222d3401585bf007e2c8c033831b00862b9cbfb8afd04d2014c49192af076605a4290801f000a006c437927916d61d3459940538036007c002903d1621010e00f8005162249cc00f8005007e2c8c1418005003e005c5b28779162203cc05a403f803e001400b8b650ef22c4400d959f0b3a2b9ca4a892b2642424c0788b328043007c0028b1106360ea400b8b6503e2141cbfb8afc802f007c0028b110e96006c0108067007e2dac0a494891252234400b8b4d0ace4c8c04f864f16be4fcc1428b32802f014c0158043007a1dec00f803f000a2c4401080670292522449192af164617ec3a5800100b22ccc00b93c501a22bf202cc01f000a12a412b859723a62bf2029c02b003e00fc0028b110042019c0a4948912462c8c18d8ae703e21b348bd8169094600042cb4043800a007c01f8b6b0042019c588801b0dc2196408c8e16807f007c0028b110042019c0fb874b327624ac471802d873a00b2010c01f000a0c94010886f16d5008600d859d003e0014588959f15ce525449488d11256214c9d3822b0e9600fcc038b5f036a008457e826500862d34991864f27e61884a7a8b328087007c002801b0b3a567c5738b11292a24ac9d3980726962d7a00bc01f000a006c1f78405002d00fe00d801f000a2c444a3892b11de1b8435f874b0ebe0e6c63586590972158c2b380a108b62d3459980870ef6023c5af401f807e007c33180431609007e02981a50fa2007c00d809d043e16744ef4053807e101c3e887750086014c4ed881b033e2d1c1a9815280a72c2cc218b04808700ac0d287d1003e1d1400d85670b461674c6a403f80a6010c0d2802b0dca006c280803f080e1f4400f86bf008201640318a1307aa15f42838e1702d20894478877f03822d1a031c1a50056006c3e8801f02920e6a02cc04103de2bdc1ea89dc80a70cbc5234043865e101c3e8820e807f00ac3e8832f147e069420387d1003e006c3a286bf00820cbc71087a91256238c7ec86590c9e150c3728501115e00fc5688ad515c253a4a3597c505921684a7e403f834a101c3e8801f003624ac4718fd90cb2193c35f85430dca140449192af115e1d14020800505e60bdc3968af70636047cb82946b2f8a0ff42d0845b110e10ac27a402d8ea2006c01580531fb215e43594005805a00143d8831d10de1f22016c00510360014016803f000a0cbc00d87b1008640ec0fb8bad0b3a0f6c5e88263125624a4491892d11de234493788db1ffe2a042ce83cb26fa01645ac8b63168e075c0ea87490ace0e9455286670cd259da021c1f70206010a02cd37d0bb22d8c2b38b468087006c01f83db0b3a47dc491926f07962a040e3403f800a09f4002801b12ae256c18e881b10de2eb458b8b210f06284c2d2859d0e8a159c9be80fd0c8e234c49387eb0bae24d407d8b1b0c9e4d9c90d810b00c500160a4800500f602a43a5801b00b21eac491926f007e010c065877903ee039c550807515a1039e11d8b208197006c054807b000a052402c803f00861d2c3d5892b274e00ac2d4869503ee093c572820916b902960fb800080871d2c3d5892b11c61afc44c8043162e2a845788dc50c9e627c01540438d7e1d2c3d5892d11b6248c937892b11c61ddc01585a930e6618c7ec854318ae032c2b1864f26061d3c6e287b103362a84568894f00862bd201fc0a90e96052400d80590f5624b446d892910d224ac4718005050600fc550829503461afc44c80a5027200ac96085a930c63f642808543129e039a09cc6e30d7e248c937892b11c600ac2d4987302720fbc1188aec8347006c0a480a9007e2a8402c800503ee00ac2d4869517390296bfb8af0807f02a43a58149003601643d5807b014a00240d181f7007e2c820d1c6cb11322c542d48138814b01ec054874b0292006c02c87ab125a236c491926f1256238c00292c10e5a1bc43de8b17005616a434a8b2103ee0e7435f8751014901661f080a8800b0014054801b0416078c00d40058036078c00d859d00f602a400d8a1300b213b41f783d506360c24002897f0e961eac4958923125a238c93788db03462b8418181c70eb6034435f802b30c63f64280854301cf12342ed824b01ce581a0e3c2d30f69068e054807b14260f5400d81a304ba00aa0d1c74b0d9a0f543d5892d11b624ac471897f0eba1d945b18b4703ee0e74021802b16b21d3c05240cba336007a03dd59f0036078c054801b207a248c937892b11c622bc1f0807b04f2032c14e8299017e00ac3778f9b03ee4f6c59840cb880209e43a586bf0dc6074c3fb882280f702a400d859d00f600ac8cd801f207a24b446d892b11c6618c7ec85630c9e457203dc0a9003640f4491926f26fa24ac990803d005661cc7cd83ef03ee)))) (q (q (ReplayFast.packedGroup 6 0x10b420b87dd0b1a16e441a848902ca395c3828a9d2e1e091c025802929b20e14a0993fb04da0a4c37e8e5d174500a6042807d13f24fec6f581410179006e008800f07da0024bb980032bc64b24ae8810d02ee021404198e102e2028c00d80290b7211bc01687dd085a105c49284910e0a013415c81fb17461b643aa863b0c6e0adc326852e805b00a42f3801a8053002496480110286002400d80010ea25744860842d021a05c405192c9010a05dc00783ed2ee6395c22c86d9056e5a1c982401ba0a20022008c00903ee05140009051082e10a4004801131c2006c004801131c207dc0a28001034a105c01e83ed037a003c7d981eb04b60b1411b861920ae1d0c3bd81628037026c067807f00b9004600d81f7028a000420b800f000600440e78004803707dc0a28001082e003c00480032bc62e3c00cc0b127a50056088969c802300440069094802309041a4400f80120fb4c6582ab2a5a187477f8283000610a420b8cd7124a064c1248e611156377c0078f63066a19dc0088870801f000c0048eff0c3a54b420b83ed05060aac21481931cc222ac6ef8fc51af2632c492824919ae037400781df14fa59da007c0dd0492000c0df82c920e60be44398860801b052c0d881c51e6100262c8800d005a0fb414f82b100123a640074009801a54b4004802d07da0a0c15382ab0052000c00c80e9033a578c35084290bc6068441a906b0036034c0d68fc50029006e00191b304bd006620b802c8013003401680290012578c001952d0f6d0026016835303ee00640148003005a105c006952d03ee00140e78fb501d2032483584290342086c1f682a7033a0aac7e28283178a49e40048045002a041c8674009839e3dcc7a5850502d6002200ac0450372050424490d4801b00a443a95e30052006c001800d0f6e0402006c591005a00341a987d1082e10b4214802910ea16fc1d0803b010a01f4039400d885a0fb4732802910ea578c0018015082e00fc14680470bc60d042f38e5f091210b475581450e0a10a475f8249023603941f682830536153415f89090b2a505c06686af007200ccb968ec5001a3b4201fc18f02f224f2016c0290006006c01f95e3005a040201fc0291d0900b6a968d2a805316442f5947b26a600040fb8029012e04c451a857f0ee500a600d8001085e10d401481f7005a1f44211877d086e000c021803f2bc60c1c499878902b5010e00d8001085e10d401481f7005a1f44211877d26a651ec21b800301ea54b404489e5027a43e478b8f09009e107c7a18f1f09120924032806107f63abc01b886d143500fe00184c91dea431c770906902fa4694244815100ca01841fd89e7208a287a014c42f26a60294156842300360004052802d0efa10dc21a8003005203bc18381dd13ca04f46ba952d218e41a42449029008e05f41fd8ee08053006c00080a5005a1df421b843500060b94af3803f03ba36b44f2813d21f23c5c784815b1e863c7c2448043005261b4c40804f04924ec47578d40809f426c87781b31f3900a64f281dd086e1f449a996bf28ae00a43f485bf08e215fa021c489057e27fc834817d2bc20924543804321bd00fe21b82e5086a006c00080a5005a0afc3be807d01ae03d44ff95e1007e1e243c989331dea431c770906902fa437c24483d1201e16ec87c8a870087505c43b88132a4500fe00d800302b6578c187402d886e000c0ae88170a9e03bc211879d02b5006e2c8801b005707dc0a282b48037006c6138423000600845da85ab24f2007c360859b079e61e446c9321115e4ab4a4180a7009e477a010c5eb0b21006e2c8801b0fae085a00dc3cf1a5616445bd83cf000654b46138021018a477c181801b0b72476c74295e3024e061c0c285e721aa3a3c273970f0515006e0108c930dc616442d08003176a073c00d8ead030a06e4a834021aa5a000c12f8191030a3d2a00fc3db0011006e00181cf0b823ab486a80198546165200bc931184e03148ef4005800a1f440558001002e00145da8003080e51ac154815f2eea060200bc005002e000c614874b00320004501800904a6167c9fa892b115e31d406282bb039a042200cc7d1000b2ed400b80190e96000c00d816b0636047c11a8a9715262ee400f83ef07e2305cbfb8d0b00421ea449588af11de001401586db19be03dc6788077039612a48ed9217029900ae65e859f00421ea449588e32642337c5498a9700ee28ec4cc81cb0c9e19442218d191a090016bfb8d0b060608340f58005017e1dec66f81ed19e1008635f86cb04ae32f200fd8550d8a1b2c682810b1979006e3a580031916006c35f81d31c221b8c4fa87630eca24ac1f78061142601c463e401b803600040e58a030012167c34a8c7480371d2c00f8009003624d49b393c701d6320a00fc59f27ea248c937801ba99e081200cc003185232ec62640178006005c3318019189a16d461e4019802e198c5da80030036006464585b518e9006e2d0859f1406328c2da8cbc80331d2c001816b0636047c33185a1291641144958929124623bc46892af040e645c5dc8c170d3a1dec00297f71a1601bc5dd81ca802f058c0018017188616c461e4017802e000c00c8c7d0b6231d200cd48b12464abc2d094730362006200bc0030b3e168450186030b62328a002c03d080a0342001c0050fae000a002c003000a) (q (ReplayFast.packedGroup 6 0x3a2024c27308710116192886f291a011400080fe808b05141f79743004e09e42f5930b0bce1f3c3ee816d02de0bbc192959f0006523421680570092578ca6c87130089015e01385e7000610b42148d1300920dec45995e709222494af0827b0e0a0af40264055a59201f49fd402da0ae06c40e1802c80934fec040807f00fa4b2402a81fb0092076a02ad52d0b0a3b22029c00d116a10ea025d4f701590126abf845e808b523400082bf07de02f43138cbf070a178c214842d008a06b4a6c88350cb60b940b282c3045e021417e96cb153900ee1ff8146806f5b649b996ea804f00dc01387cf02ba00143ac82e6806f0c941ff8027085e4db2013c7cf004e003ca0980372e86453a01bc027001e54b4001803731c2043401d4037801e0244013c003004e00344a18037077201245018017013100de01380371406026405c4037804e567c4a180b9006e3bfc03440499286559c76c810d0431009e00796890bea051400794d900fa021450196d080371ca4013400d801a006a007c5970092000c025800f1286105c0ac4049895e5fc4025800308460122025c04b254e0012025c04b026a22d408b84af0d5e1adcc0b80030eb211441bb836f06f25cb406a842f0725012e45a84af302e00c49538005103604ecb9b808502ae12bc3ac81d106b61e8c29a4027804e0012006c00d0095013e89581228097052c79d81af20f5012609f81e88037006c4d8404380060e0ca968ebe8047008c38282210f02413201bc6d31f2900a64d8814b00ad007e24889250e0a013200bc3eb002d006e4af909480334fc4202831d0cea114a00bc3e70009003e1138002801364dc003ce8d005100160028423000a10bc002800928da001c2f5800106e607940ae4007800a10dc004800f16f6001c00b862d2b95005e0078c27001e000c00b85ab0b6a2ed4ad88c92802f003c002800928da000c00b8771032e04ca00bc00f000a0024a3680171fc6065c8624017800606fc79681971fa5003e002800900064aec003800b8e7e012485581bf1f59001e00a8008800b001c00780090006001400d8b7b001656c45da81cf003e0c0cb6a91df3156309a005c009001e001c002801b16f6002c21c92c30b1e031c35486af13961052005c009001e001c002801b19262dec00183032daa012a002c007003e00240078433000a32fc04987f1061a0c0c02e4005802e007c21980070452002400c800f2ee6559c00195e3259257440868eff010a04f4c708171030664dc17690f9011644ac00580b70376036c24480050fba16e42378043057e0c0cb7c8213006e09143fe923b101604940c7808d1ed5010e17889d700aa1e046734017803e00242c68007001e000c5bd83032daa010c77f818330ea06440cc8415002e39ba021ccbf018e23dc3e18414803f0024003800f000610e496191450c3a54b47308043003b06440cb8dde8033007c004801d03d6504c00c8007001e000c00d8c930097309c4da91de803b007c00e4043800632fc063861d2a5a04a44558029ab7e41e200ec019000e003c004800300362dec64981bd007a216409593f9028a2ed40e785ad22d22ab4a9690948037000c11198e1171e54b408686068033001cad8821d039a00049314007801e0024ab38421003216340038cbf03fe578c96495d102ee1f1c00f800b07761c143e0801d001e07fc1dd87050f820024086817131c24b2404180852ba2578cab3800316f60854ba290b7000a1f740fd82b91d7a1d54297828711821bf400d818f1d3e069c739401b9d823dac66584bd1385002e03e85e703fa01e40a7855e800f002400c858d0842003cab380030fe23bfc30e952d00161f1c00f801b055e237c8028006803700243f881152a5a187404a8eff0b1a003cab380030036001c47e96a7139a39f4089863704d9006e2f380f9000216fc16582891341002e00487f1022a54b430e80951dfe0064210800f0006007c0059739256602ec003808100fe23f40ca81fb00021b5c28986170b01002e00c801f0f8e107421083ef001e5b0c00d800a803f07dc0a280008017006420e80090fe20454a96861d1dfe108400797730006001c2f380f9036e00040fe94c50ede002c07040079bea001c6cd8dd703120582003c00717821c14720401b801e5b0c00487f1022a54b430e8eff0b1a1684bb9800311fa00042e0814511f2179c2f1970f178a059c00d800720265d141e8801f03163bb200fd15722a603b483c401b8c9e0024a968eff001e05a40018c93184e04bc49c893b11c620c451d801f0db602cc26b87372362477c08780c50391006600780090006006c77f861d2a5a00647ef401b8036003c85d800880371084007801b197d00766f382b31746586a00dc00f0012559c00195e325923f7c0418b7b2ff204aa00cc069032e3e52008c003229e3f7a007c4170022006c00780090072000a008c019085a006c008800f07da0a0c00497730006000406c81650efa105c9e9802902e610a400291ff106a073c12482c300862a7447e801d013602f41c882c910c5010e382848d0c4e5b7c05e8045028100a6001968f0f160e14c7087950e85006600d800f0052179c0018633082e0062014c0092ee60fb40078011003600a400185e30077105c01cd3d320ae00640e181b1171e00b67a48dec80530a0c00185f5228a47fc11c81730c4e) (ReplayFast.packedGroup 5 0x8c0f3801d0c7a008c02087c9003a18f413e802300020ffc006952d000e1af4acf803d00520decaf08055040200cc66b834910aa06ac071824903be41ec53e80472ced00a600e863d04fa008c00083ff001a54b400392c308520b02011c27d07fe008c21a92c3000e10a40634023803a18f413e83ff2b3e001caee837b004605140168031005209540174031aa5a015406040298052249402685e70e0a1242017c26d03f61e4404292c9018100b61ff837b085a0944035402384fa51b4acf8893003a0ffc00380232b9610bcba14023885e17ac028401d803a10bcacf827d07fe0c9400e8155123a382c21a82772bc251b44498437000e010412c805b170e1f3c0008b7f0b5a29aa00ec01d2b3e008c3c8807d0f9e5362011c8b507fe001c9e9401d923a0ffcacf8007116a031c06082432e49001e1f78045006e567c192802d2bb24a7c253937f04fe000c003863d11d21dbc1ce8111003a008c09b802f2989001e1f78037000e09f4024803100020032018c02d094e09fc35b929f07de5764192959f006e0114088801d0ef600c4101804b0866008a018c3ef005a5764253827f253e0444018843d0075012e1f78045006e567c016929f003a576408884a704fe4dfc21c836914aa0e640258049000e0104147803104fa1adc220846b09a6016407c805280b30a94163868c803b007416a805c807700b4253804900960fbc9bf8037000e010402c803b0f9200f4152843904c2185c24d8369101900ee016929f2b3e00dc02283ef0076228c00e805d807a10e202cc3ef005a00dc00388cf00a5012e13e800700010126016929f008a504a016c037000e01141f783e50006012448e8353009600346fc941b00fa4b24016404b808a001c01b8049123a01043e4959f00960d4c00188b5282602c2025c2cf2e49012600383e5001e24740004037885e129c13f937f253e0c941f795d9086a001c022827d28f601ac02e815529b200c413b9801147253140009716800f001c01340238dda10e200ec2d500925362003c27d0fba567c2f185e7028a17ac2e0804507de16e49668023000e578c16a80930871001e1f7800700be4b24041806a800f000c1f78cbf1bf2001c00e8e608047567c966827d000601141f7842d0852016403095dd009600dc6fc8791124a09b4011804c80c3578ca6c858d010a020c03e879109ba3b2436b819480b309f4001959f008a0fbc02097250096578ca6c8ec9010a020c03e81fb28361de405e80df1eaa06b41508b7917f6167c98f404b84fa000c02283ef2bba00dc0258384806f000c1f792c9010a020c03e81fb2836078402680372255015e45a83873232))) (q (ReplayFast.packedGroup 4 0x264072853306a25a3401489770026638c6b781d9097e09d42448249007e3c440fc967680270394002832f06f600a44bb804f032624946a9848904921c14b3b804d15220954126400b800649e400580131dfe557c30e88ab1cc1004e00197bb09b20b4476498e32d1a007a005d1db08ee0014197800300165eec07284d905a23b246c798e306a25a3402790ad009a07e41c7400ba5ce001419780031dfe557c30e8ddf009e2f14856819300362492003c0270026001c3ba876f0f91001e0018001085e06940fb8003004e001c0e780051036058c00591888027000c000801190320012006c005103616fa005c59d000f000c00380230f920ad400a800e800f008c00280070016003cbb984230f92107401e84170026004477f812104e22e2a005c0230059001e0118007001a002c21a82810009002e00796c1001e5dccab38437000a1f24217843503ea009404d82711716002a006c023000e00b4007800d31c25aa40868038805b1f2415a40299cbe1244a9698e1021a189a011c7290009001e00380051036177200ec01d0009008618181a9052d004e0018013012a026c0c6401d8002000a00dc249006a26b2003c01b03490006192827d003a003c003886f0001001e00e933504fe4a7c1ff8007004210a498591af00ae1a8200ec01d07fe) (q (ReplayFast.packedGroup 3 0x9f40038a2b0019000e00e80010bd6009a000c001004e00043eb827d0006001c1ca87dd028a114ca668759065e16e42f385e3033e001477f810d31c216345d6800b136e1f042108021009e064c00487810c55002e116852e800b000c69582752a5a010c0c380e917b604046bc84212a3606147478acd21ae08b4124848902fe3732000c0070006000400294cd1456002c00187c9056a003c77f810d31c222d405c400b8ede0042003c0070056001c00b842f082e10a421680030002002c002831d1a26004c4378352802700143ac85e30b725a34299400b8ede1dec3bc83530bce178c0028759065e000c8ed84770016) (ReplayFast.packedGroup 1 0x7400394cd072a2eb445a80010ede0062000c003003a000400394cd116a0c1c515827d000a003cab38177086e0e5421187c9052217da002c003003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39211 : (runProg 6 (evenMask 217) (s39211,get4 s39211 0) p39211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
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
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h62 h64 h78 h79 h91 h96 h103 h106 h109 h110 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s39211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z7073,(R u1 Z4 1)⟩,⟨Z887,Z4302,(R Z7701 u110 110),Z887⟩,⟨(R u96 Z1581 96),(R Z5262 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6466,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3595,Z7196,(R u68 Z170 68)⟩,⟨Z1070,Z4653,Z1070,Z1070⟩,⟨(R u4 Z1828 4),Z5556,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,Z6733,Z2707,Z2707⟩⟩,⟨⟨Z384,Z3823,Z7360,Z384⟩,⟨(R Z1208 u32 32),(R Z4940 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2038,Z5839,Z2038,Z2038⟩,⟨(R Z2857 u103 103),(R Z6852 u110 110),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4104 u79 79),Z7477,(R u14 Z660 14)⟩,⟨(R u91 Z1391 91),Z5082,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2279 106),Z6134,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3072,Z6952,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,Z7112,(R u65 Z26 65)⟩,⟨(R Z938 u27 27),(R Z4470 u103 103),(R Z7763 u110 110),(R Z938 u27 27)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5309,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2608,Z6526,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3649,Z7243,(R u65 Z218 65)⟩,⟨Z1113,Z4678,Z1113,Z1113⟩,⟨(R u68 Z1864 68),(R Z5654 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z6755,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3868,Z7402,(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),(R Z4976 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,Z5865,Z2082,Z2082⟩,⟨Z2908,Z6889,Z2908,Z2908⟩⟩,⟨⟨Z707,Z4142,Z7513,Z707⟩,⟨(R u96 Z1433 96),Z5135,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2401,Z6222,Z2401,Z2401⟩,⟨(R u128 Z3097 128),Z6985,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,Z7142,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),Z4504,Z7803,(R u4 Z980 4)⟩,⟨(R Z1706 u105 105),(R Z5370 u103 103),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2649,Z6577,Z2649,Z2649⟩⟩,⟨⟨Z289,Z3721,Z7280,Z289⟩,⟨Z1130,Z4712,Z1130,Z1130⟩,⟨Z1942,Z5694,Z1942,Z1942⟩,⟨(R u53 Z2756 53),Z6783,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3950,Z7434,(R u4 Z551 4)⟩,⟨Z1317,(R (R Z5011 u79 79) u103 103),Z1317,Z1317⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6911,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z723,Z4199,Z7576,Z723⟩,⟨Z1485,Z5182,Z1485,Z1485⟩,⟨Z2454,Z6309,Z2454,Z2454⟩,⟨(R u128 Z3244 128),Z7013,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3547,Z7178,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z4550 u103 103),(R Z7844 u110 110),(R u68 Z1016 68)⟩,⟨Z1776,Z5416,Z1776,Z1776⟩,⟨Z2677,(R Z6674 u110 110),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z345 4),Z3776,(R Z7316 u110 110),(R u4 Z345 4)⟩,⟨Z1172,(R Z4916 u79 79),Z1172,Z1172⟩,⟨(R Z1976 u110 110),(R Z5740 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2807 53),Z6819,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4076 u79 79),Z7454,(R u68 Z589 68)⟩,⟨(R u91 Z1370 91),(R Z5047 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u105 105),Z6070,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u57 Z3002 57),Z6930,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4240,(R Z7648 u110 110),(R u1 Z814 1)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z5226,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2485,Z6377,Z2485,Z2485⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7049 u110 110),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R Z7078 u110 110),(R u1 Z10 1)⟩,⟨Z895,Z4373,Z7720,Z895⟩,⟨(R u96 Z1588 96),(R Z5267 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2560,(R Z6478 u110 110),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z174 68),Z3611,Z7200,(R u68 Z174 68)⟩,⟨Z1087,Z4658,Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z5569,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2714,Z6738,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z398 1),Z3829,Z7367,(R u1 Z398 1)⟩,⟨(R u96 Z1216 96),(R Z4946 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2052,Z5844,Z2052,Z2052⟩,⟨(R Z2881 u64 64),Z6863,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4108 u79 79),(R Z7483 u110 110),(R u14 Z664 14)⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R u106 Z2284 106),Z6146,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 Z3083 128),Z6965,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,Z7119,(R u65 Z30 65)⟩,⟨(R Z943 u27 27),Z4486,Z7779,(R Z943 u27 27)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5333,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2613,Z6541,Z2613,Z2613⟩⟩,⟨⟨(R u14 Z242 14),Z3680,(R Z7253 u110 110),(R u14 Z242 14)⟩,⟨Z1118,Z4689,Z1118,Z1118⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5662 u103 103),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2740 117),Z6764,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z506,Z3876,Z7411,Z506⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4995 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2177 106),Z5958,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2918 57),Z6895,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z711,Z4166,Z7526,Z711⟩,⟨Z1447,(R Z5145 u103 103),Z1447,Z1447⟩,⟨Z2409,Z6253,Z2409,Z2409⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6995,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,Z7152,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z4520 u103 103),(R Z7812 u110 110),(R u4 Z987 4)⟩,⟨(R Z1736 u42 42),Z5399,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,Z6606,Z2662,Z2662⟩⟩,⟨⟨Z303,Z3729,Z7295,Z303⟩,⟨Z1137,Z4720,Z1137,Z1137⟩,⟨Z1951,Z5699,Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z6787,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4052 u79 79),Z7439,(R u4 Z560 4)⟩,⟨Z1325,(R Z5025 u79 79),Z1325,Z1325⟩,⟨Z2214,Z6018,Z2214,Z2214⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6915,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z729,(R Z4209 u103 103),Z7602,Z729⟩,⟨(R Z1497 u125 125),Z5189,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2459,Z6322,Z2459,Z2459⟩,⟨Z3257,Z7022,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3566,Z7182,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4600,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨Z2681,(R Z6694 u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z352 4),Z3784,Z7337,(R u4 Z352 4)⟩,⟨Z1178,(R Z4921 u79 79),Z1178,Z1178⟩,⟨Z1986,(R Z5747 u103 103),Z1986,Z1986⟩,⟨(R u53 Z2817 53),(R Z6825 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z599,(R Z4086 u79 79),Z7458,Z599⟩,⟨(R u91 Z1375 91),(R Z5053 u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2249,Z6082,Z2249,Z2249⟩,⟨(R u121 Z3026 121),Z6935,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4252,Z7657,(R u65 Z843 65)⟩,⟨Z1531,Z5231,Z1531,Z1531⟩,⟨Z2489,Z6390,Z2489,Z2489⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,Z7084,(R u1 Z15 1)⟩,⟨Z903,Z4386,Z7738,Z903⟩,⟨(R u91 Z1597 91),Z5293,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,Z6494,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3633,Z7227,(R u1 Z186 1)⟩,⟨Z1098,Z4664,Z1098,Z1098⟩,⟨(R u68 Z1851 68),Z5574,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2718,Z6742,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z424 65),Z3835,Z7380,(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),(R Z4951 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2070,Z5851,Z2070,Z2070⟩,⟨(R u128 Z2894 128),Z6872,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4112 u79 79),Z7501,(R u14 Z668 14)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5111,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6170,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3088,Z6972,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7129,(R u65 Z34 65)⟩,⟨Z956,Z4492,Z7785,Z956⟩,⟨(R u96 Z1649 96),Z5339,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2636,Z6549,Z2636,Z2636⟩⟩,⟨⟨Z264,Z3686,(R Z7261 u110 110),Z264⟩,⟨Z1122,Z4693,Z1122,Z1122⟩,⟨Z1924,Z5677,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6770,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3880,Z7421,(R Z518 u27 27)⟩,⟨Z1299,(R Z4999 u79 79),Z1299,Z1299⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z5974,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u57 Z2927 57),Z6902,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z715,Z4174,Z7540,Z715⟩,⟨(R Z1471 u61 61),Z5164,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2419,Z6270,Z2419,Z2419⟩,⟨Z3211,Z7002,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,Z7160,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4532 u103 103),Z7825,(R u68 Z1002 68)⟩,⟨(R u106 Z1746 106),Z5404,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2667,(R Z6638 u110 110),Z2667,Z2667⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3756,Z7299,(R (R Z329 u79 79) u103 103)⟩,⟨Z1152,(R Z4904 u79 79),Z1152,Z1152⟩,⟨Z1963,(R Z5718 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2780 117),Z6791,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4056 u79 79),Z7444,(R u4 Z566 4)⟩,⟨Z1331,(R Z5037 u79 79),Z1331,Z1331⟩,⟨Z2223,Z6038,Z2223,Z2223⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6922,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z765,Z4226,(R Z7639 u110 110),Z765⟩,⟨Z1505,(R Z5197 u103 103),Z1505,Z1505⟩,⟨Z2467,Z6338,Z2467,Z2467⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7028,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3582,Z7186,(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z4606,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1814 u103 103),Z5531,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2694,Z6719,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z366 68),Z3791,Z7344,(R u68 Z366 68)⟩,⟨Z1182,(R Z4928 u79 79),Z1182,Z1182⟩,⟨Z2000,Z5801,Z2000,Z2000⟩,⟨(R u53 Z2821 53),Z6839,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4094 u79 79),(R Z7464 u110 110),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1381 91),Z5061,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2267,Z6106,Z2267,Z2267⟩,⟨(R u121 Z3036 121),Z6939,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z859,(R Z4270 u103 103),Z7671,Z859⟩,⟨Z1567,Z5249,Z1567,Z1567⟩,⟨(R u128 Z2499 128),Z6422,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3333,Z7062,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7103 u110 110),(R u65 Z22 65)⟩,⟨Z914,Z4410,Z7751,Z914⟩,⟨(R u96 Z1637 96),Z5300,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2601,Z6510,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z208 65),Z3641,Z7235,(R u65 Z208 65)⟩,⟨Z1105,Z4672,Z1105,Z1105⟩,⟨(R u68 Z1859 68),Z5580,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6746,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z440,Z3859,(R Z7393 u110 110),Z440⟩,⟨Z1235,(R Z4972 u79 79),Z1235,Z1235⟩,⟨(R Z2078 u103 103),Z5857,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 Z2902 128),Z6884,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4120 u79 79),(R Z7508 u110 110),(R u14 Z672 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5129,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u62 Z2362 62),Z6206,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3093,Z6979,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,Z7134,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4498,(R Z7792 u110 110),Z970⟩,⟨(R u96 Z1653 96),Z5359,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2645,Z6557,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3692,Z7272,Z277⟩,⟨Z1126,Z4698,Z1126,Z1126⟩,⟨Z1935,Z5689,Z1935,Z1935⟩,⟨(R (R u117 Z2752 117) u125 125),Z6777,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u91 Z535 91),Z3884,Z7428,(R u91 Z535 91)⟩,⟨Z1310,(R (R Z5006 u79 79) u103 103),Z1310,Z1310⟩,⟨Z2189,Z5989,Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z6907,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z719,Z4190,Z7567,Z719⟩,⟨Z1476,Z5177,Z1476,Z1476⟩,⟨(R u109 Z2428 109),Z6294,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7006,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3538,(R Z7168 u110 110),(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),(R Z4538 u103 103),Z7835,(R u68 Z1010 68)⟩,⟨Z1761,Z5409,Z1761,Z1761⟩,⟨Z2671,(R Z6658 u110 110),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3761,(R Z7303 u110 110),(R u4 Z335 4)⟩,⟨Z1160,(R (R Z4910 u79 79) u103 103),Z1160,Z1160⟩,⟨(R Z1972 u110 110),(R Z5733 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2786 117),Z6800,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4066 u79 79),(R Z7449 u110 110),(R u68 Z581 68)⟩,⟨Z1337,(R Z5042 u79 79),Z1337,Z1337⟩,⟨(R Z2236 u105 105),Z6054,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6926,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4233,Z7644,(R Z783 u32 32)⟩,⟨(R u62 Z1509 62),Z5205,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2477 u64 64),Z6358,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u128 Z3307 128),Z7042,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3589,Z7192,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),Z4618,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,(R Z5538 u103 103),Z1818,Z1818⟩,⟨Z2703,Z6725,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z373 68),Z3801,Z7356,(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R Z4933 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,Z5811,Z2030,Z2030⟩,⟨(R u117 Z2836 117),(R Z6844 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4098 u79 79),Z7471,(R u14 Z656 14)⟩,⟨(R u91 Z1387 91),Z5072,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2271 106),Z6122,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6943,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z875,Z4290,Z7688,Z875⟩,⟨(R (R Z1574 u27 27) u32 32),Z5255,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6442,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,Z7068,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z7075,(R u1 Z5 1)⟩,⟨Z888,Z4303,Z7702,Z888⟩,⟨(R u96 Z1583 96),(R Z5263 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6469,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3596,Z7197,(R u68 Z171 68)⟩,⟨Z1076,Z4654,Z1076,Z1076⟩,⟨(R u4 Z1831 4),Z5566,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2709,Z6734,Z2709,Z2709⟩⟩,⟨⟨Z387,Z3826,Z7364,Z387⟩,⟨(R u96 Z1210 96),(R (R Z4941 u79 79) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2040,Z5840,Z2040,Z2040⟩,⟨Z2859,Z6853,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z661 14),(R Z4105 u79 79),(R Z7479 u110 110),(R u14 Z661 14)⟩,⟨(R u91 Z1392 91),Z5084,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2280 106),Z6138,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3073 u64 64),Z6953,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3425,(R Z7114 u110 110),(R u65 Z27 65)⟩,⟨Z940,(R Z4472 u103 103),(R Z7764 u110 110),Z940⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5311,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2609,Z6533,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z219 65),Z3651,Z7246,(R u65 Z219 65)⟩,⟨Z1114,Z4680,Z1114,Z1114⟩,⟨Z1871,(R Z5656 u103 103),Z1871,Z1871⟩,⟨(R (R u53 Z2736 53) u61 61),Z6758,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u106 Z482 106),Z3873,Z7404,(R u106 Z482 106)⟩,⟨(R u121 Z1271 121),(R Z4978 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),Z5867,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2914 57),Z6891,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z708,(R Z4146 u103 103),(R Z7518 u110 110),Z708⟩,⟨Z1436,Z5137,Z1436,Z1436⟩,⟨Z2406,Z6226,Z2406,Z2406⟩,⟨Z3098,Z6986,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7143,Z88⟩,⟨(R u4 Z982 4),Z4510,Z7805,(R u4 Z982 4)⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨Z2658,Z6578,Z2658,Z2658⟩⟩,⟨⟨Z290,Z3725,Z7281,Z290⟩,⟨Z1132,Z4717,Z1132,Z1132⟩,⟨Z1945,Z5695,Z1945,Z1945⟩,⟨(R u53 Z2757 53),Z6784,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3954,Z7435,(R u4 Z554 4)⟩,⟨Z1319,(R Z5022 u79 79),Z1319,Z1319⟩,⟨Z2200,Z6006,Z2200,Z2200⟩,⟨Z2946,Z6912,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4200,Z7586,Z724⟩,⟨Z1487,Z5183,Z1487,Z1487⟩,⟨Z2455,Z6310,Z2455,Z2455⟩,⟨(R u128 Z3245 128),Z7016,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3548,Z7179,(R u4 Z154 4)⟩,⟨Z1023,(R Z4552 u103 103),Z1023,Z1023⟩,⟨Z1782,(R Z5521 u103 103),Z1782,Z1782⟩,⟨Z2678,Z6678,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z346 4),Z3778,(R Z7328 u110 110),(R u4 Z346 4)⟩,⟨Z1174,(R Z4917 u79 79),Z1174,Z1174⟩,⟨Z1978,(R Z5742 u103 103),Z1978,Z1978⟩,⟨(R u53 Z2808 53),Z6820,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4078 u79 79) u103 103),Z7455,(R u68 Z590 68)⟩,⟨(R u91 Z1372 91),(R Z5048 u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z6932,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4242,Z7649,(R u1 Z819 1)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5228,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u128 Z2486 128),Z6378,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3317,Z7050,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7079,(R u1 Z12 1)⟩,⟨Z897,Z4374,(R Z7728 u110 110),Z897⟩,⟨(R u91 Z1590 91),Z5278,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2576,Z6482,Z2576,Z2576⟩⟩,⟨⟨Z175,Z3613,Z7205,Z175⟩,⟨Z1088,Z4659,Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z5571,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,Z6739,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z415 65),Z3830,Z7368,(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),(R Z4947 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2053,Z5846,Z2053,Z2053⟩,⟨(R Z2883 u64 64),(R Z6865 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4109 u79 79),(R Z7484 u110 110),(R u14 Z665 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5108,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2293,Z6150,Z2293,Z2293⟩,⟨(R u128 Z3084 128),(R Z6967 u110 110),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z7123,(R u65 Z31 65)⟩,⟨(R u91 Z948 91),Z4487,Z7782,(R u91 Z948 91)⟩,⟨(R u96 Z1646 96),Z5335,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,Z6542,Z2623,Z2623⟩⟩,⟨⟨(R u14 Z243 14),Z3682,Z7254,(R u14 Z243 14)⟩,⟨Z1119,Z4690,Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z5673,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6767,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3877,Z7412,(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),(R Z4996 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2178 106),Z5962,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2920 57),(R Z6897 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z712,Z4168,(R Z7527 u110 110),Z712⟩,⟨Z1450,Z5158,Z1450,Z1450⟩,⟨Z2410,Z6254,Z2410,Z2410⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6997 u110 110),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,(R Z7154 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z4526 u103 103),(R Z7819 u110 110),(R u4 Z989 4)⟩,⟨(R Z1737 u42 42),Z5400,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2663,(R Z6614 u110 110),Z2663,Z2663⟩⟩,⟨⟨Z304,Z3730,Z7296,Z304⟩,⟨Z1146,Z4725,Z1146,Z1146⟩,⟨Z1954,Z5702,Z1954,Z1954⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6788,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4053 u79 79),(R Z7440 u110 110),(R u4 Z561 4)⟩,⟨Z1326,(R Z5026 u79 79),Z1326,Z1326⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6917,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z731,(R Z4210 u103 103),Z7620,Z731⟩,⟨(R Z1498 u125 125),Z5191,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2461,Z6326,Z2461,Z2461⟩,⟨(R Z3263 u125 125),(R Z7023 u110 110),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3568,Z7183,(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z4601,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1793,Z5527,Z1793,Z1793⟩,⟨Z2689,Z6702,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z353 4),Z3786,(R Z7339 u110 110),(R u4 Z353 4)⟩,⟨Z1179,(R Z4923 u79 79),Z1179,Z1179⟩,⟨Z1988,(R Z5749 u103 103),Z1988,Z1988⟩,⟨(R u53 Z2818 53),Z6829,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4087 u79 79),Z7459,(R u14 Z602 14)⟩,⟨(R u91 Z1376 91),(R Z5055 u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2259,(R Z6086 u110 110),Z2259,Z2259⟩,⟨(R u121 Z3027 121),Z6936,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4258,Z7658,(R u65 Z845 65)⟩,⟨(R u96 Z1537 96),Z5232,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2490 128),Z6394,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3324,Z7058,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7085,(R u1 Z18 1)⟩,⟨Z908,Z4402,Z7741,Z908⟩,⟨(R u96 Z1634 96),Z5294,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2598,Z6498,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z202 65),Z3635,Z7228,(R u65 Z202 65)⟩,⟨Z1100,Z4669,Z1100,Z1100⟩,⟨(R u68 Z1853 68),Z5576,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6743,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3837,(R Z7384 u110 110),(R u65 Z427 65)⟩,⟨(R u96 Z1226 96),(R Z4967 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2071,Z5853,Z2071,Z2071⟩,⟨(R u128 Z2896 128),(R Z6874 u110 110),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4117 u79 79),Z7502,(R u14 Z669 14)⟩,⟨(R Z1420 u32 32),Z5112,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6174,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u128 Z3089 128),Z6973,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3469,Z7131,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z958 91),Z4493,(R Z7787 u110 110),(R u91 Z958 91)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5352 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2637,Z6550,Z2637,Z2637⟩⟩,⟨⟨Z270,Z3689,Z7262,Z270⟩,⟨Z1123,Z4694,Z1123,Z1123⟩,⟨Z1929,Z5679,Z1929,Z1929⟩,⟨(R u117 Z2747 117),Z6773,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z519 u27 27),Z3881,Z7423,(R Z519 u27 27)⟩,⟨Z1300,(R Z5001 u79 79),Z1300,Z1300⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z5978,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6903,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z716,Z4175,Z7546,Z716⟩,⟨(R Z1472 u61 61),Z5172,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2420,(R Z6278 u110 110),Z2420,Z2420⟩,⟨Z3231,Z7003,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3531,Z7161,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4533 u103 103),(R Z7827 u110 110),(R u68 Z1004 68)⟩,⟨(R u106 Z1749 106),Z5405,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2668,Z6642,Z2668,Z2668⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3758,Z7300,(R (R Z332 u79 79) u103 103)⟩,⟨Z1153,(R Z4905 u79 79),Z1153,Z1153⟩,⟨Z1966,(R Z5721 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2782 117),Z6796,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4058 u79 79),Z7446,(R u68 Z574 68)⟩,⟨Z1334,(R Z5038 u79 79),Z1334,Z1334⟩,⟨Z2224,Z6042,Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z6923,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z767,Z4228,Z7640,Z767⟩,⟨(R u14 Z1506 14),Z5199,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2469,Z6342,Z2469,Z2469⟩,⟨(R u128 Z3298 128),(R Z7031 u110 110),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3583,Z7188,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z4608,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,(R Z5533 u103 103),Z1815,Z1815⟩,⟨Z2697,Z6721,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z367 68),Z3794,Z7347,(R u68 Z367 68)⟩,⟨Z1186,(R Z4930 u79 79),Z1186,Z1186⟩,⟨Z2001,Z5804,Z2001,Z2001⟩,⟨(R u53 Z2822 53),Z6841,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4095 u79 79),Z7468,(R u14 Z653 14)⟩,⟨(R u91 Z1384 91),Z5066,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2268 u42 42),Z6109,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3037 121),Z6940,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z864,(R Z4272 u103 103),Z7673,Z864⟩,⟨Z1568,Z5251,Z1568,Z1568⟩,⟨(R u128 Z2500 128),Z6425,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3335,Z7063,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7107,(R u65 Z23 65)⟩,⟨Z915,Z4417,Z7754,Z915⟩,⟨(R u96 Z1638 96),Z5303,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2602,Z6514,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3642,Z7238,(R u65 Z212 65)⟩,⟨Z1107,Z4673,Z1107,Z1107⟩,⟨(R u68 Z1860 68),Z5581,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6748,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3860,Z7399,(R Z464 u42 42)⟩,⟨(R u57 Z1242 57),(R Z4973 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u103 103),Z5859,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2903 128),Z6885,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u14 Z676 14),Z4122,Z7509,(R u14 Z676 14)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5131,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u14 Z2363 14),Z6210,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3094,Z6980,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,Z7135,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z4499,Z7797,(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z5360,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6558,Z2646,Z2646⟩⟩,⟨⟨(R Z279 u78 78),Z3694,(R Z7274 u110 110),(R Z279 u78 78)⟩,⟨Z1127,Z4705,Z1127,Z1127⟩,⟨Z1937,Z5690,Z1937,Z1937⟩,⟨Z2753,Z6779,Z2753,Z2753⟩⟩,⟨⟨(R Z541 u79 79),Z3885,Z7429,(R Z541 u79 79)⟩,⟨Z1311,(R (R Z5007 u79 79) u103 103),Z1311,Z1311⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨(R u121 Z2936 121),Z6908,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z720,Z4192,Z7568,Z720⟩,⟨Z1478,Z5178,Z1478,Z1478⟩,⟨(R u109 Z2430 109),Z6298,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7007,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3540,Z7173,(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),(R Z4539 u103 103),(R Z7837 u110 110),(R u68 Z1012 68)⟩,⟨Z1765,Z5411,Z1765,Z1765⟩,⟨Z2672,Z6661,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z339 4),Z3762,Z7304,(R u4 Z339 4)⟩,⟨Z1161,(R Z4912 u79 79),Z1161,Z1161⟩,⟨Z1973,(R Z5734 u103 103),Z1973,Z1973⟩,⟨(R u117 Z2789 117),Z6801,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4067 u79 79),Z7450,(R u68 Z583 68)⟩,⟨Z1338,(R Z5043 u79 79),Z1338,Z1338⟩,⟨(R Z2237 u105 105),Z6058,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z2999,Z6927,Z2999,Z2999⟩⟩,⟨⟨(R u96 Z804 96),Z4234,Z7645,(R u96 Z804 96)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5207,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R Z2478 u64 64),Z6361,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7043,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3591,Z7193,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),Z4620,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),(R Z5539 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,(R Z6727 u110 110),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z377 68),Z3803,Z7357,(R u68 Z377 68)⟩,⟨(R Z1204 u32 32),(R Z4934 u79 79),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2032,Z5813,Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6845,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4100 u79 79),Z7474,(R u14 Z657 14)⟩,⟨(R u91 Z1388 91),Z5074,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2272 106),Z6126,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6944,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z879,Z4293,(R Z7693 u110 110),Z879⟩,⟨(R (R Z1576 u27 27) u32 32),Z5257,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7076,(R u1 Z6 1)⟩,⟨Z890,Z4304,Z7703,Z890⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5264 u103 103),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3606,(R Z7198 u110 110),(R u68 Z172 68)⟩,⟨Z1079,Z4656,Z1079,Z1079⟩,⟨(R u4 Z1833 4),Z5567,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,Z6736,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z389 1),Z3827,Z7365,(R u1 Z389 1)⟩,⟨Z1212,(R Z4943 u79 79),Z1212,Z1212⟩,⟨Z2044,Z5842,Z2044,Z2044⟩,⟨Z2878,Z6854,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z662 14),(R Z4106 u79 79),Z7480,(R u14 Z662 14)⟩,⟨(R u91 Z1393 91),Z5085,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2281 106),Z6142,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3074 u64 64),Z6956,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,Z7115,(R u65 Z28 65)⟩,⟨(R Z941 u27 27),Z4478,Z7770,(R Z941 u27 27)⟩,⟨(R u96 Z1643 96),Z5328,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2610,Z6537,Z2610,Z2610⟩⟩,⟨⟨Z225,Z3672,Z7248,Z225⟩,⟨Z1115,Z4681,Z1115,Z1115⟩,⟨(R u53 Z1874 53),(R Z5657 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R Z6760 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3874,(R Z7407 u110 110),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4991 u79 79) u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2099 57),Z5870,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2916 57),Z6892,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z709,(R Z4148 u103 103),Z7520,Z709⟩,⟨(R u96 Z1438 96),(R Z5141 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2407,Z6234,Z2407,Z2407⟩,⟨Z3102,Z6989,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,Z7145,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z4512,Z7806,(R u4 Z984 4)⟩,⟨(R Z1734 u42 42),Z5386,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z6594,Z2660,Z2660⟩⟩,⟨⟨Z301,Z3726,(R Z7287 u110 110),Z301⟩,⟨Z1134,Z4718,Z1134,Z1134⟩,⟨Z1947,Z5697,Z1947,Z1947⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6785,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z555 4),Z3958,Z7437,(R u4 Z555 4)⟩,⟨Z1320,(R Z5023 u79 79),Z1320,Z1320⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6913 u110 110),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z725,Z4206,(R Z7593 u110 110),Z725⟩,⟨(R Z1495 u125 125),Z5186,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2456,Z6314,Z2456,Z2456⟩,⟨(R u128 Z3246 128),(R Z7018 u110 110),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3550,Z7180,(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),Z4596,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1787,Z5523,Z1787,Z1787⟩,⟨Z2679,Z6682,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z347 4),Z3780,Z7333,(R u4 Z347 4)⟩,⟨Z1176,(R Z4918 u79 79),Z1176,Z1176⟩,⟨Z1982,(R Z5743 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2809 53),Z6823,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4080 u79 79) u103 103),Z7456,(R u68 Z592 68)⟩,⟨(R u91 Z1373 91),(R Z5050 u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2247,Z6077,Z2247,Z2247⟩,⟨(R u57 Z3011 57),Z6933,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4250,Z7650,(R u1 Z823 1)⟩,⟨(R u96 Z1527 96),Z5229,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2487,Z6382,Z2487,Z2487⟩,⟨Z3318,Z7053,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3386,Z7080,(R u1 Z13 1)⟩,⟨Z899,Z4375,Z7735,Z899⟩,⟨(R u91 Z1592 91),Z5281,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,Z6486,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3620,Z7206,(R u1 Z176 1)⟩,⟨Z1090,Z4660,Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5572,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,Z6740,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z418 65),Z3831,(R Z7373 u110 110),(R u65 Z418 65)⟩,⟨(R u96 Z1219 96),(R Z4948 u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2056,Z5847,Z2056,Z2056⟩,⟨(R u128 Z2890 128),(R Z6870 u110 110),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4110 u79 79),Z7486,(R u14 Z666 14)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5109,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u109 Z2336 109),(R Z6154 u110 110),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3086,Z6968,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R Z7124 u110 110),(R u65 Z32 65)⟩,⟨(R u91 Z952 91),Z4488,(R Z7783 u110 110),(R u91 Z952 91)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5336,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2634,Z6545,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z248 14),Z3683,Z7259,(R u14 Z248 14)⟩,⟨Z1120,Z4691,Z1120,Z1120⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5675,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2742 117),Z6768,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z515,Z3878,Z7414,Z515⟩,⟨(R u121 Z1280 121),(R Z4997 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),Z5966,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2922 57),Z6898,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z713,Z4169,Z7528,Z713⟩,⟨(R Z1469 u61 61),Z5159,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2411,Z6262,Z2411,Z2411⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6998,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,Z7158,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z4528 u103 103),Z7820,(R u4 Z990 4)⟩,⟨(R Z1738 u42 42),Z5402,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,Z6630,Z2665,Z2665⟩⟩,⟨⟨Z310,Z3732,Z7297,Z310⟩,⟨Z1150,Z4726,Z1150,Z1150⟩,⟨Z1957,Z5704,Z1957,Z1957⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6789 u110 110),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4054 u79 79),Z7441,(R u4 Z563 4)⟩,⟨Z1328,(R Z5028 u79 79),Z1328,Z1328⟩,⟨Z2221,Z6030,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z6920,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,(R Z4212 u103 103),Z7633,Z758⟩,⟨(R Z1499 u125 125),Z5194,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2463,Z6330,Z2463,Z2463⟩,⟨(R u128 Z3295 128),Z7024,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3570,(R Z7184 u110 110),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z4602,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1805,Z5528,Z1805,Z1805⟩,⟨Z2690,Z6713,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z361 68),Z3787,Z7340,(R u68 Z361 68)⟩,⟨Z1180,(R Z4925 u79 79),Z1180,Z1180⟩,⟨Z1995,Z5798,Z1995,Z1995⟩,⟨(R u53 Z2819 53),Z6830,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4088 u79 79),Z7461,(R u109 Z644 109)⟩,⟨(R u91 Z1377 91),Z5057,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2264 u42 42),Z6094,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3028 121),Z6937,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4266,Z7661,(R u65 Z849 65)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5234,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u128 Z2497 128),Z6402,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3325,Z7059,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7086,(R u65 Z20 65)⟩,⟨Z911,Z4404,Z7742,Z911⟩,⟨(R u96 Z1635 96),Z5295,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2599,Z6502,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z206 65),Z3637,Z7229,(R u65 Z206 65)⟩,⟨Z1101,Z4670,Z1101,Z1101⟩,⟨(R u68 Z1854 68),Z5577,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R Z6744 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3854,Z7385,(R u65 Z430 65)⟩,⟨(R u96 Z1228 96),(R (R Z4968 u79 79) u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2072,Z5854,Z2072,Z2072⟩,⟨(R u128 Z2899 128),(R Z6878 u110 110),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4118 u79 79),Z7503,(R u14 Z670 14)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5114,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6190,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R u128 Z3090 128),Z6976,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3472,Z7132,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z961 91),Z4494,Z7788,(R u91 Z961 91)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5354,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2639,(R Z6553 u110 110),Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),Z3690,Z7263,(R Z275 u78 78)⟩,⟨Z1124,Z4696,Z1124,Z1124⟩,⟨Z1931,Z5687,Z1931,Z1931⟩,⟨(R u117 Z2748 117),Z6774,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3882,Z7424,(R u91 Z522 91)⟩,⟨Z1302,(R (R Z5003 u79 79) u103 103),Z1302,Z1302⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5982,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z2930 121),Z6905,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z717,Z4178,Z7554,Z717⟩,⟨(R Z1473 u61 61),Z5174,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2421,Z6282,Z2421,Z2421⟩,⟨(R (R Z3232 u61 61) u64 64),Z7004,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3534,(R Z7163 u110 110),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R Z4534 u103 103),(R Z7833 u110 110),(R u68 Z1006 68)⟩,⟨(R u106 Z1752 106),Z5407,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2669,Z6646,Z2669,Z2669⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3759,Z7301,(R (R Z333 u79 79) u103 103)⟩,⟨Z1154,(R Z4907 u79 79),Z1154,Z1154⟩,⟨Z1969,(R Z5722 u103 103),Z1969,Z1969⟩,⟨(R u117 Z2783 117),Z6797,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4060 u79 79),Z7447,(R u68 Z577 68)⟩,⟨Z1335,(R Z5039 u79 79),Z1335,Z1335⟩,⟨Z2232,Z6046,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6924,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u14 Z771 14),Z4230,Z7641,(R u14 Z771 14)⟩,⟨(R u62 Z1507 62),Z5201,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2472,Z6350,Z2472,Z2472⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7038,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3585,Z7190,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z4610,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1816 u103 103),(R Z5535 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2699,Z6722,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z371 68),Z3799,(R Z7349 u110 110),(R u68 Z371 68)⟩,⟨Z1195,(R Z4931 u79 79),Z1195,Z1195⟩,⟨Z2002,Z5806,Z2002,Z2002⟩,⟨(R u117 Z2833 117),Z6842,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4096 u79 79),Z7469,(R u14 Z654 14)⟩,⟨(R u91 Z1385 91),Z5067,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2269 106),Z6110,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6941,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z869,Z4278,(R Z7674 u110 110),Z869⟩,⟨Z1569,Z5252,Z1569,Z1569⟩,⟨(R Z2502 u110 110),Z6426,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3337,(R Z7064 u110 110),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7108,(R u65 Z24 65)⟩,⟨Z916,Z4418,(R Z7755 u110 110),Z916⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5304,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2606,(R Z6518 u110 110),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z213 65),Z3644,Z7239,(R u65 Z213 65)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨(R u68 Z1862 68),Z5583,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z6749,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z469,Z3861,Z7400,Z469⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4974 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2080 u103 103),Z5861,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2904,Z6886,Z2904,Z2904⟩⟩,⟨⟨(R u14 Z677 14),Z4126,Z7510,(R u14 Z677 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5132,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6214,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u128 Z3095 128),Z6982,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,Z7139,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),Z4500,(R Z7799 u110 110),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),(R Z5366 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6561,Z2647,Z2647⟩⟩,⟨⟨(R Z280 u78 78),Z3696,Z7275,(R Z280 u78 78)⟩,⟨Z1128,Z4708,Z1128,Z1128⟩,⟨Z1939,Z5692,Z1939,Z1939⟩,⟨(R u53 Z2754 53),Z6781,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z546,Z3886,(R Z7430 u110 110),Z546⟩,⟨Z1313,(R (R Z5008 u79 79) u103 103),Z1313,Z1313⟩,⟨Z2194,Z5994,Z2194,Z2194⟩,⟨(R u121 Z2938 121),Z6909,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z721,Z4197,(R Z7574 u110 110),Z721⟩,⟨Z1479,Z5179,Z1479,Z1479⟩,⟨(R u109 Z2439 109),Z6302,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R Z3237 u61 61),Z7009,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3545,Z7176,(R u4 Z151 4)⟩,⟨(R u68 Z1013 68),(R Z4540 u103 103),(R Z7838 u110 110),(R u68 Z1013 68)⟩,⟨Z1770,Z5412,Z1770,Z1770⟩,⟨Z2674,Z6662,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z340 4),Z3763,Z7305,(R u4 Z340 4)⟩,⟨Z1163,(R Z4914 u79 79),Z1163,Z1163⟩,⟨(R Z1974 u110 110),(R Z5735 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2805 u126 126),(R Z6802 u110 110),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4068 u79 79),Z7451,(R u68 Z586 68)⟩,⟨Z1339,(R Z5044 u79 79),Z1339,Z1339⟩,⟨(R Z2238 u105 105),Z6061,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u57 Z3000 57),(R Z6928 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4237,Z7646,(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1517 14),Z5223,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2479 u64 64),Z6362,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7044,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3593,Z7194,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4650,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),Z5552,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2705,Z6728,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z378 68),Z3806,(R Z7358 u110 110),(R u68 Z378 68)⟩,⟨(R Z1206 u32 32),(R Z4936 u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2033,Z5815,Z2033,Z2033⟩,⟨(R u117 Z2845 117),Z6846,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4101 u79 79),(R Z7475 u110 110),(R u14 Z658 14)⟩,⟨(R u91 Z1389 91),Z5079,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2275,Z6129,Z2275,Z2275⟩,⟨Z3052,Z6949,Z3052,Z3052⟩⟩,⟨⟨Z882,Z4298,Z7694,Z882⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5259 u103 103),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6453,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,Z7071,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7077,(R u1 Z8 1)⟩,⟨Z892,Z4310,Z7706,Z892⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5265 u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6474,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3610,Z7199,(R u68 Z173 68)⟩,⟨Z1082,Z4657,Z1082,Z1082⟩,⟨(R u4 Z1834 4),Z5568,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2713,Z6737,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z392 1),Z3828,(R Z7366 u110 110),(R u1 Z392 1)⟩,⟨(R u96 Z1213 96),(R Z4945 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2046,Z5843,Z2046,Z2046⟩,⟨(R Z2880 u64 64),Z6860,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4107 u79 79),Z7481,(R u14 Z663 14)⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨(R u106 Z2282 106),Z6145,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),Z6964,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3428,Z7118,(R u65 Z29 65)⟩,⟨(R Z942 u27 27),Z4480,(R Z7778 u110 110),(R Z942 u27 27)⟩,⟨(R u96 Z1644 96),(R Z5329 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2611,Z6538,Z2611,Z2611⟩⟩,⟨⟨Z228,Z3675,Z7251,Z228⟩,⟨Z1116,Z4682,Z1116,Z1116⟩,⟨(R u117 Z1903 117),(R Z5660 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6761,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z493,Z3875,Z7408,Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4993 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2176 106),Z5954,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2917 57),Z6894,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z710,Z4154,Z7522,Z710⟩,⟨(R u96 Z1439 96),(R Z5142 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2408,Z6238,Z2408,Z2408⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6992,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3500,Z7146,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R Z4518 u103 103),Z7810,(R u4 Z986 4)⟩,⟨Z1735,Z5387,Z1735,Z1735⟩,⟨Z2661,Z6602,Z2661,Z2661⟩⟩,⟨⟨Z302,Z3727,Z7290,Z302⟩,⟨Z1135,Z4719,Z1135,Z1135⟩,⟨Z1948,Z5698,Z1948,Z1948⟩,⟨(R u53 Z2759 53),Z6786,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4050 u79 79),Z7438,(R u4 Z557 4)⟩,⟨Z1322,(R Z5024 u79 79),Z1322,Z1322⟩,⟨Z2212,(R Z6014 u110 110),Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z6914,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z727,Z4208,(R Z7601 u110 110),Z727⟩,⟨(R Z1496 u125 125),Z5187,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2458,Z6318,Z2458,Z2458⟩,⟨(R u128 Z3247 128),Z7019,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3551,Z7181,(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),Z4598,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,Z5525,Z1788,Z1788⟩,⟨Z2680,(R Z6690 u110 110),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z351 4),Z3783,Z7334,(R u4 Z351 4)⟩,⟨Z1177,(R Z4920 u79 79),Z1177,Z1177⟩,⟨Z1984,(R Z5746 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z6824,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z595,(R Z4085 u79 79),(R Z7457 u110 110),Z595⟩,⟨(R u91 Z1374 91),(R Z5051 u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2248,Z6078,Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z6934,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4251,(R Z7656 u110 110),(R u65 Z840 65)⟩,⟨(R u96 Z1528 96),Z5230,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2488 128),(R Z6386 u110 110),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3388,Z7083,(R u1 Z14 1)⟩,⟨Z901,(R Z4380 u103 103),(R Z7737 u110 110),Z901⟩,⟨Z1594,Z5282,Z1594,Z1594⟩,⟨Z2582,Z6493,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z180 1),Z3632,Z7209,(R u1 Z180 1)⟩,⟨Z1093,Z4662,Z1093,Z1093⟩,⟨(R u68 Z1848 68),Z5573,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,Z6741,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z421 65),Z3833,(R Z7379 u110 110),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),(R Z4949 u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2068,Z5849,Z2068,Z2068⟩,⟨(R u128 Z2893 128),Z6871,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4111 u79 79),Z7495,(R u14 Z667 14)⟩,⟨(R Z1418 u27 27),Z5110,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6162,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3087,Z6971,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3462,Z7128,(R u65 Z33 65)⟩,⟨(R u91 Z954 91),Z4490,Z7784,(R u91 Z954 91)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5337,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2635,Z6546,Z2635,Z2635⟩⟩,⟨⟨Z251,Z3684,Z7260,Z251⟩,⟨Z1121,Z4692,Z1121,Z1121⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5676,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2744 117),Z6769,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3879,(R Z7419 u110 110),(R Z517 u27 27)⟩,⟨Z1288,(R Z4998 u79 79),Z1288,Z1288⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z5970,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u57 Z2926 57),Z6901,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z714,Z4170,(R Z7535 u110 110),Z714⟩,⟨(R Z1470 u61 61),Z5162,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2418,Z6266,Z2418,Z2418⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7001,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3506,(R Z7159 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z4530 u103 103),Z7824,(R u68 Z999 68)⟩,⟨(R u106 Z1743 106),Z5403,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,Z6634,Z2666,Z2666⟩⟩,⟨⟨(R Z328 u79 79),Z3754,Z7298,(R Z328 u79 79)⟩,⟨Z1151,Z4727,Z1151,Z1151⟩,⟨Z1962,Z5706,Z1962,Z1962⟩,⟨(R u53 Z2763 53),Z6790,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4055 u79 79),Z7442,(R u4 Z564 4)⟩,⟨Z1329,(R Z5036 u79 79),Z1329,Z1329⟩,⟨Z2222,Z6034,Z2222,Z2222⟩,⟨(R u121 Z2974 121),Z6921,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z762 14),Z4220,Z7634,(R u14 Z762 14)⟩,⟨Z1500,Z5196,Z1500,Z1500⟩,⟨Z2465,(R Z6334 u110 110),Z2465,Z2465⟩,⟨(R u128 Z3296 128),(R Z7027 u110 110),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3581,Z7185,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z4604,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1813 u103 103),Z5529,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2693,Z6716,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z365 68),Z3789,Z7343,(R u68 Z365 68)⟩,⟨Z1181,(R (R Z4926 u79 79) u103 103),Z1181,Z1181⟩,⟨Z1998,Z5799,Z1998,Z1998⟩,⟨(R u53 Z2820 53),(R Z6835 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4093 u79 79),Z7462,(R u109 Z645 109)⟩,⟨(R u91 Z1379 91),Z5059,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2266 u42 42),Z6102,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6938,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4268,(R Z7669 u110 110),(R u65 Z851 65)⟩,⟨Z1553,(R Z5247 u103 103),Z1553,Z1553⟩,⟨Z2498,Z6409,Z2498,Z2498⟩,⟨Z3331,Z7061,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7087,(R u65 Z21 65)⟩,⟨Z913,Z4406,(R Z7750 u110 110),Z913⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5297,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2600,Z6509,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z207 65),Z3639,(R Z7234 u110 110),(R u65 Z207 65)⟩,⟨Z1103,Z4671,Z1103,Z1103⟩,⟨(R u68 Z1857 68),Z5578,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6745,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z436 u105 105),Z3858,(R Z7388 u110 110),(R Z436 u105 105)⟩,⟨Z1231,(R Z4970 u79 79),Z1231,Z1231⟩,⟨(R Z2077 u103 103),Z5856,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u128 Z2900 128),(R Z6879 u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4119 u79 79),Z7507,(R u14 Z671 14)⟩,⟨(R u91 Z1424 91),(R Z5127 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6193,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3092,(R Z6978 u110 110),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3475,(R Z7133 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z4496,(R Z7791 u110 110),Z966⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5356,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2644,(R Z6554 u110 110),Z2644,Z2644⟩⟩,⟨⟨(R Z276 u78 78),Z3691,Z7266,(R Z276 u78 78)⟩,⟨Z1125,Z4697,Z1125,Z1125⟩,⟨Z1933,Z5688,Z1933,Z1933⟩,⟨(R u117 Z2751 117),(R Z6775 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3883,Z7425,(R u91 Z529 91)⟩,⟨Z1305,(R (R Z5005 u79 79) u103 103),Z1305,Z1305⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z5986,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u121 Z2932 121),Z6906,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z718,Z4186,(R Z7562 u110 110),Z718⟩,⟨Z1475,Z5175,Z1475,Z1475⟩,⟨(R Z2425 u45 45),Z6286,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7005 u110 110),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3536,(R Z7167 u110 110),(R u4 Z148 4)⟩,⟨(R u68 Z1008 68),(R Z4536 u103 103),Z7834,(R u68 Z1008 68)⟩,⟨(R u106 Z1755 106),Z5408,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2670,Z6654,Z2670,Z2670⟩⟩,⟨⟨Z334,Z3760,Z7302,Z334⟩,⟨Z1155,(R Z4909 u79 79),Z1155,Z1155⟩,⟨(R Z1971 u110 110),(R Z5724 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2785 117),Z6798,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4065 u79 79),Z7448,(R u68 Z580 68)⟩,⟨Z1336,(R Z5041 u79 79),Z1336,Z1336⟩,⟨Z2233,Z6050,Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z6925,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z773 14),Z4232,Z7643,(R u14 Z773 14)⟩,⟨(R u14 Z1508 14),Z5202,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2475 u64 64),Z6354,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7041,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3586,Z7191,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z4612,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1817 u103 103),(R Z5537 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2701,Z6724,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z372 68),Z3800,Z7353,(R u68 Z372 68)⟩,⟨Z1198,(R Z4932 u79 79),Z1198,Z1198⟩,⟨Z2003,Z5808,Z2003,Z2003⟩,⟨(R u117 Z2834 117),Z6843,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4097 u79 79),(R Z7470 u110 110),(R u14 Z655 14)⟩,⟨(R u91 Z1386 91),Z5070,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2270 106),Z6114,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),(R Z6942 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z873,Z4286,(R Z7678 u110 110),Z873⟩,⟨Z1573,Z5253,Z1573,Z1573⟩,⟨Z2507,(R Z6434 u110 110),Z2507,Z2507⟩,⟨Z3341,Z7066,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,Z7109,(R u65 Z25 65)⟩,⟨Z917,Z4419,(R Z7759 u110 110),Z917⟩,⟨(R u96 Z1640 96),Z5307,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2607,Z6522,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3647,Z7242,(R u65 Z214 65)⟩,⟨Z1110,Z4676,Z1110,Z1110⟩,⟨(R u68 Z1863 68),Z5585,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z6754,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3866,Z7401,(R u106 Z470 106)⟩,⟨(R u121 Z1268 121),(R Z4975 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u103 103),Z5863,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2905 128),Z6887,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z706,Z4134,Z7512,Z706⟩,⟨(R u96 Z1431 96),Z5134,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6218 u110 110),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R u128 Z3096 128),Z6983,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,(R Z7141 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),Z4502,Z7800,(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),(R Z5369 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z6562,Z2648,Z2648⟩⟩,⟨⟨Z281,Z3719,(R Z7279 u110 110),Z281⟩,⟨Z1129,Z4710,Z1129,Z1129⟩,⟨Z1941,Z5693,Z1941,Z1941⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6782,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3930 u103 103),Z7431,(R u4 Z548 4)⟩,⟨Z1316,(R (R Z5009 u79 79) u103 103),Z1316,Z1316⟩,⟨Z2196,Z5998,Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z6910,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z722,Z4198,Z7575,Z722⟩,⟨Z1481,Z5180,Z1481,Z1481⟩,⟨(R (R Z2452 u79 79) u103 103),Z6306,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 Z3243 128),Z7010,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3546,Z7177,(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z4542 u103 103),(R Z7843 u110 110),(R u68 Z1015 68)⟩,⟨Z1771,Z5414,Z1771,Z1771⟩,⟨Z2675,Z6666,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z341 4),Z3775,Z7310,(R u4 Z341 4)⟩,⟨Z1167,(R Z4915 u79 79),Z1167,Z1167⟩,⟨(R Z1975 u110 110),(R Z5737 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,(R Z6814 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z587 68),(R Z4074 u79 79),Z7453,(R u68 Z587 68)⟩,⟨Z1340,(R Z5046 u79 79),Z1340,Z1340⟩,⟨(R Z2239 u105 105),Z6066,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u57 Z3001 57),Z6929,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z811,Z4238,Z7647,Z811⟩,⟨(R u62 Z1518 62),(R Z5224 u103 103),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2480 u64 64),Z6366,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7048,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3594,Z7195,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4652,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),Z5555,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2706,Z6732,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z379 68),Z3809,Z7359,(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R Z4938 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2034,Z5838,Z2034,Z2034⟩,⟨(R u117 Z2847 117),Z6850,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4103 u79 79),Z7476,(R u14 Z659 14)⟩,⟨(R u91 Z1390 91),Z5081,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2278,Z6130,Z2278,Z2278⟩,⟨Z3061,Z6950,Z3061,Z3061⟩⟩,⟨⟨Z885,Z4301,Z7699,Z885⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5261 u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6454,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,Z7072,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39211 ok39211)
