import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543085061) (lf 90117) (lf 90117)) (node (lf 3959775243) (lf 1153022669206519822) (lf 3959775243) (lf 3959775243)) (lf 44535388872717) (lf 958515)) (node (node (lf 11610988683) (lf 1080962877219536948) (lf 11610988683) (lf 11610988683)) (node (lf 6863008549520194945170) (lf 8117423173124600873008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 51132995510293) (lf 141304224719069)) (node (node (lf 7895918115861830975622) (lf 126455917625396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124557991190806554) (lf 1576329145188270158) (lf 3244315)) (node (node (lf 122608365592719) (lf 139652607492186) (lf 122608365592719) (lf 122608365592719)) (lf 1441185969645944864) (lf 1941675) (lf 3227993))) (node (node (node (lf 1155205) (lf 12214255623) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 6936804515414115024916) (lf 97318390243469) (lf 97318390243469)) (lf 1695823) (lf 2007157)) (node (node (lf 1140973581) (lf 819749693805674540) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 1153024871048380472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798002144061571270) (lf 115457101795695841518534718)) (node (node (lf 14563942553) (lf 112162668904506) (lf 14563942553) (lf 14563942553)) (lf 4094074925) (lf 811075) (lf 3506479)) (node (node (lf 11476983971) (lf 140754333990944) (lf 11476983971) (lf 11476983971)) (lf 13490495683) (lf 16175177933) (lf 3408231))) (node (node (node (lf 1187975) (lf 688135) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 7969840201240773361690) (lf 3288719405) (lf 3288719405)) (lf 1712209) (lf 8523800663)) (node (node (lf 1204243) (lf 98961684070446) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 8117459208518689669180) (lf 135801968320663) (lf 135801968320663)) (lf 51133398278171) (lf 3195139)) (node (node (lf 14698373275) (lf 117661435084876) (lf 14698373275) (lf 14698373275)) (lf 1564735) (lf 1108016365787996358) (lf 3440955)) (node (node (lf 30239724199971) (lf 140749837197368) (lf 30239724199971) (lf 30239724199971)) (lf 8486466157489704943750) (lf 8523735119) (lf 3473779))) (node (node (node (lf 1812062219) (lf 1106040) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 6936804525309719674918) (lf 1466419) (lf 1466419)) (lf 5839167571) (lf 113643491687329514818043960)) (node (node (lf 10182836929063844724740) (lf 983086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974313) (lf 1153042463637340222) (lf 101717107974313) (lf 101717107974313)) (lf 51133398294605) (lf 3244301)) (node (node (lf 14832607381) (lf 14630469716) (lf 14832607381) (lf 14832607381)) (lf 139650796044470) (lf 909421) (lf 3440973)) (node (node (lf 11342766245) (lf 7010591487311040937996) (lf 11342766245) (lf 11342766245)) (lf 1663051) (lf 132507192074449) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 1089582) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 1153029266276384782) (lf 12550758563) (lf 12550758563)) (lf 100344827939109294114947084) (lf 811091)) (node (node (lf 13758734477) (lf 13825720398) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 8117540266714912718896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 102762974726246480931749908) (lf 141304224522429)) (node (node (lf 5972893719) (lf 139650057355316) (lf 5972893719) (lf 5972893719)) (lf 9224227824150620029098) (lf 140202699612367) (lf 3244321)) (node (node (lf 8191210140627843072142) (lf 138553901154406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13624713411) (lf 2056395) (lf 3391835))) (node (node (node (lf 122887) (lf 12482723847) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 1153025968144105492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 52232104501263) (lf 8389566549)) (node (node (lf 2214731789) (lf 102266124582956) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 7969930289725995352120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798001593970114710) (lf 141304358887647)) (node (node (lf 50031738707987) (lf 12482936890) (lf 50031738707987) (lf 50031738707987)) (lf 11658900734477227950124) (lf 15637979301) (lf 3391797)) (node (node (lf 10773096719422698307588) (lf 936845486160740400) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1630279) (lf 1941677) (lf 3391851))) (node (node (node (lf 1253509) (lf 14362001415) (lf 1253509) (lf 1253509)) (node (lf 7583703087) (lf 6789194540624220913696) (lf 7583703087) (lf 7583703087)) (lf 12396576851988690042896) (lf 7986667575)) (node (node (lf 5570207763) (lf 1135007169977434158) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 8117540273311982485564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 104576584825608357357961242) (lf 3416479)) (node (node (lf 12684894363) (lf 13691191372) (lf 12684894363) (lf 12684894363)) (lf 4228309039) (lf 1108016365720617126) (lf 3244349)) (node (node (lf 127005875314855) (lf 972880880249536572) (lf 127005875314855) (lf 127005875314855)) (lf 7047094345) (lf 17114734831) (lf 3375481))) (node (node (node (lf 10403045515) (lf 16912539772) (lf 10403045515) (lf 10403045515)) (node (lf 3959840803) (lf 7010591507102250238000) (lf 3959840803) (lf 3959840803)) (lf 6107586579) (lf 1007707)) (node (node (lf 12147957909) (lf 9297978767246163886132) (lf 12147957909) (lf 12147957909)) (node (lf 833265998702641304) (lf 1153042465382170712) (lf 833265998702641304) (lf 833265998702641304)) (lf 1567320846287716428) (lf 3211535)) (node (node (lf 990895282853200020) (lf 16912449620) (lf 990895282853200020) (lf 990895282853200020)) (lf 4228358201) (lf 892971) (lf 3178833)) (node (node (lf 11879653541) (lf 7969849200743446724620) (lf 11879653541) (lf 11879653541)) (lf 6107521091) (lf 141303419314385) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 98961684070407) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 6493929535256949604372) (lf 33538124898317) (lf 33538124898317)) (lf 121510062301381) (lf 2023669)) (node (node (lf 9961593089371192508422) (lf 14631026778) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996995749) (lf 7010609525898806263864) (lf 103915996995749) (lf 103915996995749)) (lf 103367511432038939215151126) (lf 9445872513899808129212)) (node (node (lf 5972959257) (lf 12214501430) (lf 5972959257) (lf 5972959257)) (lf 9224227823600260169882) (lf 122609976598687) (lf 3162407)) (node (node (lf 10805829785) (lf 139654083887216) (lf 10805829785) (lf 10805829785)) (lf 14161633475) (lf 8389533805) (lf 3539291))) (node (node (node (lf 1171591) (lf 13690830855) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 7969786155846221561878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 122609573945487) (lf 16980549813)) (node (node (lf 9731956877) (lf 11543412780) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 8191345261806441168952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 66526426865689) (lf 9445881521099734106302)) (node (node (lf 10671579283) (lf 9298140900131284402234) (lf 10671579283) (lf 10671579283)) (lf 12685107373) (lf 129757942939812) (lf 3359031)) (node (node (lf 11611185315) (lf 846777891659677752) (lf 11611185315) (lf 11611185315)) (lf 127008023060679) (lf 1957999) (lf 3408241))) (node (node (node (lf 1384593) (lf 14630469639) (lf 1384593) (lf 1384593)) (node (lf 7583703057) (lf 7969822190140798730272) (lf 7583703057) (lf 7583703057)) (lf 132505178579145) (lf 16577781975)) (node (node (lf 12013723795) (lf 13690830894) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 1153043563014766652) (lf 3825655833) (lf 3825655833)) (lf 122610379350227) (lf 3383707)) (node (node (lf 12684845197) (lf 117661569302606) (lf 12684845197) (lf 12684845197)) (lf 69823216705591) (lf 66527500754985) (lf 3440961)) (node (node (lf 8486322021408760414342) (lf 140750239850558) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14564270279) (lf 17114718415) (lf 3473785))) (node (node (node (lf 13624369291) (lf 17046757502) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 8191183127821809025072) (lf 12550840499) (lf 12550840499)) (lf 14698569923) (lf 2056411)) (node (node (lf 10256777027746147745798) (lf 8486340042399976734772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 34638710399027) (lf 16980353229) (lf 3195157)) (node (node (lf 122606352326811) (lf 131955757547606) (lf 122606352326811) (lf 122606352326811)) (lf 4228325409) (lf 811083) (lf 3391829)) (node (node (lf 15637815465) (lf 1153003977508569102) (lf 15637815465) (lf 15637815465)) (lf 13758980235) (lf 9445818464107210014896) (lf 3473791)))) (node (node (node (node (lf 106501) (lf 12080701492) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 7010555462912068419604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8707800064226900869260) (lf 2023603)) (node (node (lf 927820697673220230) (lf 1294456) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973625493) (lf 7969840217733447778360) (lf 101716973625493) (lf 101716973625493)) (lf 119311441649815) (lf 14093884496544902529118)) (node (node (lf 14563877015) (lf 131953610063926) (lf 14563877015) (lf 14563877015)) (lf 8389107771) (lf 1144036915530088606) (lf 3457325)) (node (node (lf 3422871587) (lf 828739303894351884) (lf 3422871587) (lf 3422871587)) (lf 46734412161093) (lf 8389500973) (lf 3277151))) (node (node (node (lf 204807) (lf 13825064967) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169870) (lf 7969786158045244817434) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8781587041621250719886) (lf 8121147495)) (node (node (lf 14026940557) (lf 131952938975276) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 7969849227131725791292) (lf 101717107859607) (lf 101717107859607)) (lf 14564376728) (lf 17249059068)) (node (node (lf 12550627475) (lf 138550948364346) (lf 12550627475) (lf 12550627475)) (lf 139100905971885) (lf 108203214782563847118798886) (lf 3522871)) (node (node (lf 12148121765) (lf 972878681226281016) (lf 12148121765) (lf 12148121765)) (lf 7896134315035445444742) (lf 7584210991) (lf 3506545))) (node (node (node (lf 1646761) (lf 16107233392) (lf 1646761) (lf 1646761)) (node (lf 131953275011240) (lf 1153025968949411872) (lf 131953275011240) (lf 131953275011240)) (lf 1080978823360118928) (lf 66527500640313)) (node (node (lf 7748434236364146507923) (lf 14362001454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 1153035866567475262) (lf 8120639541) (lf 8120639541)) (lf 9224371956933029609626) (lf 3260681)) (node (node (lf 14832378005) (lf 138552290541646) (lf 14832378005) (lf 14832378005)) (lf 140200551866551) (lf 15638257833) (lf 3547567)) (node (node (lf 3288670245) (lf 140752253116508) (lf 3288670245) (lf 3288670245)) (lf 15638012101) (lf 13577312605488510992432) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 1294382) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388643) (lf 7969840213335401267248) (lf 12282388643) (lf 12282388643)) (lf 48933972369429) (lf 14020088513050675347516)) (node (node (lf 118208171532435) (lf 1035926877187506228) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665770) (lf 69825364451415) (lf 3211543)) (node (node (lf 122608365609119) (lf 126458467762266) (lf 122608365609119) (lf 122608365609119)) (lf 4094042145) (lf 109412288176133264657432618) (lf 3359063)) (node (node (lf 3959791659) (lf 6789194530728616263694) (lf 3959791659) (lf 3959791659)) (lf 14698504387) (lf 9445818463007429755056) (lf 1294341))))) (node (node (node (node (node (lf 90119) (lf 11543085063) (lf 90119) (lf 90119)) (node (lf 11611234467) (lf 1153024868229808142) (lf 11611234467) (lf 11611234467)) (lf 51132727140365) (lf 974947)) (node (node (lf 13758472331) (lf 12215107638) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 1153025970023153712) (lf 1482805) (lf 1482805)) (lf 102762974726248130400632900) (lf 141304224719037)) (node (node (lf 7896026202252887867526) (lf 131953475846196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105016045559979) (lf 122610245099727) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 1144034160576233562) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1441185969377509408) (lf 2056431) (lf 3277145))) (node (node (node (lf 1220741) (lf 12214919222) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 7969822183543728963604) (lf 103915728511117) (lf 103915728511117)) (lf 52232238784583) (lf 8389599349)) (node (node (lf 2214731791) (lf 11543101484) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 7969849224932702535736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8191327264458147414166) (lf 141304358953199)) (node (node (lf 14564139161) (lf 8486421110491804434490) (lf 14564139161) (lf 14564139161)) (lf 8389107765) (lf 811043) (lf 3277107)) (node (node (lf 12013854883) (lf 828759095103651888) (lf 12013854883) (lf 12013854883)) (lf 13758931139) (lf 16175177901) (lf 3424615))) (node (node (node (lf 1253511) (lf 1106004) (lf 1253511) (lf 1253511)) (node (lf 62125695688749) (lf 1153024869035114522) (lf 62125695688749) (lf 62125695688749)) (lf 62127843434573) (lf 8523800631)) (node (node (lf 1543675923) (lf 12080021550) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1153030368875036732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 52232909905947) (lf 3227907)) (node (node (lf 120409073901723) (lf 119860458373196) (lf 120409073901723) (lf 120409073901723)) (lf 4228341815) (lf 1108016365787996326) (lf 3473723)) (node (node (lf 56628540203047) (lf 140749837393976) (lf 56628540203047) (lf 56628540203047)) (lf 7047028807) (lf 8523735087) (lf 3506547))) (node (node (node (lf 9597722763) (lf 16912449541) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 7010591501604692099110) (lf 3691421747) (lf 3691421747)) (lf 6107603027) (lf 13872496542763149099064)) (node (node (lf 10182981044251920580612) (lf 16912449582) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974297) (lf 1153043563148984382) (lf 101717107974297) (lf 101717107974297)) (lf 68725718605909) (lf 3260685)) (node (node (lf 14832607373) (lf 15435874388) (lf 14832607373) (lf 14832607373)) (lf 1144019321196298398) (lf 893027) (lf 3457357)) (node (node (lf 11879653543) (lf 7969822179145682452492) (lf 11879653543) (lf 11879653543)) (lf 5302231115) (lf 132507192074417) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 376839) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 1153030365788028942) (lf 12550758539) (lf 12550758539)) (lf 100344827939107644646129676) (lf 811059)) (node (node (lf 7527046280383705464964) (lf 1035941174596911182) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568007182266614972436) (lf 1153040263674527792) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1761367) (lf 9445872513900345131228)) (node (node (lf 2214797333) (lf 102266795671606) (lf 2214797333) (lf 2214797333)) (lf 9224227824150620029082) (lf 122610245034143) (lf 3277089)) (node (node (lf 8191210140077751713934) (lf 139653412798566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14161584323) (lf 1663147) (lf 3440987))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1153040261795479572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 100949364644900102929465414) (lf 8389566517)) (node (node (lf 3288604689) (lf 112161729380396) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 1153035866164822072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1777753) (lf 141304358887615)) (node (node (lf 50031738707979) (lf 117660227125306) (lf 50031738707979) (lf 50031738707979)) (lf 103916399665325) (lf 16443285669) (lf 3424565)) (node (node (lf 10773132748219717271556) (lf 972874283179769904) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 56630687948871) (lf 16980484301) (lf 3457387))) (node (node (node (lf 1384581) (lf 14362402902) (lf 1384581) (lf 1384581)) (node (lf 3288703017) (lf 7969786161343779700768) (lf 3288703017) (lf 3288703017)) (lf 101553901283135817486237712) (lf 17114783975)) (node (node (lf 1812127763) (lf 918836583665713198) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 1153040264479834172) (lf 1515577) (lf 1515577)) (lf 104576584825608357357895706) (lf 3482023)) (node (node (lf 14832378011) (lf 138552156323916) (lf 14832378011) (lf 14832378011)) (lf 8523341879) (lf 1908841) (lf 3350935)) (node (node (lf 127005875298467) (lf 990895278759051324) (lf 127005875298467) (lf 127005875298467)) (lf 7047159881) (lf 16175194319) (lf 3408249))) (node (node (node (lf 11476787339) (lf 17046683653) (lf 11476787339) (lf 11476787339)) (node (lf 3959840787) (lf 7305739412282139934768) (lf 3959840787) (lf 3959840787)) (lf 14698602707) (lf 1007675)) (node (node (lf 810731505810817156) (lf 7527109350565335220276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040758936) (lf 1153043564893814872) (lf 101717040758936) (lf 101717040758936)) (lf 139103053766861) (lf 3244303)) (node (node (lf 990895282853200012) (lf 17046683732) (lf 990895282853200012) (lf 990895282853200012)) (lf 4228358193) (lf 909411) (lf 3211601)) (node (node (lf 12416524453) (lf 1153025967607234572) (lf 12416524453) (lf 12416524453)) (lf 13893214411) (lf 141303419314353) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 12080021509) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 6493947549655459119124) (lf 26941055082509) (lf 26941055082509)) (lf 114912724033677) (lf 2007251)) (node (node (lf 113810124955787) (lf 1080983767940464730) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916265447589) (lf 7231970454783723536440) (lf 103916265447589) (lf 103916265447589)) (lf 122610110882003) (lf 9335178535360133824700)) (node (node (lf 10268893333) (lf 117659958689846) (lf 10268893333) (lf 10268893333)) (lf 1548349) (lf 140202699579551) (lf 3309863)) (node (node (lf 10805829777) (lf 16912449656) (lf 10805829777) (lf 10805829777)) (lf 945866985711370435) (lf 7584194637) (lf 3277149))) (node (node (node (lf 1237127) (lf 13691314252) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1153024868766679062) (lf 26941189316623) (lf 26941189316623)) (lf 122609439695047) (lf 2007221)) (node (node (lf 11879456911) (lf 117659287601196) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407757334) (lf 1153042463234687032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12691760790363645214744) (lf 9445881521099733975230)) (node (node (lf 10671579275) (lf 126456320278586) (lf 10671579275) (lf 10671579275)) (lf 139100906021037) (lf 134156257886372) (lf 3408183)) (node (node (lf 12148056227) (lf 846777893270290488) (lf 12148056227) (lf 12148056227)) (lf 118211393151171) (lf 7584211047) (lf 3441009))) (node (node (node (lf 1646737) (lf 14630838362) (lf 1646737) (lf 1646737)) (node (lf 132503030833321) (lf 1153022670414479392) (lf 132503030833321) (lf 132503030833321)) (lf 132505178579089) (lf 16577781943)) (node (node (lf 14161207443) (lf 13825065006) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 1153029269497610302) (lf 8120639543) (lf 8120639543)) (lf 122610245066907) (lf 3178761)) (node (node (lf 14832328845) (lf 119860592590926) (lf 14832328845) (lf 14832328845)) (lf 69823216705583) (lf 66528037642313) (lf 3473729)) (node (node (lf 1035927981128999046) (lf 140754334236734) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 15638012103) (lf 1974385) (lf 3506553))) (node (node (node (lf 7453250302387237781643) (lf 139646433427463) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 1153022671488221232) (lf 12148170915) (lf 12148170915)) (lf 14698569875) (lf 2056379)) (node (node (lf 10256777044238889312262) (lf 112162266251316) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 33539064487963) (lf 138553297944780) (lf 3277077)) (node (node (lf 105014166282391) (lf 14362280022) (lf 105014166282391) (lf 105014166282391)) (lf 4228259873) (lf 811051) (lf 3424597)) (node (node (lf 15637881001) (lf 1153009475066789902) (lf 15637881001) (lf 15637881001)) (lf 13893198019) (lf 8892402629997261095088) (lf 3506559)))) (node (node (node (node (lf 172037) (lf 98964099989511) (lf 172037) (lf 172037)) (node (lf 90673421238059478307602444) (lf 7231916391796985692180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8707854109071898132620) (lf 2056403)) (node (node (lf 927828394321764486) (lf 16912728188) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702591025301) (lf 8117414170323392626744) (lf 134702591025301) (lf 134702591025301)) (lf 122609976631495) (lf 14093884496544902529086)) (node (node (lf 12416393365) (lf 12214796342) (lf 12416393365) (lf 12416393365)) (lf 33539064504365) (lf 1144036915530023070) (lf 3359023)) (node (node (lf 11208532131) (lf 140754333843470) (lf 11208532131) (lf 11208532131)) (lf 11953832472922519257092) (lf 7315497005) (lf 3318163))) (node (node (node (lf 598023) (lf 13825531982) (lf 598023) (lf 598023)) (node (lf 91277957943850287122137102) (lf 6936804518712649908250) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8781650092566125297806) (lf 8121147479)) (node (node (lf 11879587985) (lf 11543707692) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 8117423179721670639676) (lf 105015642841239) (lf 105015642841239)) (lf 119311374549144) (lf 17249059056)) (node (node (lf 14698111123) (lf 139650460008506) (lf 14698111123) (lf 14698111123)) (lf 16980091061) (lf 108203214782563297027211302) (lf 3277113)) (node (node (lf 6641602578041397330052) (lf 972878682836893752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8486430125394151096454) (lf 8523735143) (lf 3359091))) (node (node (node (lf 7379454317793767374980) (lf 983045) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131953275011216) (lf 1153040262600785952) (lf 131953275011216) (lf 131953275011216)) (lf 1080978823360086160) (lf 13872496543863466164312)) (node (node (lf 1220629) (lf 14630469678) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 8117540274411494113342) (lf 8120639529) (lf 8120639529)) (lf 9224362949183415074970) (lf 3293449)) (node (node (lf 14832607393) (lf 139651802185806) (lf 14832607393) (lf 14832607393)) (lf 140200551866527) (lf 16175145161) (lf 3195205)) (node (node (lf 3825541157) (lf 6789194529629104635916) (lf 3825541157) (lf 3825541157)) (lf 14564335817) (lf 13577312605488510795824) (lf 3375485))) (node (node (node (lf 9887652990688889487364) (lf 131951999451182) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 1153024870511509552) (lf 12282388627) (lf 12282388627)) (lf 51132995624981) (lf 14020088513050675216444)) (node (node (lf 118209782145171) (lf 98964100251700) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665754) (lf 69825364451407) (lf 3227927)) (node (node (lf 122606218076303) (lf 131956025983066) (lf 122606218076303) (lf 122606218076303)) (lf 3825606689) (lf 1958125) (lf 3424599)) (node (node (lf 3154468899) (lf 1153018271159943182) (lf 3154468899) (lf 3154468899)) (lf 14698504331) (lf 974965) (lf 1294469))))) (node (node (node (node (node (lf 548871) (lf 11543830572) (lf 548871) (lf 548871)) (node (lf 12550774955) (lf 7969849201842958352398) (lf 12550774955) (lf 12550774955)) (lf 100344827939109294114947140) (lf 974931)) (node (node (lf 11611021453) (lf 12483543098) (lf 11611021453) (lf 11611021453)) (node (lf 31339638464533) (lf 7969876242132420296752) (lf 31339638464533) (lf 31339638464533)) (lf 102762974726248130400632852) (lf 141304224653533)) (node (node (lf 1677910037) (lf 12080578612) (lf 1677910037) (lf 1677910037)) (lf 105016045559963) (lf 140202699612375) (lf 3178785)) (node (node (lf 8191075032088930599054) (lf 131956831289446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1441184869865881632) (lf 1958091) (lf 3342681))) (node (node (node (lf 1351813) (lf 12482723845) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 1153022669609173012) (lf 103915460010125) (lf 103915460010125)) (lf 44535523106831) (lf 8121131093)) (node (node (lf 3288473615) (lf 98967589650476) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 8117423177522647384120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076798002144061571222) (lf 141304358953183)) (node (node (lf 7969822190145161576596) (lf 8855355991966666555450) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389107757) (lf 16443580613) (lf 3309875)) (node (node (lf 801734203301724323) (lf 846773493613166640) (lf 801734203301724323) (lf 801734203301724323)) (lf 13758963909) (lf 2072813) (lf 3457383))) (node (node (node (lf 1646727) (lf 8053751815) (lf 1646727) (lf 1646727)) (node (lf 3288719401) (lf 1153025968546758682) (lf 3288719401) (lf 3288719401)) (lf 62127843418129) (lf 7986798679)) (node (node (lf 1812111379) (lf 100061195714606) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 7969930291925018607676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 52232909840411) (lf 3260675)) (node (node (lf 120409073868939) (lf 126457528238156) (lf 120409073868939) (lf 120409073868939)) (lf 4228341807) (lf 1071984270166769830) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 140754334187576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5973286981) (lf 7449731119) (lf 3539315))) (node (node (node (lf 11476770955) (lf 16912523388) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 8117414160427787976742) (lf 3959857203) (lf 3959857203)) (lf 6107619411) (lf 1024123)) (node (node (lf 10268876947) (lf 17046683694) (lf 10268876947) (lf 10268876947)) (node (lf 101717040857256) (lf 1153042464039993412) (lf 101717040857256) (lf 101717040857256)) (lf 68725718605901) (lf 3326221)) (node (node (lf 846764701211852940) (lf 16107044948) (lf 846764701211852940) (lf 846764701211852940)) (lf 139650796044446) (lf 1007725) (lf 3490125)) (node (node (lf 12416524455) (lf 1153022669072302092) (lf 12416524455) (lf 12416524455)) (lf 6107537483) (lf 132507191877809) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 1105966) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 1153040261392826382) (lf 837764100167843978) (lf 837764100167843978)) (lf 114912724082885) (lf 679987)) (node (node (lf 1171471) (lf 1294420) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 1153042462697816112) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 48934106587159) (lf 9445872513900345131196)) (node (node (lf 5972893717) (lf 112162400469046) (lf 5972893717) (lf 5972893717)) (lf 9224227824150619963546) (lf 140202699612319) (lf 3178789)) (node (node (lf 1318945) (lf 16107110512) (lf 1318945) (lf 1318945)) (lf 13624729795) (lf 1126030764565676202) (lf 3473755))) (node (node (node (lf 319495) (lf 13690830853) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 1153043560330412052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 100949364644900102929465358) (lf 7852433461)) (node (node (lf 5436088337) (lf 9371864818334892130348) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 8117540271112959230008) (lf 1499191) (lf 1499191)) (lf 66526426882133) (lf 141304358756543)) (node (node (lf 1270046982567772170) (lf 119859250413626) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 12685107381) (lf 134156258181316) (lf 3473717)) (node (node (lf 99517145063587) (lf 140749300326448) (lf 99517145063587) (lf 99517145063587)) (lf 98530627489893313900199942) (lf 16980484269) (lf 3285391))) (node (node (node (lf 1646725) (lf 14630469637) (lf 1646725) (lf 1646725)) (node (lf 3288702993) (lf 6936804522011184791584) (lf 3288702993) (lf 3288702993)) (lf 12396716465226540220432) (lf 17114783959)) (node (node (lf 3422740499) (lf 981886979388424238) (lf 3422740499) (lf 3422740499)) (node (lf 3825655861) (lf 8560280145480326545468) (lf 3825655861) (lf 3825655861)) (lf 104576584816600607743361050) (lf 3514795)) (node (node (lf 12684845205) (lf 139651667968076) (lf 12684845205) (lf 12684845205)) (lf 8523341871) (lf 66528037642343) (lf 3375425)) (node (node (lf 819747502366670982) (lf 936853182742134846) (lf 819747502366670982) (lf 819747502366670982)) (lf 13490512069) (lf 17114718439) (lf 3424633))) (node (node (node (lf 13624270987) (lf 17046741118) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 7969822198936891752496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14430134467) (lf 2072827)) (node (node (lf 1237015) (lf 8043618184630142189620) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1153049062854688862) (lf 101716906541208) (lf 101716906541208)) (lf 14832853197) (lf 3260687)) (node (node (lf 990895282450497676) (lf 119861129461846) (lf 990895282450497676) (lf 990895282450497676)) (lf 4228358177) (lf 909387) (lf 3244369)) (node (node (lf 15637749925) (lf 1153040261258608652) (lf 15637749925) (lf 15637749925)) (lf 13758980291) (lf 141303419117745) (lf 3408255)))) (node (node (node (node (lf 1597603) (lf 12080685108) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 6493974571253223391252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8707854109071898132676) (lf 2007219)) (node (node (lf 711647915559436422) (lf 15436333158) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447573) (lf 7305757431078695960632) (lf 103916265447573) (lf 103916265447573)) (lf 122610110881991) (lf 2089087)) (node (node (lf 10805780631) (lf 119858981978166) (lf 10805780631) (lf 10805780631)) (lf 4094124085) (lf 140202699514015) (lf 3375405)) (node (node (lf 88521290481808) (lf 17046683768) (lf 88521290481808) (lf 88521290481808)) (lf 1613893) (lf 7584194605) (lf 3342685))) (node (node (node (lf 1368199) (lf 13825064965) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 1153040261929697302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8781650092566125297862) (lf 2023543)) (node (node (lf 14026940559) (lf 119858310889516) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091751) (lf 1153043562746331192) (lf 105015777091751) (lf 105015777091751)) (lf 12691900403601495359512) (lf 9408965512754617893054)) (node (node (lf 12550660251) (lf 131953878499386) (lf 12550660251) (lf 12550660251)) (lf 16980091067) (lf 57731273252903) (lf 3424567)) (node (node (lf 11611218085) (lf 855785090914435128) (lf 11611218085) (lf 11611218085)) (lf 127008023044291) (lf 8523751535) (lf 3457393))) (node (node (node (lf 1384601) (lf 15436144742) (lf 1384601) (lf 1384601)) (node (lf 132503030833297) (lf 8117414157129253093408) (lf 132503030833297) (lf 132503030833297)) (lf 1080978823360118984) (lf 16577650871)) (node (node (lf 12013756563) (lf 688174) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 7969885257028256448574) (lf 66524279136281) (lf 66524279136281)) (lf 9224371956933029675210) (lf 3211529)) (node (node (lf 14832607387) (lf 131955220676686) (lf 14832607387) (lf 14832607387)) (lf 69823216672815) (lf 66528037642281) (lf 3506497)) (node (node (lf 3288670247) (lf 140751984681048) (lf 3288670247) (lf 3288670247)) (lf 14027399365) (lf 62129454063665) (lf 3539321))) (node (node (node (lf 1155085) (lf 11544018988) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 7010609521500759752752) (lf 12148170899) (lf 12148170899)) (lf 981902380672499858) (lf 2072701)) (node (node (lf 118208171548823) (lf 113261777895476) (lf 118208171548823) (lf 118208171548823)) (lf 34638576115739) (lf 1826911) (lf 3326229)) (node (node (lf 122606352326807) (lf 138552827412566) (lf 122606352326807) (lf 122606352326807)) (lf 4094107697) (lf 1007659) (lf 3473749)) (node (node (lf 1400875) (lf 1153011674090078222) (lf 1400875) (lf 1400875)) (lf 14698537163) (lf 9445818464107209818288) (lf 3539327)))) (node (node (node (node (lf 303109) (lf 12214255621) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 7674638249566820237332) (lf 97318390292645) (lf 97318390292645)) (lf 8707854107422429315212) (lf 1728691)) (node (node (lf 927828394254614662) (lf 17046945918) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702859460757) (lf 8191201146618365050936) (lf 134702859460757) (lf 134702859460757)) (lf 118211661586583) (lf 14093884496544902398014)) (node (node (lf 14563877013) (lf 138550679928886) (lf 14563877013) (lf 14563877013)) (lf 68723570860085) (lf 1144036915261587614) (lf 3408175)) (node (node (lf 11476967587) (lf 828747000475746330) (lf 11476967587) (lf 11476967587)) (lf 11953868501719538221060) (lf 1974509) (lf 3514795))) (node (node (node (lf 598033) (lf 688133) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 7969822186842263846938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8781650092566125265038) (lf 8121147447)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 1153025970828460092) (lf 100617327796375) (lf 100617327796375)) (lf 14564262040) (lf 17249042672)) (node (node (lf 12550627467) (lf 113263388508236) (lf 12550627467) (lf 12550627467)) (lf 16980091053) (lf 128108608413863) (lf 3359035)) (node (node (lf 1368103) (lf 990893079735795768) (lf 1368103) (lf 1368103)) (lf 8486466154191170060422) (lf 7449927759) (lf 3391859))) (node (node (node (lf 1006739467) (lf 1089656) (lf 1006739467) (lf 1006739467)) (node (lf 131953274978448) (lf 1153042461624074272) (lf 131953274978448) (lf 131953274978448)) (lf 1080978823225868432) (lf 13872496543863466164280)) (node (node (lf 46732801122323) (lf 15435874350) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120639513) (lf 1153040264614051902) (lf 8120639513) (lf 8120639513)) (lf 9224371956382669815962) (lf 3178765)) (node (node (lf 12684796045) (lf 14362001492) (lf 12684796045) (lf 12684796045)) (lf 140200551833759) (lf 16175145129) (lf 3260741)) (node (node (lf 7046766629) (lf 7969786150348663422988) (lf 7046766629) (lf 7046766629)) (lf 15638077641) (lf 13577312604388730732592) (lf 3391869))) (node (node (node (lf 9887797105876965343236) (lf 12080889908) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 7674701315354766327856) (lf 12550824099) (lf 12550824099)) (lf 51133264076821) (lf 14020088513050138345532)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550600218) (lf 69825364418639) (lf 3277079)) (node (node (lf 122608365592731) (lf 14630715482) (lf 122608365592731) (lf 122608365592731)) (lf 1441185969646010416) (lf 2056429) (lf 3473751)) (node (node (lf 3959808043) (lf 6936804512115580141582) (lf 3959808043) (lf 3959808043)) (lf 1679437) (lf 958563) (lf 1294343))))) (node (node (node (node (node (lf 548875) (lf 376837) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 1153025967741452302) (lf 11611234443) (lf 11611234443)) (lf 100344237589254090412032012) (lf 974899)) (node (node (lf 13758505101) (lf 13691502668) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 7969930285327948841008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 102762974708232082422267924) (lf 141304224653501)) (node (node (lf 2214797335) (lf 138550545711156) (lf 2214797335) (lf 2214797335)) (lf 105015911211163) (lf 122610245099679) (lf 3211553)) (node (node (lf 8191210140627843104918) (lf 15436021862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13356277955) (lf 1958059) (lf 3359067))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 1153024868632461332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 52232238784527) (lf 8121131061)) (node (node (lf 5435957263) (lf 100067101294636) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1153025970560024632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798002144061472918) (lf 141304358953151)) (node (node (lf 1269787) (lf 113262180548666) (lf 1269787) (lf 1269787)) (lf 68723570810925) (lf 16443580581) (lf 3375413)) (node (node (lf 1351717) (lf 855780692867924016) (lf 1351717) (lf 1351717)) (lf 918844288368394372) (lf 1941709) (lf 3359083))) (node (node (node (lf 1187973) (lf 14362386518) (lf 1187973) (lf 1187973)) (node (lf 3288719377) (lf 1153040262198132762) (lf 3288719377) (lf 3288719377)) (lf 12396716465226540220488) (lf 7986798647)) (node (node (lf 3422724115) (lf 12214255662) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 1153035866433257532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 104576584825608357357961290) (lf 3293443)) (node (node (lf 8043618172539877081226) (lf 131955086458956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8523341883) (lf 1108013067185733798) (lf 3522875)) (node (node (lf 88859811120682653817520134) (lf 855787289937690684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5973352521) (lf 16175194343) (lf 3252619))) (node (node (node (lf 13624254603) (lf 16912449543) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 6936804530807277813808) (lf 3959873587) (lf 3959873587)) (lf 6107586627) (lf 1040507)) (node (node (lf 12147925139) (lf 100067638165556) (lf 12147925139) (lf 12147925139)) (node (lf 101717040857240) (lf 1153043563551637572) (lf 101717040857240) (lf 101717040857240)) (lf 68725718556749) (lf 3162383)) (node (node (lf 990879889287708812) (lf 983124) (lf 990879889287708812) (lf 990879889287708812)) (lf 139650796011678) (lf 893003) (lf 3457359)) (node (node (lf 15637749927) (lf 1153024868095590412) (lf 15637749927) (lf 15637749927)) (lf 6107553867) (lf 132507057856721) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 8053440519) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1153049057485979662) (lf 1417261) (lf 1417261)) (lf 121509793849541) (lf 111830139851395718072385586)) (node (node (lf 9961448974183116652550) (lf 14362591318) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 1153043562209460272) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038939215151174) (lf 9445872513900345000124)) (node (node (lf 3825475609) (lf 113261912113206) (lf 3825475609) (lf 3825475609)) (lf 9224218816401005428890) (lf 140202699579599) (lf 3195173)) (node (node (lf 158331889188880) (lf 138554572243056) (lf 158331889188880) (lf 158331889188880)) (lf 14161600707) (lf 1941613) (lf 3490139))) (node (node (node (lf 581639) (lf 13691297868) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 6789194535126662774806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122609573945543) (lf 2072821)) (node (node (lf 5436219409) (lf 113261241024556) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 1153040264211398712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66526426865737) (lf 9445881521099734106334)) (node (node (lf 1270064574753816586) (lf 8486484160886587736122) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 139100906021045) (lf 134156258181284) (lf 3522869)) (node (node (lf 99517413499043) (lf 140754334122032) (lf 99517413499043) (lf 99517413499043)) (lf 98531217821735768226848774) (lf 15906480301) (lf 3375473))) (node (node (node (lf 1253521) (lf 14630821978) (lf 1253521) (lf 1253521)) (node (lf 7583703085) (lf 7010591498306157215776) (lf 7583703085) (lf 7583703085)) (lf 132505178595533) (lf 17114783927)) (node (node (lf 10134659219) (lf 12482723886) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 1153042463503122492) (lf 66524279136309) (lf 66524279136309)) (lf 104576584825607806998102042) (lf 3547567)) (node (node (lf 14832328853) (lf 13825114190) (lf 14832328853) (lf 14832328853)) (lf 34638576148527) (lf 62129454243913) (lf 3408193)) (node (node (lf 1035920284480454790) (lf 972881979761164350) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14027399367) (lf 16040911055) (lf 3449251))) (node (node (node (lf 11476885643) (lf 17046683655) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 8117396151526836600880) (lf 12282405043) (lf 12282405043)) (lf 14430134419) (lf 2089211)) (node (node (lf 10256632912558071889926) (lf 102266661453876) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1531963) (lf 16980353243) (lf 3178773)) (node (node (lf 990895282853150860) (lf 126458199326806) (lf 990895282853150860) (lf 990895282853150860)) (lf 4228325425) (lf 909355) (lf 3260753)) (node (node (lf 12416589993) (lf 1153002877996924942) (lf 12416589993) (lf 12416589993)) (lf 14698520779) (lf 9445818464107210014928) (lf 3441023)))) (node (node (node (node (lf 7158066364012550996100) (lf 12080021511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 6789194534027151147028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8117504253868195217548) (lf 2023635)) (node (node (lf 7600770206283894702214) (lf 16107421808) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859493557) (lf 7674692312553558081592) (lf 134702859493557) (lf 134702859493557)) (lf 135804653084887) (lf 69826438225983)) (node (node (lf 12416393367) (lf 126456051843126) (lf 12416393367) (lf 12416393367)) (lf 4094124077) (lf 1004422578034032798) (lf 3440941)) (node (node (lf 2617548835) (lf 139654889193596) (lf 2617548835) (lf 2617548835)) (lf 46734412128323) (lf 8389501005) (lf 3244383))) (node (node (node (lf 1630343) (lf 13825515598) (lf 1630343) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 6789194537325686030362) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 8191291231262545068174) (lf 8523817079)) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 7674701321951836094524) (lf 105015777091735) (lf 105015777091735)) (lf 14564376776) (lf 141304359002353)) (node (node (lf 14698143899) (lf 12483231802) (lf 14698143899) (lf 14698143899)) (lf 12685058221) (lf 108203214782563847118798918) (lf 3473719)) (node (node (lf 12148088997) (lf 891813887933464632) (lf 12148088997) (lf 12148088997)) (lf 127008023109831) (lf 7584211023) (lf 3482023))) (node (node (node (lf 1646745) (lf 16107217008) (lf 1646745) (lf 1646745)) (node (lf 97318323159184) (lf 1153024869437767712) (lf 97318323159184) (lf 97318323159184)) (lf 941365585509941392) (lf 66528440295481)) (node (node (lf 14161240211) (lf 138546787287086) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 7969930293024530235454) (lf 3825639465) (lf 3825639465)) (lf 9224371956933029675162) (lf 3227913)) (node (node (lf 12684894357) (lf 13825409102) (lf 12684894357) (lf 12684894357)) (lf 105015911309471) (lf 16175145191) (lf 3522881)) (node (node (lf 7046766631) (lf 140751984877656) (lf 7046766631) (lf 7046766631)) (lf 14564270277) (lf 13577312605488510992464) (lf 3187075))) (node (node (node (lf 42334217674763) (lf 98966650126382) (lf 42334217674763) (lf 42334217674763)) (node (lf 12550856883) (lf 7674692308155511570480) (lf 12550856883) (lf 12550856883)) (lf 51133264076883) (lf 14020088513050675347548)) (node (node (lf 118209782161559) (lf 12080283700) (lf 118209782161559) (lf 118209782161559)) (lf 32439015923739) (lf 52232909938767) (lf 3162391)) (node (node (lf 105014166282383) (lf 139652339056726) (lf 105014166282383) (lf 105014166282383)) (lf 4094107681) (lf 614443) (lf 3490133)) (node (node (lf 3154485291) (lf 1153012773601722382) (lf 3154485291) (lf 3154485291)) (lf 13893197963) (lf 9445818464106941382832) (lf 8926461959)))) (node (node (node (node (lf 565253) (lf 12214902838) (lf 565253) (lf 565253)) (node (lf 103915728511141) (lf 7969786154746709934100) (lf 103915728511141) (lf 103915728511141)) (lf 8707854109071898083468) (lf 1126035163149123762)) (node (node (lf 1187857) (lf 1080990365010231398) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 8560136028093227171896) (lf 134702322458773) (lf 134702322458773)) (lf 135804116066455) (lf 14093884496544365527102)) (node (node (lf 12416458905) (lf 139650191573046) (lf 12416458905) (lf 12416458905)) (lf 68723570860077) (lf 843875) (lf 3457327)) (node (node (lf 12013838499) (lf 828750299010629664) (lf 12013838499) (lf 12013838499)) (lf 112713432342723) (lf 16980517101) (lf 3359079))) (node (node (node (lf 79791760605869320014184452) (lf 1089620) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1153022670011826202) (lf 1450033) (lf 1450033)) (lf 8781650092016033906830) (lf 8523800679)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 1153029269363392572) (lf 105015642742935) (lf 105015642742935)) (lf 1794139) (lf 3162371)) (node (node (lf 14698111115) (lf 13690896460) (lf 14698111115) (lf 14698111115)) (lf 1135011022429913260) (lf 135805189808295) (lf 3391803)) (node (node (lf 30239724216359) (lf 990893081346408504) (lf 30239724216359) (lf 30239724216359)) (lf 8486466157489772093574) (lf 7449927727) (lf 3424627))) (node (node (node (lf 1812045835) (lf 983047) (lf 1812045835) (lf 1812045835)) (node (lf 1080961228892078224) (lf 1153043561135718432) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1728595) (lf 13872496543863466033208)) (node (node (lf 46732801155093) (lf 16107044910) (lf 46732801155093) (lf 46732801155093)) (node (lf 94300641405253634983526424) (lf 8191345265104976052286) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1810525) (lf 3195149)) (node (node (lf 14832279693) (lf 117655797940308) (lf 14832279693) (lf 14832279693)) (lf 105015844192414) (lf 1080992019110232232) (lf 3162439)) (node (node (lf 7046832169) (lf 6936804511016068513804) (lf 7046832169) (lf 7046832169)) (lf 15638143177) (lf 141303419363561) (lf 3416479))) (node (node (node (lf 9887797121270329483268) (lf 1035926880945750068) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550824083) (lf 7969849220534656024624) (lf 12550824083) (lf 12550824083)) (lf 48933972254741) (lf 114852565098911132447113276)) (node (node (lf 6715326495144419672198) (lf 119858847760436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178115550791936065562) (lf 1576329145188302934) (lf 3162395)) (node (node (lf 122608365592727) (lf 138553095848026) (lf 122608365592727) (lf 122608365592727)) (lf 1441185969646010400) (lf 1941707) (lf 3178841)) (node (node (lf 3154468875) (lf 7010591488410552565774) (lf 3154468875) (lf 3154468875)) (lf 51132727140421) (lf 958547) (lf 1294471))))))
set_option maxRecDepth 524288 in
private def p26992 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1edc3b34c1b89f21a6260cc7e70d9e0df25c9c665172619e260bc265050d30563fa8b9098272f3c6074c1183f20c5c5e34c0f84c60b341574c0d969e1d0a605c45f0c3d2ca6594860e935f26bc01f4c09807e26bc03f4c078b921ac2602c5870455300e2e385429803144c5d8477f964e1d3229bc5bb0a6d1b5e3e386d7007d1db63b6803e8def1dfc3eb86f68f7b1f7c3de860e8db31b6401f4bf9831e2fe437d46f18fb21bc24d7cbf70da926864e289af06f626825ffc96109ce250a5fec4e509c624fa5a2c97f129613844b446df968a1b7a5fdc26504ce23a239ac7cf0e691efe3e787bf0c1d1ca63ef87288dcf1f5c3734781831e1e045fcc7c70e112fde3ec86de97eb02ec02d46f980561be40784bf3872a120a5f8c03f0352074c36a46d98db2038c3d686f2969700fc5a5878297df114c02d476d8dae1f1c3b64bed83de095a5f5c0b500b52fa60b1822a95fb2bf41be4be7960218a42b3867697cb19c42e883f50d6a185c26a4bc98ce2136426b858517912f8e26d858d08e611c41038be18406005a05ec0bd032a015c22d4bdf826a2c361988b0c97bb09fc13e8b8697b71d1c3ac879097b319bc32585cd0d612f5e335835114bd2f5605d819497a70c9456747ab8f561ac23bdc7cf0ef52f463ac8746979f1cdc3d2c7b70f492d5e335835116ad2f3612082388fd31fa439e869b8cce1a6c30382f897972c9c3ed4bc98c2e1ad22bec57d0af60d745784bc78cd60d0c5ab4b5d8a3e2d725e2c3ab0a6d01ce041807295df2bbc5e1c1ef05d92f06192824107012efe1ec805a977b152c2f74bbb8ce62bdc1878af904fa09fc5c54bb98b3e1aea37fc18f025a1c143eb86fe976f1c2c5dacb4b007d2bde339858b0412082c57b4bb388ca1242368c6d10e291eae30c83088af31eac2bc4bb18b921aba5d7c64d0d5d2e26339861d04fa09fc5c484dc8fbb19cc26b861d06211b2636487dc975b110c2ed4bab84ee2d9a5d4c13509712e962d78ba4974f08141988ba5811208b23c3c7eb0f0d2c8e1ac82e4828b19cc0a283fb16462e8a34fc6670d3d2e8e339820b028a0c3a58fc673163d2e863ee87df0e9d2e7e2e58b3a94bf190c34e437786ee297a5adc67304ee2d6a25cc67304ee0d5c18544b7896e015c25c425b8ce60d6c35a425984b6014412c4b9d8ce6050c5bc4b9b8caa03f416444a78e2a0862251c4a70c2e128a5ccc5c30cce190c1aa869a972f0fdc1f98016972b199c33b8b9396ca2e46333863f0b761a6a29dc51f0a7523ee31488fa971f1adc3584b8d83ce078429747a9960e1a623d3c6d10f4e15e23c7c579046a1ea43ef871c8d9b1b343c747898fbe1e225c5c3fb17130fe400b4b8787e20fb400b4b858d32116622c8788970701c41c880d7002d2e0619985ad04512dfe2d7833116b12df612785d896f71e8c3f74b7988d6141c26e4b778c8213f434c47638f6e1d8a5bac44108752dce2ec8b718fba1f7c3d8471b8b2a2d7c2ec871b0fd61eba5b7c5af16752db623184e1098d2dae333869a96d318bc2d2852e96cf195407e82c496cb2d443f44b638c3a12a2365c6670d951e8e3e787a296c307f411a4b5f83ee090c11a42e785ce15e25aec3ab0a751b2e0fb834d0d951c7e2bc878d0f6e1eaa365c6a10fe21b2c38f824104692d6e1ab830896b302241174b5784ce0be21ebc3d709792d5623586550a0e03f425446998cce1a625a9c78716a31fac3ed4b4f8f6e1c7a5a6c0cf01d5073601a81cc8e7700fc39d8b4b8f5a1b6213dc27b0c3e034c16242ab870e0eea150c2a10c2a0aaa5a4c03503c607325a3c6f1168b1f643834b4388d6135a5a0c27106112cfe13782c4943b186430e84a0943728742098a1a892f124c24b861e967b008c08d805a966b14f41e98b3495e7066c0dd84338c660a92217c0350406073a20ac1e303c208a2183c307034208321dfc43315e60efc1de842f070e1052579c3cd079e1052219c43315e52cee33982050b192cd601a8b34967300d40f2805a966f0fbc2c64b3583a200541de470f806e0f4c02d43ad8cde192c30f41d38fb21c3a003c11f0329000e01a81e303a500060038003000200fc1d686d30ebf1f5c3af4b33840a08bc0a9830e966319b42d2862f0d192cbe595867f165b1f6c368873d0f760be42b9860e9657158c2b4860f05f22ca63df87cf0e812c9e3f5873c964b199c133864306022c6c34d44598d921fb222ac45500a61162591c61d09b92bd657a84dc87670ecc00b4b2184e20aa2072c19101ca059258fc30b061a18542c08692963b069c11f82168eaf19b42d583ef0d26184c26d46cf8d9e1d5a281c67108d6140c1fa84dc962f18ac2cc83270cf11cfe3338b170da21f6c589873f0d921fb434e869f0bf6158433c4b1385f618045894b1b8fda2c663ef873e962f199c39e87e905f6181c34e4b1584ca0be2589c2fd0ad219e2588c3d90abd2c3e33387870f121b4436487db0fda19dc2b08698961b08141864b0b8cce1a743f686c90f120f942cd8b090c12131a584c6670b8607dc34d8b078af21fb4173c7df0f510b96173805505c92c1631185970cf12c0e31382d90cbd2c06334846309c6131a57fc2410b860d341be869b15fb1d3457dc7eb0fd119f62cc83250cf92be626d861d061d2bde26d8af588e211cc00b4af3871a0f02578c64f0d692bbe027805504bd) (q (ReplayFast.packedGroup 6 0x1f5e18c87d6999f173c32883b70a81333613187be9997118c31b8c6e99930c743e04c9f8c621a323d5cc9f0f561a32663c6390f7d3316319861e8993118c2644cc383720aa2660c32d168132be1968cae997f0b4c32f4cbd972e1632624c63318912d9633b8b650d3932ee61c830e98f3173c63c4cb98b4e18cc2964cb7837214ba65ac1c3046932ce32381c318522f3e5e782ae9963147c32387be995f09c41854b2f8b8a2cba656c5c50f4d32ae2a5854299531e5432f4ca7847e2e9a652c6d70dd5328e13382fa99431cbc30747ab8af616043d54c9f8c221854358858706113276120837c9937047c1754c9983721ed264bc2710549314e1988c5296eb02345ba4c95837216a42994c93809e12f2648c5670ced323e3f7869c991b16b419e869299170c5c0fc82fc99131e543a04c8788c2120a642c3ef09da136a641c2710c3d112e3b6844a961f18dc3118b0e99031fb4364867698ff13c43494c7d840a2d0263dc46318dd31e61db843498ef0e2c1d34c758c9617343574c738b5e022420d4c718b320c9433c4b0f961e131c2b3856d0cee2d9434c4c6f8c52138c52f8b0f098e1fb42b6869898d7152c1d48540839b2e3463581cc98db2d9433c4c6b833614ba1dcc387077131a633c8bcb05f5319e2e6864b07a20f7c2a04c6583ce0732516c47f1459318e3c484c698c31fb43c48be298bf1694317868a98bb1f3432d87798ef21f2262dc5a7074a14b2392c6cd0e493166034809498af1b243e54c55824612f2629c205061d31460f9855e989f0cb41874c4d89be131a625c06901392e3e2708b8f0f3931260dc82a296571fb43c4879c95db2cac5764b5396a619fa52fc7890d92297a623c33506bd3116317852c812f01a404b4c438afe1a2a620c5970ced30f62d584eb0d1530765a9867a813702d404d4c098ba22eba600cb190f812f9e1f284c697c7118c5e2c3e7098d2e3e24187730f152db625184a108de03fa5afc46b09a92d660f8855e966717443574b2f83ee15e221bc585086d2cae55a865915d52c9635f86c4962b12b432d479d87ca1e72589c01918112bfe3388be295f319cc5994af58cca2cba579c0311879297e3328be68e37090c38d47eb8ce22bd23efc02515e51f662b28b2a8faf199458947cf8cce2bfa3e6c64517891eae33787aa8d97170c36543bf806e0efa3e3c67315f11f161a88b248f8719bc60e47c18cd62c5229bc51f0a6d1eee3378c008cfb199433e47b78b722d7a3dac5af16b11eb63378b8e8f3f199c52f479d8cd22db217ec66b05f9038600d80e0835300740d441ab803a06aa1cdc01f07350e7600f839c80f7006403d407d803201f203fc01900fd03c601580f081e700ac07940ef805603ba047c029011d02460148090838b00b40e241c7805a071a071c01b01c50ebe01783ae8d3b199c34e45398a3e14e23b8c7df0ee11b6e3f586da8ef31fac3cf476f8fd61de2398c7eb0e61002e3d6800a8ebb1eb43ae46e38f5a1b8a376c7ad0dd91d663d6876e8d871f1c36146fb8f8e1bea39cc7590e711cbe3ac872e8eef1e743bb47658f3a1d922bcc7b70af11e6e3db87b48f2b1f3c3e6472b8f9e1caa3b9c7cf0ee51d2e3a587948f0b1d2c3c246d38f361b4a389c79b0e251b063ec86c08eb71f643ad46bf8fae1afa388c7d70e21183e3e2860e8e4b1f0c30747238f82183a36dc7bb0c1d09b6391826c8da71c94136403f8db600fa362c6d3007d002e362800a8d8f1b1c00546c38d86002a360c6c100150be633582f8860319ac18042fb8cd60bea17fc66b05fd19de33286768cff199433f4b058cca2c12350c6670d41132e33484ca899f19a426744c78cd2131a264c6690991133633484cc986b00dc61a4c078cde301a616c44f185930562d08c14974f16bc5d34b0d8ce62c325efc67317bd2ec63378bb097cb14245f24baf8cde2eba61fc1e103992d360118b4c855700dc1554b81840a2e025bbc5c116ed2de63388b78968719c45a14b418ce62d02183c06f060d2cd60f38b34839f00d40e741d1806a07421dec03707790f0601b83c0877700dc1dd43b9806e0ee2359c66f0d651ac633786b08d5f19bc35746b58cde1ad2578c66f15e1136633884d889af19c426b43118ce60c4226ec67109b9135633884d489b719c426d475789d61d5a347c66d0d1d02660188098813b00c404e410180660402081c0330205026e018809a812b00c404a40978062025a045c021011503ae01180ea81ff00cc07f41bb804a06ea1d3c027074d0c263398308861719cc185430d8ce60c32187c673061d2c5e3328b168d2719b434946918cda1a42346c66d0d191a2e336868a9263199449846bf8d7e002a61ec09500d601b6036858c8dab00fc07086f10da930ee1de838f0c3d30e610582090c3e30de236846f002d2b0652b8aa106f629ea532cac10a6a299261ac38d077524c6334866b126130ce13b8357173530c601b84a2985f256427d897e985b172c1f5843a985700cc01a82c8982b172c22785f48e8f0d445ab87470eb23052614c51f0b7e191c6144b5183fa0d4c5a84c29838614e25a8c5c30e7b19945a846d18da21cf233cc6650cf11cb639687198f6e1c62613c3e7160130961a58b929847070c5314c2183fa2f1a33dc6650cf52c560fe8b14983f06f411f8234983b0d646034b518cf21fa65a887e88ecf) (ReplayFast.packedGroup 6 0x116c22b85a108390f160c78b4701c5003e0e7800f0131023e00f83c517690186030808e882b10540e7452781461baa25dc91f068624ea24fc3470696242a24ecafb0d39126604f825c887b1b5c21e443b804a0084117411d823a12f21e0c2e519fa0baa1dec01b0da9018e03180988763048c1cec3d109790dee028804f05d9015e02b805905d90dbe07886f709650ba6054805f00f60b0636f818e857b0b4c47342b9964e1c9a142c647069230a40e18c1284f7094c0f985f083a313f444441a383c6073a0bac6b7176105ce1a086b4822b0cf4080c62f0d2503fe09f813b002d034e2e8851515e103461a18c110efe0e0205dc5b50c6e2daa01dc6330e11004e27c892a800b00ac00289f080232d2c2594005802218cc0178a0b000a02ec5064005822627bc01689f7000a0ae45008011007611fc0098a088077204414289f50a4e283c32c88448027044c4f780d100210016008802f1416004c24c8a0d007627bc0028a090c66034629280d1141d001601d89ef005e282c0098499141a122c23f8004819f1bd43c284b2807700443198112800b001401c803b09660e743ae87828027004c506802f141600b44fb8b35141e033c08181171402196442f40cf8022033c4f7863301a3004401689f705d2280432c8845103611fc1428a090a5627d2009c02f141604640094011805e282c00880bb82321264009c3d1097500461bd89f3022a283401689f7005e282c019899b0176004429e853f141e034c08180ff076205cc5038101193628041b7865913f61fdc5fa4011805a27dc0178a0b133605d4009801101a2074424e8059077905d608a802d13ee00bc505899b020603fc24e81730346281c0e8810183c607944fd836f140102ee1bd89f3022a283401689f7005e282c019899b057e0b0415e82b9140e09ec30f849d14020e3c23a810106de05d44fd86b303c602ec24f8c3b07820f3c1fa843b0b96097224fc02d13ee00bc505853d141e1964439834d101d0dee0178a0b13360dec424849d893a127c30f437b805a27dc5a682bd03460dec67d8a0086f70dec5a489fa969b078c0f289fb06f62802378c7070de20382424ca0d10922104256885e8227044c5a64d7d833606ea632c54918ca15020f6c53303da14b26bdc5a7074614ca05fc0b7017e10621cfc5a108a20e7c20c4d79828213b45dd4d7582862e246ba4d778fd60c3a6bac1430fd60c425c4c61d17111fae2c5820904161faa654c34b0f3e0b4c65487ee9ae70d645784c6f88c613ec6374d718c862daa6b7c3eb089e31e26b6c4a9023212f26b5c32f193d17e663686988bef17e42bd85f68f9b147c3e64d698c3a13442698af70621065e0ee81969acf141435a4c5d8b6e147c2a68c5c971313741fd8b889acb11ac2504d63876e19442504c1b8c82306a573c4d3177528b65738a2d15d535863f787950cb5357e5e887f516d5357635b868c9ab7144407e84a29ab32dac2b782f89aaf1cac3ca87bf051211e432f4d558f2a1eca6a9c24f042d305e16c8c169aa309dc1844b7d8b2a2df217bc57305ee1ef26a7c5570b8e17ba6a6c5c9175d352e3d387148e4715e43914cf799ee2daa6a4c2d904ca1ef43e5865c9943344c1318ca09a8f31dc1d383870941351613186da9a8716d41a38d189a83129439a80ed0561177622085dc9a7f0b4c1a18c111a7b1dfc1be4d3b8cde193c69cc26f0c3d34de3b287b89a6b093c1be4d3383f20be2698c54b047e1762697c1b90b5208a2696c27501ce0a92695c231045a06bc10380169933081464c4d2981da2cfa65bc62b063a19e2388c13518a51c360a0846b19091c262d48cb68bcf22c445a84e31179034e06980d10c3d107e2bd85850831105e20f857f082d153e13e8209061d10f6384818e85d3045c0f282b905d10f761ee845d0bce17842c644378c6614ca0e2c437087906a62e686b4832f00b40cb854f038a1c4438681a89a4f02fc22e4ce380aa338a692c57b0b0a106a691cb2717e31d341bf454f803a153c5f84b738b222dca690c3c30dad2c9605f845b00b209722eac5910c5608ee191867883f70f242ea8235047607ec0ff80a71649347e2bf858b045134762d687018c621a4a06ac0d50c3d1b86370807a8df701ac04c46e98776155c22d409180ba024468e86e8825f032c09780f10df61c0268ecbf700f91a6e57d8b270d35346e3a7874d16322bec34d4d198cd6345c2bc87430fe21a6a68bc6030c1634565b58b7b96360be21d9c3f50a16137207ccc3716f6128407c83b296e72dcc33b4ceb972e33aa689c263059a0a1a375c107088e032c37586fb01e12efe0138bbe9a23120c687c7710f95343657d8b6b0b862362685c8a9064a24e2684c56116d5260e33486671305341e36d87c89a0b1924681c26715e9340632e860705f1113608d829505d9111e0308090807b111c01e844c99ff170c0fe873c99fb046c1544cfb822e0baa5bdcc37094914de31f8b9116f614da67cc1fd047133de3ca87ee99eb02cc12b4cf3804e008420c4cf1840a3364677c615061d33b62e781cb0a9133ae2e7858c99d307745da4ce784ee0d646688cd299cb09dc1ac830a85f7099418a82fa99c7013c12e4ce187ca102a66fc6370d393376093830e99b730e41844cd98b5a0ccc3464cd7837a08ea66ac20506620c22669c64f06b21ac2668c5870621))) (q (ReplayFast.packedGroup 6 0x314c05782610f7e0a2c23483c681cb158461a80c112520814198830912ce18dc5b587f50d9e0b642cb8323127e329c1be40c1986a047419e89690b2e24fc07288f70c56099418a80c109ea163c421883f12ce0b6462e896b0cde17240b881730276258411884c1111a144c4ae863b11aa0d143ec423184ca159c2b482ff0e821d1439587950d9a0a24267860508ca11a432e865f0796043608680ce827702241f78aff083a163409d813f07462f820b9c17101ca23dc18a826518ba25ac2e48c35023a0cf44b48597127e18ac2c78569108620fc33d855b0fb6258459383ef05fe049c57f4171986a047419e89690b2e24fc26f85de82db0d1469e86f6823b039447b8315018230d42c78843055204744b58ab112d2165c49f808904f61ab44b382d902da05cc548416d86f6015c0b6811b167a2f0c0f5823082db05bc0b68171000d09ee61a858f0552039447b811d12d62ac44b48597127e02242e4831512ce0b64550827b05da046c5fc42a989be0aa44b48597127e177e27689610ab7039447b8265018213d4446862b062a159c33d8c5d0fb625ac3c38513098e11944ae42a981ca23dc132831516621adc2ad40e5818213d461a858f066e0f144b486d50c620aa4346826f0d6e24444b5803b17ae152c2ab87f112c61e9461488d4818330d42b0858f0ad2039406088f7066e0f144b486310d1a1adc4b587c5122209bc36a82a9986a0cdc1e289690b1e18c4346803b037217ac118815f05510f1661a8337108620fc2cb85df127d030606083c512c213b4277893f0b2e25a21e2c0c109be05cc07282fb17a21f9c3a286cd04ca0c542b384cd0bfe11944ae855b1a9a1adc33d8968818305cc07282fb164e1d343a0872b04ca0c5461a858f108620fc08e896b12ce0b643138289050e069c55889690b2e24fc1be837f011208fc055810b0456162c1038203083a0e8c00b80c107892ac619e86b70d210476132831518b9039608e8ab111ee0c5413280e50ab731744b5428d867a1a42072c11d01ca2ac447b8265024e33a44b0888d051a156a558cc35108620fc50ec3370bbd156e44681730ad20c542ad874105f1156e14185650ac6259c16c86270f7e13042618adf15620d74172428d8b9218d435a896706ba18f448840e5823a05cc61a856909be13c44b4831901ca0cdc47b82650c560be40dacbd10fce19ea0b9c34511a9039608e84f112d20c6426f8127111a30d42b48843107e177c47b82650c560394308867b18ba1f6c4b58b270b9205cc17c40e58bbe02242c7856901ca069c0da855b051a064e0c9819100b50a36132816501b6044c14681870e4e0d042aecb2705f1156e2ad8c5a81cb0224299852f0f6a35ec118855d040e080c00b825501ca2efa2efc63303721ed46bd82070406005c13a80e7055104760938ce912c2223461a85610b1e210c49f859712d20cf43178b3102021adc4b3896b0c6e0d1c5b587f10f4a047418a88f7007606e464a854b0aae156c2ae85df0bd617a41c389630462035c042815f129e2efc15082a90f9a048c50e895c823b158449f859712d230d419e8b310d6e25ac1a389670c6e2dac3f68b190f12040426f862f0ace15a462e8bc70c1a09841328911098e23dc27c84fb007606e464a82a912ba253c2ad8387023a356a674cc35190624fc2cb8969193f0cf4643c4ef0201320e1f784ed09b10ce619c8c9e95f309c42c781b915f131761a38c090c6e259a62cc3870a810c261a0834b061209dc4884c35916216642cd8969127e30d435b896712d618dc61dc4f102020c4c19d833511ee24a41328347181130d6458859912d2166c49f8c1389e2317a604c5610ad234525ffc6530a912ff628981a884bf07a4110825e96bf1ef439982ae908b21141d346fb862a2d7a2a3c6510a8d1b5e01581090dad14f602c805304ad01b605980990df601b2218c511094505ee29e83ba812f02d4218817b012d08ce0f78ce305d503562d185f2817302cc62c406184660182038c0b901a901be038806f0b192fe608f816e8e0f2e340e741d383a61c1a5fac5cb07d616842c64b5f84ca1bdc15c8288969b165c1f284e508092d2e3268c06969319cc6414b47862e34fa5a2c4f10e012cd60598af295fb139c6434a0f87c61012505c2490bb128262dc823894030d5c65749fb9112144c4a841018b4a04024fbccd50b5a185434949f58b021a4a4f9c46b0a0a13524f8c645095a31724f7c591196d266e31185f890e7141c5af48498a1a1aca06bc3a7070e0e2421a40d58826022a03ec0d701a9017602e80a100f921162d3852e85830b0403e481b824212f2113c2270b0208c21efc3df09791c1e383818e8de31bc40c7481184de33121c3c387079a0e9a407c1e705851fde326850f0e111e160838bf901e11e0e0508401084e0242140c64f0d6500be0178d20833f067c140429b809e014c25e428f8f7a1e8429d406781d60a3c14d861e80cb0194033858c8eff07846be46d980361b621e3c01b021a0f1c36c472587b61172384c5d10d691bde18a83450f811bd631186788d370d1c0fc869a8dd7143c60446df8c860d2c1668afd16d51b5619c8d1c8437086c5ff8b4484372ff45a24215842a15a410d40ef87a614f461a401d803a042401583cb19d1038e08380cb17f203ba067c0cf01c514fe0f981eb0a5d14ae39284cc88af) (q (ReplayFast.packedGroup 6 0xc061808741099a15c43df4dc3860229ba6e0c54b01c936e612c8a668f6f16e45a7879b0f6e36e45be4dbf8b661534674401d85b20c546da834306fe0df4055863d04ca189437b86fb0e82037c39587350f2a063c06782b101ca197c00e870a832f1d040cb8bc69b670f346d98a1d040636f61c38c649b772d3c3cd82350bb236e60de8caa9b6f09bc31981b9101d32860fe82491a7a0be261dc51f0c72336a464c27318751e461a1834511911c7e23185b903fa19ac2c98a6f0e3e180c30583008e5f0d0c18a8db506fa094413d82650c4a1e420cbc343062a36d41be82511b6e18f413d82650cd618942b982f70c1e328439987cb0e5e065a6dbc27b062a099431283431b6a328c1be874104a21e4639587350f2a033c0cbc28901be065a180c66b0f161e443df8bd10ae60c026dac63d062a099416c866b0ea21d3c6ab8b190ae62f1a6abc6251aad065e31e80e5032e303a537c4e114dd36ce50e8d7a9b6328746d24daf87ce133238fc4e107ca1c7a61dc203187536b62bf858b045d35ee2d483cd1af636826d5c24f168d36a60128021044d025604380830129369e2ca89a514f20b9c64c86590e9e0df26cfc4371b3e14ba6d2c3cd007620446d1c38b1b3d36861e6803b1b3f0f641d34d9d87d6106a661c63319852cde2d08b369b37036c0b082891a421c9a295c669133a14aa666c63d199936663288c029b03147c6c04d97936232825c1c5c517c6109c11c404f80aa013c12b471f8e3e29ba033c29900ce06945c14d95811205ba6c9c54d050936461958c7c975b16dc5d64d8f85a636360e1853880a3014402782ea9b17135c26c861d0b160c3a0e6c1cd0a853626155841e9b0f07dc2ca85b91a7d361618885870b161ad46c1c61709b936060e18b5e9aff036c0c6816e94df118c1f284cc942f29bc536847d142d2a4e5108a9908fe2a4a6beca9114d20de45274d7b871216326bbc1ef05d527d64fa830e9ae316e42ec4d5f994e06ec1d34d5586ce0c2a50cca81143211f453f4d4f8c7612b432f4d4d84ee2d9c61981e5039d352e2c284dc9a7f153464c4d33837a2e6a1c8c3910b1934864df89bd0db500c601980310311196e1c3852d07a6345a2accd0f0cb511d62ac81e90a5d0e461c884748fbb1f742c584d89a3b0e9c68bc1ed0abe14b20ddcca700b20f640dd852e9a1304d41854cfd9aa2161c5784779895a2ab229cc6390b66153429c87790cb933ee2ca821899e312b4676c443150d33a65be8d5501c9336e33484630f7923a6072865d05b223a2407c52f0a660f645888c51101d32ee6aa865a93e318944f84ca9826a318a653c53303da06ea631c27706ae0c424afc6370c82257a52fc34b14bd306e60d846509f2318c3f64c9996fa1e9c3d74737855e08d45a78736983f171c2f98c1f1805312e1a68abc9717050c6bb409d98960274035830e8adf190c57d8b2716d615bc5e342758c3a09d45c584dc992b18dc311874f0e9a1b2457d8d090cf1266e2dc899a81ff320407f84d709b211cc1fd8016990311c41fc84d498bb0fbc04485af0839039631e80e480970094025802300920bac1504c5b802e00dc1844c3f802a0e3c1844c3b835e069261cc65301fa0edc63c84a90aca11bc5cb4c3586ce0d84614c135183309c46294c178b3e1304308868c97fb16d4190824f0dbd2fe6669858702e52f86166834915212f7618c86790fb62c9c1a38643178e15bc5c7455d8fb615bc2ae4bbf840a35425cfc5a307ea2e7a121c24303ee352c10c4b8f98da2daa5a2ccb717963322583c265063634ca57fc2cf0c7a1972147c51f051d03e628880f895fb19cc65d428b8ce6336a0b8c6670515046e2c8817080cf046c03346e98c6e32a21e7c3cf0dd12be63398c38878f190c1e3416d862a05b2505c62915f9266e2c88a0a8d370c5c34d478581961e122bac6371335004e009892c85ef15d417b4ae789a22b9a56fc56b1a2d2ac62318b8e8e3716e438d47df83c21f7a1e2c26707890c262e6830894bf16d46b849f78b3e2ac23e6c33d13ed003e059800e8123028404847c5865a32623e1c4e314bd03062d380c084bf192c5fe40b7816e097a0bdc3d302f50fb619d8b44873f0fb41cf41158b4a04523ddc5bd0f991eb62ce8d4e8bbf0ccc67845658ca633b22adc64d0f7513062e487ac8163193c3e1400580520012031c0b100c5034e1ae80d28353192c0d443cd8c6632521dcc3cd0771101e0cd8c3e85570f3415543c786a2357c5ab43c583f20d4417c43098c963192154c5570d750a2e28f8b07172109ee18a824902d908c61918249183217520b9c3591aa105c66408d70823b2e1c5ee8139061d02be2c780af12ca16542c98591116224fc060896881cb0b4c32e40cf8c4e305a060c4f1022902be61a80c112520cc405788f715f20f1436a8968815f30d4060892906620814339858f108620fc057896b0b92163406789690b2e24fc3da8bdd0362314c09c8b86819f1adc59840af92ce189c16c8c35018224a419882050ace15842c788410c6e0c245b587f10fde1fb43fa87630f2a1e24367865d0cbe152c1e580e512d204043178c3b09be13bc297852d127e25840d38395015e0e0c08880cf0c1a0984266812718a5033e39585650ac61efc145846508d2033a057c4df0e560cc410285670aca158c2c7823f03be08b403a8153080e) (ReplayFast.packedGroup 6 0x20467180eb17aa059404280b704ba07c429740818b5a0814337858d067a05cc21d822d010a02045798389071b011400685531a390e26169863d05ca18945cb8017071a0c2443b838910f6224c44f866908c636021c4c87905a609246c98a6b13f229c4214888a80531af419e8205026a05cc44186bd067a37f434082050b5a054c1168139026a02e40a5813d0d7a0cf410281730b5a08b4671822f03d20bac12e8053097a027c020840708760e24355887905a60d2452789e113fe298c5518019005206fc21e4877910221dc6c6887e87130814337858d0362005c1c4838d0612345a6fec1150d7934861318d209bf7156401f8bc09bf308fc6a74df78a9628426facc7105b237ce3f08b058f2a2c522acc59918e209040fb85590fc522b66388b05115937c65e0820106f937be28f85bd07ce15e201cc59903f218a418c84e30cf61f9c36787db164e1f8c38c8463068a376c1208bc100f2086401c803e8e170d0c3854cc78a3e331a6f6c59d0be62c7658e852e994b0d140fe8b831bb52d362ce84410bd232945a64a13837210dc5098cc2965b1f9c36787e10f2a0df4596865c9bd70c641a18b009bd31f846384de7869232726f2c2ab0447155c01d422187d6172c2d084ad162a284424184850596152c1ca80db01aa10641118221054136be32a8af89acb04d41b3407983ee01e269ac03b0bd6353a21ec4af08792ede09a8cae8f0b02ac31e8b150cba197c3c283cb03be12c4159818f005a2eda681c63d01ca2dfe1bf837d0cbe0f2c05581df087b12c421e4b2d8a9608fc2f94797863219941a182670c921f6459686788d872c9c36e4275834e08145bf4229847e08a2139c27304e9102e19b8c4880f71e5c3cc86c30dc60e5c2058405088a01ea36ec5730c160be2128c443175a09442028409072e01ec35f86dc99af13dc61340238042008c0b344c989c61322627c271189d32e60a18c62994b0e542964c35986a36425e4c2651a0d2e0e2cc807893370c64314899b025e15a437a499b863218a4169863d04ce2f1c09787410dea1e543ec84770cbd023e2e2857880f318a433d87e70d9e1f843b987e30e322f04120837d04320b6c16e803f00f2023a39dc13717910b7e39d82de9143069c10b470b863218a40974553806a00dc2a440c7868218a418c85910cf21f9c36787db164e1f8c38c84e308c62c040d588a103f2093c0fd8cfb018e322c1c0820185ba00fa063c6290632164433c87db164e2c1c06341ab8c52138c18c85910cf21f843b9846300361f6c3c38b270fce1b3c3f1879b169e266c2a940c78632164433c87e70d9e1f6c59387e30f361c643b181f9049e07ec17c8381042e031c16d82dd04d206aa047c18f003e1c2c242808f091104be3ed8b270fc21e5439a82d30c7a099c6518bc7162a197c1588201096204ba4cdc5b703fa09245c185da8aa70c6412485b91bb633e44cd838106fa00a405184470aa6155416e8ca4960318f468148f1872a14c23aec3230eb70e6c389c7e10cf51bc61698b148da70b6458a465793620e6a1f4c4631b5d0e6e31e82631aad0cae0a08c1885830d043db426d84e20cac62442378c9a35920fdcc7117421c4a0ccc27706b23352063c4450152176c2b68408818b1f841318dce807f017c05482c080130b7416d82d90c52138c23185910cee1f843b9801b07fa1f6c3c387e30f362d3c332899b049216e401f854b0aa6153432c86570bb62c042668483090a13d41ca80c5001232e4478403f8b72118c27185770ae20fa41f380c68013192c2a585cd0a8606f42dc81a903320d0401480a703f600fc29080090da61b6a00fc0c502161bc200dc01b003e12220ccc5cd0c9606a42a1834119ad031e16c86290b2219dc3f087730fc61e6c5a787db0cca266c12485530cb2195c2ed8483090a1b6c1cd80c70eb61d74136876b03321124053823699a3153431c865c946309dc1ac8cd11ae526be2a6899a8e270c9469a46c7862a1bdc0edc5b9068a07e42ca8743164e1c645a7879b0e9a085c67d8cf90bb617641be838103b6028402e83c9021e26ba16bc4f50f39071e1f2862d0b2619ac1a281fd0b7209ec37b8a3105ae1d0c094812b169e15e411a851f0a42148c0e387130d8d378e5378bdb05f537862218a0e9bbf036c03a81649bbb19ac1338c110c922ca26edc34503fa0bf2680c1fd068a0df43a8874f0f2a2c646804dd9812208626ebcc1119120392651c3431945375600586fc99770b4c31e8267068630443a08745164e1cd43ca86cd0e9a0ac458a8cbb14dd374e18a82d9068636d41be4dd1834e033a6e7c6250e561e546ab82890cbe11f44de4dcd94961f2a6e5cd0716291f7e3ef82a09b9311ac30f4dc78b7a1e9a670c4e119c1353e19b8633079a00ec0dc8cc3189214fc1ec8227010a2cf265dc78506fd0e8e00a83a3194d28463128a108e5b07e418a82170e5a033a0e9ccbb16f906ae0e981aa98771e2458c84cd0aee0bf258ac6251a9d292e3128c3a94730c540674487886e0e542434a31868a1c7a50dc5ab07d9285621b82a714270e5406d8488890f189429782a70a96036c2434a118c762c52209c39502a2104c51884ad08fa286c50a8a11142602b43c24a319462292c51c8a87015a038a2acc7190431121e2ac84869b8b09bc1e6803b1b4a312429f8653162134f618b8d3d160d)))) (q (q (ReplayFast.packedGroup 6 0x18940148081116a24544bd8595049e18f416981770ea61d443cd8795175a2c54668865d12a625b40e2897882ef22d40a5cde711b5020635e85a50c5e0cd431280811172246442c88570c7a0b4c0a5872b0f2a2c5432e89710a96193429781a71a26240c1388b4903662bf409e8c3682971d446f388de81031af419a85a50c5e020425584ad02ee0b94018825914ce093c453863d1362118c334862511662294326839b1b2e1e2c0d3879d0a6614bc27a83d91a8d020635e83350202137c2d2862f01020b940188a99040612dc3c5864d14de1e7409384f50a9e357c65381bb07160e1c6b640818d7a0cd408084df0b4a18bc0a5817705a6122c45384b7049e096453c40298d7a0cd431785a5010212ac25683ad005222d4427885312da0c8432681ed11fd0eb645c885910ae25c4190864d120607b65a4827108da2bf46cf813d036630da014c6bd0b4a18bc19a862502ee00c4014863d03da1f2c3c48a6f0f3a049c27a854f1abe329c1c58387071223f419088b28713193425041ed99a219742a5852f0a5a1dfc1c381ed064223f42a3890083db22cc2a388b682ef1af4317817705a607b20bbc6bd066a09c40258823122619340bb828a83db1af419a82710096118c08084df0b4a18bc33786250c7a07b46278caf0b0e082c353835b0c3e0e243e587710722325c06d8489072a14b42a5887519d216e443c439180a214fc1758c9b011603a40b2438999a219742a5852f0a5a101c63b8543008a2bf44b741ed84e2012c3128127027204f40a78a6f192e2c843c5853f03661e541758cd10cba010c2a580170a5a0e2c5a483ad0c9a25ba040c6bd066a040426f85a50c5e18940f688b912f6246419084630c7a0b4c481865f04061f2c3c5877114de049c04041ed8d7a0cd408084df0b4a18bc337862503da22d448a83210c7a0b4c47f865f04e21f2c3b8826d195e02043538c0a84db04d444841ed8d7a0cd408084df0b4a18bc312846303da00c401482030c7a1e2c32f8a6f0f96049c3b8854f09060e5465341ed8d7a0cd408084df0b4a18bc0a582cb05a6325c0a78caf02ef0d6c441414b84e20f9423186690b261894101878b14de049c18781f501021dd43bb87d30cbe180c31e85790b72231a040c271061e082c31284850906036c1ca8c9703da014464d808b02c900a6453832111cd000635e802900020202017c02f06f6015c075845d158902de1f284630fa21f2c3b187710812377c24240818cde209c41589210102193c6d883088103248404081771109020648582d3125a19a4490833d024e02dc53782e511de195c3c5400180020af4443402f95322a5c39283db1925000615e8897057a224435e833d040a05cc136838d05ca37f4017814b149a053c510810b0b5a0e2425584af095a0002017c6bd067a08140b982bd1bfa1a0458686ad010100062c9820f024e052c0a9814f14de2934117822d13be2a4c3c6823f003202a429483870f362eb454f8a950aaa000401786e0871b08143378c7d0d5635ea136c2cb04da00c21c4c2bd0d7a37f434084df067a08140b985ad04061e2c537879d024e13d458680818d4e1aac04042bd86b62f7a018c2d9057900a633780290062193c6d289210613189449a88ef05b2063c3ca8b1519a224ac49982a1910a0a161ae825e843b164c5d685d9124e07162a58cce831f164c3d988cf04922eb449380d3110900c601880290d7a08744908177810a24b42d6862f121624d414284ad1256144c258859305a618f41f284630cd2083c31281e9119e0b944778249069216e46c98263126614ac0d4817705d2063c2048d370bb5063e49984ad125612c4257863d1052209431284450886063c21e89270e0a06fc1db875f16be0ebc4db41778b260b4c1c187530ea21e6c6668bad0bb6267c493844102ee0edc0e242858b260b4c31e84630cd2189432f82030f961f243d9877109060e541e6852d11de152c13186db0ad6176412488ce843b00a444242038c4a1dcc3ca86630cbe152c3028bf30a5907a619e86d5079a00ec0dc8da1070e0f6400a830916b231440cfc22702be0a82099c63d197d02ce1d5828e806300a4490803100522214069845502661af405985ad022a1a040a5819f03d224d425b88ef1256249c16c84ad08862aa20f4c35d0c9e097c5b380fd0a26196c5b1419f81a60dec29f80eb013209740cf8935119e24ac493824919e1067e1ae80fd0a260622081c4b716ce03ae02b8c548167193c3378da4806300a40938885026204cc35e833d0b5a19bc48582d3016e0b9431781010296054c10e82850062080c059864b124a23ac4658d93124500c633785870b9a1aa4351843b045e00c40cf81e90362187c12e801700a60e2c68b40b399c6087435e890b0c5e16b433780eb0d4a1934081818900da02cc12e805903da349c06b42859afa0dac1b68a4881d719bc10180ea843b1af4485862f0b5a19bc35386ab040603ac4904203840600940cf838d0362087430f8c370721080e117852f0a66080c0f88dbd162103ae33786251b52089c0cf838d0362187c00b8c3f071614b42a580e50f961e2453788ed119a0a1449740b7867a1b540a9814f03720a841198226810b2484270892c80531af419e820502e637f43408029161a1ab435386ab06b6020644185ad18a609fc1308b0d06b60d0419e854f1832) (q (ReplayFast.packedGroup 6 0x45c03e83410fee221412f81478a260eec251407d849e18941be8a190ea61d4435587b7051501be454824f03b60b64189829b0c4a071c499882b074609640378a6d054212da037c5cd0c9e0ab4012866f0a7e03ac176844d1512045c08f8a1f09022a14209816700fa01bc00b814704f2072c1ae82c883b70ff4189829b11de0eb416584450956196445281f9049e205c409864f118609641a281db079e1c6c17c8113037a0984163444587fa22940fc824f102e204c4618259068a076c17c887d04c20d740818a7e875b23bc189829b075a12ac22288a5049e230c12c8345076a29a2222c8a50a7e2bbc22688c3079f093c1a28a19076b0d7443e43ad914a23bc189829b0c9e18940e389010b9a230c127834506fa1edc3a941e983d204ca14dc2e500620a6c1d68915125a36ac45a43ad875a09ec28043ad8cd2242c454863d04c6373c3a8838f9bce233a14dc8ef11ce36ac4524285866a05ce102817283d31f24007c63d1a8900060078001128d074e33582670c7a341c0994001800200a435e41978b9a15020c5c66b0686099c31e8133139e341a082c2491ae100a64a1846300521694317866f11a2041419e8dc5085223ca082c8d104920d14416883104b222ac18b86c711e60cec443835d14e900a64868dab05a6065c45581e911e5003e014800e805f0d1418a82d91a461bda016c4630c4a0d0c133863d02661f2c3e4877119b61cc400d84850a42148c15782b1005a00ba078cdd501e100be36081050df1003e00086bd12f61384007889711720c5c35e825911be0d141208b4712320d74540868914e9003e19e85ad11be0d140e984ab095a25c4326802f050a049c44b835d01a6144c07e825f0d6a128c252818b0b0e0e3c30e806307762e6c1168059001d0a162d6866f1bc6240c3188dc483a7237c2d684e110ae2164337802f0c9e18bc6d88903037f0b6437b82030e8100be46f8919003a07a448140298052000401781be838f16cc2a6863903a506fe45a8dab122a093c12c88db068a22441ae80d308aa254c2218a7c805f00a400086bd037e00bc25584ad07ca164c33586bd04b2090c0fc8555038e236443c828511b9071e0fc824f062e0ab41f284e10cd60d142dc8da70d120cec540835d0ffa1fe40e3887c84870f941d688a2805f0f942c980010cd6096401788a3049e07e42aa887911ba0d74069825f08aa234c25b8cec805f1af400084e104b20f94335834503fa09241d68317048600bc1d7868906ba2a02121c5b904920f9435e86250676369c4d2829b0e4a090c53b43ad90ea0d740698455075a22ba0dfc499096212b425784ab07ca118c335862504b214041a281fd049216e438f8129025606fc40e8821114e071c18b8da70676239a0dfc5b9049207f41a285930cd636ac133863d05a6363439b8801100622cc39188b7037a07040df864d0a42268c2e685430a921afc02883b7076a0f3c36284451351126624c85008aab147c2d98d3e8a03231c6d588a289330f942c9866b0c4a0d140fe85b904b212641c587b30f621e5458c82e702661b7418b88a6893309240fe83e508c6164c33586250886126440e8821114e071c18b88e704860cec4d242438b720f9427084630b26090c2bc84010eea120a24cc5b9049207f41a2866b1b56099c31e82d31b1a1cdc4578723116e06f42e889ab1346192c1d88548892f220c6d58874871709241c540298d7a0cf42d680010cde00a424b862f1b8a11d647f82d908e9125e48a82d303d223fc23ac27b11b500a635e833d0b5a000433783e5005218bc6e2802f095612b41d7835d01a6115422e88d906ba03f4289825f0cb6128a017c3e5075e0d74069845508ba230c469831505b2110c017445d875a23d4214c2d904f50ebe43e82d904f621e21d6c4430b6e164c335834503fa09244e687a70f5e2eb2128c497096d00a62d6820f005212bc258862f03d200c412888e704f6231a128c03105ca0f9423185930c4a0d0c133863d039a04a4095819704a2230a0cbc3150e5e065a128c63d04ce0d0c335862503fa007412485b91b1a240440988170e6e1c8c0e081bf0a42268c35f847509321b120e6c4631b8500a627085ad041e18bc0f482e50062080c3a087610f161ecc537879d025204ac014807b91ce1bdc463402987ca138423185930c4a0d0c133863d0cbe1f2c3e4877119b61cc400d852313720abc25b802d091601ec1288500800300040148921000200a44968935115219a41f28593049e0734442835d01a611544938443175a1ec43c4879d09ea06a412c88cf126626a46c3428b8f2a334449941cd926a093c35e8625121618bc2d2828b0f3a13d40e681a91b7e24ca0e6c90b05a61a9c35588cf0b72363467489330a960732145c2d30b2618943c6878b0f361e545d680e519a22c54493854b1266333c49540298d7a0cd4014864f02e633941ac8581041204d467e828b110d0e2e2dc85da851713d413b8c2b026a049c19a862f0202137c0a7802505162244537878b111e12b41c54025804e0094299438b8c4a2ac4101839505960a9465340298d7a00a40bb41c589ea131a0bbc335128620bc41989471156243412782d30c5e169408084df02ee12b44a0864d03da0b9447981bb864236e20bbc62505a618f4231865f0f961dc424183950a5a152c67485b911a102061ad8bb68053) (ReplayFast.packedGroup 6 0x14341c7c1371905052e31286a31215013602680270042011c22b8cf280db1adc02c814b12fe0efc036414b80b21adc2e48625071e138c2f38c71064a1f843f3877b0f2a1b3c0a589150c9e22441ae838515e225b427a8461095a18ec363c6c716291b862d0844f1b390e3e02c82830b920e3c46d8851116a19f419287db0fce2c9c367814b122a22441c2808112da24b42308ca48d8f0b2c69484908d4704cc256892a8a1f244c66b890e89931094444850f111d109628a89fa850b1e543bd84ad0c760a121c7c06d08c60a0c2e48625071e109463887db0f0e1a8c26380d306ba2bc427a8c270992249c46988390be5131e1fe8283110a00e443c44258b92109445483190cf61f6c3c3887501a60e144578cd711650e3e036846307fa0a0c31284c70cb20e3c463803912150e3e63887e70d9e0c941698deb071d19663128c710fce1b3c192808111060b4c6f38878898f118c31288a71bd622a4212c08110e901b635b88bd0d8e247423185a10b921adc33788e30482196449c83451136034c1ae838512b22bc425b897507ce13d4256863b098e29fc3c585ed00da1dec56b8a05084a123a36dc6b711350efe35b84df09c6179c35b86c7123a193c23185a10b9219bc471824103ee196449c83451136034c1ae838512b22bc425b89750b8a13d4256863b14fe17ac2f6806d15ae28142128ad5091e0efc3be8b4f183d1b1e35b88e304822d1c29fc9390102226a0f6c0590d6e1894279821b03da25fc4a188b504060c943f187e10fb61f9c38c8773164e1b3c0a5891504de14fc49688db053b07e419285970c4a09041a285591bb62f0410b82f906fa01d4093818d034e1834165816b02ce0a742ce8a148a7f0cb41368ce482970b4c0a541ed8506172435b86250a7e07b410187db0f0e1a8c353c62504061f6c3c384630d4e1e7453784f515e20d74442887510f21ff42f946a79156248401c88d08d4735cc19684f519ca049c264420398e219dc2cb88aa83db1adc29f8463050618940f682031bd60c6448688a7104219ec3ed878714de231c2f9c1f906320d145c142038c4a22a4485832518e20b4c3f386cf071d07b6196804b0b3a080c4538823064a07b425b8913095a2b22101c62505a6080c45586a3174231c2101c2d30c6616742e486250b2e19dc3f187e10fb61d8c3ca82030f0e2d340728b15095629bc3ce854b024e13d429685f3195e0e1c02786a706b62db444746c585a6379a360c90d05a61a8e45588d10cb70c946f3453f8b9214fc32c893911360d741c284b712ea12b456d834511c519661968ce50caf04d444d453f917a252c48e853f127216ce5a38317049a32ea29fc91d05a622f4434886511c609042ce81ed096e25d42568aad151214060288bec83db18cc196864d03d913363128d110265016602c84cd109e214c50e44cd866e168c35b862508c6140429f84cd063219ec3f087730b6609bc509444d91a622241a2844c8b67189435b850108c614fc2668deb103e208c50e453f8a7e20ac4138a1c8833113c1f584188a7f0cdc2d185c9057a05cc02587ff0591140627184cd90ca12664348a1c889b0d741c284b715710a165d98b1501da0a12209c4630f12336c17984ce874b113c1f58c7285930cdc1028b3b0f6a06bc08e40598b921adc10d8059095a0b244bf896d071a24541c28890871b18941d289428593016425684ab0d6e168c2e4866f071a0b221e7c35d15e10eb6443838512810b26231821b09e60cdc31282c9079e272c1d6891d121a242c489867b0c9a1f843ed87730f0e2c9c3ce84f50d6a231c1a081fd08260be21d6c4630cd2189431e82d3075a076c1a18deb04ce218c3df86db0c1e1d443e48739088b0dfc3c2837c8827098450943cf86120eb423186251bd625d4326889b0a260f346d083a11a8d0eb6312893912420e962cb86770fc21e5407281698a9600ea02cc6b7043613cc337862500b2213c429897f1286165c33b87e10f2a04cc48a864f1b61016635b866f00b206341c68463066e1894164837313960e8c0e9891d121a19ec3f087db0ee61e1c2428a6f01b6049c0b443a39272242c33d8c57026501663378059071b193c6d2438586ba144c57840d586ba226a02cc463066e172435b82c906e62b2452a8121097a0f7c02c83d107b6319c5668c9b01aa000c5328a9b05a6245a1b9c3010613247418c890a8603189409987cb0ee2120c17fc39507990b2619b838c8543118c3c486c914de1334648894a8537093c12488a285172b6c1b98a88850b0b2c59f425f8a2a1c220edc66b0c7a0d0c1338301194501be0378ca2838f0a14184406f991204ca000c6bd000216ac27883ed00de03040808335120622e449a82d911be051e120816c81bf2b240758a9a80fb0b6437d8d7f005d01be1fe86bd0b5613c41f6862f01820404189833505360e8c0ed82d900de09ec03e84ab095a228c2ca824f1a7a1cb41a081a70a660e9443c88d901a6097c07e814680fb0b6413d82650c4a228c2ca824f03f21cb40d3852f0a96198c3e887cb0faa1c6458c87290d9e33ec17f8289070a037c01f406f8d7a16ac27883ed0c5e0304080833503b60b64189829b0c9e0ab41d1806f095612b449586bd02020cd4454824f0c5e0964467807d142e05740ab8113029a276c5248a2f146e02a4071407d862614fc02b82ed089a))) (q (q (ReplayFast.packedGroup 6 0xd2447147fd87da14fa3fbc06d012a1f443fb8c130cd612dc312897f120e25d444d846305b20c5425687d305ca24744dc8343199a1d043e088e28fef01b404a87d1096e168431283ed10ca21a44bf89751136118c25687d3123a0b4c50e87f68ff3152c60147f7923a238c45e82411bba26ac28089b88fa3156c609889a8ebb25fc49684f1066a1a4222bcddb05f6230a04ac06d0b92199404a865908ae1b8425b8625077e1fec3ff888f110a220c6bc8461095a0cb44ea850f83d221f222bc3190b9201b404a8659096e16843378625077e223c22b84ad15962cdc287871b19121bea287c62504de0cdc2878de910e91ac60a08af68cb314145d7450f8c9e2ec427a863b095a11842e4877b0f2a123c2488a11162a0ea4076854b0596065c16385f10342068a110c35d0c9e1ac204ac66500da189404a8221096e1b843ae806d012a1b8431282210b421724287846309c60dcc196808100961ffc32c82c910e90dce33a8625125612b41d18373064a22a2370c5c919a6193c3e888848a1f24b4263c081112108862d085c90ab61edc3fd87ff110a0c941918875059221f204ac06d0b92189418c87b70fee138c33d8221012a1c92110c6250632138c33d87db0f0e1f843ca84631bd61684398850f0dc2284204ac625063201b43fb84e30cf61f6c3c387e10f2a1dcc23187b705de17243278095098e2ec444788750a2e113c11047f786321edc4b6889108c21e5c48a87d38c9e1f461ae8c068f6f17242458baf0ab613d426488910f67309c2718c1c8ebb0b9401889c1155e12b44b688fd1226138c3ae477d896e189433d8acb0fce12b459d86cf08491b862278bbc874b0e943708777810e095a3b7c12715f91a96427885318e2287445a4285895a189427a86a50a2a25645f1878b0f2a0a14099891c8de314341ad81431b091b1644786f1110518e6230863b0d45109648988b30d8a236204ac64f06ba1ad427a8285084901b635b809500da0efc44d444d8dba1ef2036c6b7012a113449c806d117a0af444d406d812a1adc471844d127225fc231806d120e0b642e483210c7225d4256863b162a1f243ea876f0d9e379c48e864f1ae6226c27a8515091e25641d483ab1312155c0cb46398d6e172412d889a889b025435b806d120e0b642e488e30dee1d043ca8b1512ea226c00e8385123909d648382d9028e238a04ac5a10b92113413a84ed07de0efc31c8095110a01340a08c8516de320c40286ad1ad118e613a84ed07de27cc1df844d0cca01b42d085c90cde0c6404a804d0eee1bd42b1877d18ba31cc1dc85e90f66099416c86fb0e82355c31c86350a8118e63ca8d57162a18e44b747b389da206409d477d8c4a22cc452873908c218ec5e4477784ea01b427683ef13e60efc3bac7e10f2a1c6a39cc8b30da6229213ac44d00da16842e486250e7209d43ba8313064623bc40a8819114a08143da81b1023a2cea3bac6b70cf6138c2f3892d057a224213ac06d089a1ce43ba80310b921f843ca8b1504ea0c8c47788fd04b621f213ac62500da113439c87750fc21cac13a84e300621e5458a87e70d9e0b9433286b70b921ddc3be835b04b62f7c459477d910621d443e839b066226c23bbc79500620b941fe8625119e22a441488ef12160e8c1a4808915fe0e6c25884af06fa077c4cc8247162509d647f88b5122a24b419182751a251dd6312876109c61dc433d85c90fc21c141c28875033222123b8c313064623bc0b988a48e0b1e543bd864f0db609dc6b9835919aa13d438288b28ec322d40cc892c8e7301b42e4862506321ce403d867b09c623fc48a801d11b501ee3978031063218943f087db0f2a2c9c58a87310c9a144c35a83410ebe118c2718b0100f51d7e312812f12291ce618c806d0b921894392867b09c623fc44888db05b20e1437b896d160a1d02392c7db164e1bec1c2835d01a61c9457847318c4a25b439689128e5f189444888830e5b118c2718dea8e4b1f843ed87950f0e109458a82d911fe1c8e66b88f4889b01b43128c710fc21e5422684ed07de0efc4f9871b90fa1b4c447444d8c4a31c43f386cf0fc21e54192806d0d6e1724226870900622c5438d872304b6244c6f388d884b71934289825a8e4721e46f388828e37233c6f3890a8e13189463887db0f0e1f843ca877b0c9e1c241c2835d0db62bc413b84f5084a1c163828b148e1318946388885029635ca382c2cb05b20b1447f88fd01da12b431d8bb2889b189463887db164e083c1778c11067e01ec3128c710fb62c9c19286fb0f0e1f843ca838506ba034c57884f5084a12b458a844d05b2309c47f46fb90f21bdc43e46db92561b4c477442589ea25b46138424829713d43ed87870fc21e5443e889105b2138c5f18b15099101b6312806d09da0fbc4f983bf0df61b6c442814b08af223c22b88828db701b41df86da8df30d1443c414b8c9e168403684ed07de0254026814b077e19bc43a87ff1b6102561df84ed0dc2142404a8c2c8403212c6d888b2829701b437d83bf09da0fbc4f9862518e208043f087db0f2a2c9c37c814a8df7050465786ad19051be66088882840301b41df82010d8f22140a08359195d08063128c710fce1b3c3ed8b270fc21e5419283bf09da0fbc4f983fd111e21e458a8559068a376c1008bc08d471e543bd84ad0d8d115e2308796877f) (ReplayFast.packedGroup 6 0x126e1f5889d1122226c0a4888888b70f7c38784a288730024312889d1122226c43c83530632138c33d85c303fa1fa220cc53d0bed009e2d086550a36113c2e58c15166a10e424d8810804316840138021083206764368865109e20dc0a4c63718dd04fe18c8317117902f64e9858c80db296c0a48a46809b2b842f3847d062e28a414a8abc801304fc03680bd009a116c363809b096e00c417280090c4a067423084ad137626e41df841d866a05043ab43bf91de07a4485413f817a013422d86c7096e04fc1d7c66b00620b943128461095a18ec58a89b90f96074c3de826511cd026e25b803105ca1af44e189c1155e12b447e89130baa25d2026c0bd0d8e00241f7806d0eea13ac4f9804d0a7e16ac34883af096e067419e84ad05360964545404d80120fbc03680bd0d8e1dd427589f301360134286835d01a613640d481430a2d013604d800907de01b405e86c70eea01341ac8884809b16ac275864f07de2f94026888504ee30ac3fb419d9256211c42587f6813700241df809a827f23f421488d8813700241f7806d017a1b1c3ba84eb13e6026c1a08be50eb9026e00483ef017a1b1c036877509d627cc44784ad05de12dc2d586750cde026c35686ab09aa1364640858d0c26049c09f869302a20c4c19e841d0836115c10683d50e82067442287951bed026e1f784bf07fa2f9456d84e90f261b8c44f808918e627a404d805d1409227e14d888b84b229fa3bac6250d7a14fc24b8775110a050467347758e460c642c887750de9125e35e850508d627cc14f849709ba137c1a087230632049c33d8bcb08ad21263e58b148fef0cd46bc46c780da00241df889688b71fdc0044373927224ac2308372817b01b450d86bd001202f422d86c7077e22140a0832d190a320c60c829b04b2012c5738a7b100a0c9443447f787de13b44f946c7817a1fda28bc92b124e27c449944978a0a19644f9829f18ea16c426f8359126624e4467854d04922dca22dc009017a212429f86c6879f14341e7429f8c9a1414359416f895a2b2a05ec0091092145c17783ef00da13b41df89f3017a125c62e8c7307aa0d7c5f2875d08b601440b74227922636ac459416f896e2a9c56e82d3095a244a05ec00907de13b44f983bf1092145c036864f111616bc19b808918ba31cc01383d5112602f4592845b02de089c02080e7053e34ac2388d3a91271424599488b896e0a6c12c8a8b10ff12b4447484980da286c35e475d868a2364469887913e214340d488dc8a7f193c1ae88488a2f00241f7806d09da286c4f986bd131e12dc4b88319095a2b2c19b88b904b2237c1208a8a8987096414d8a7287d3144c35940098d2a01b400084c3001214fc3ae851708c619a401882e50c4a0fa44e08c13120e238c48e83491b1a18f4131800f16be26243e481bd0b9a03943258caa90f7241c666891c8ebb00c417286950002189433289c10cae16443ae846309c619dc3f08795162a1dbc43d88fd199a244a43dc6250b2200c417289c10eba138c33b87e108c6199432688390a260d6c359483990fa3334441476f91de3334485475d8cca00c448a88ff0bab18f413185d506461b166ab87e08caf1994018890312320c8c1cd87e1103914fe34a806d0002130c004814b182624e432b8ce68a2f25fc2d5875c87d31a5403680011826263a0a5c64f0d2a000431283e90b22052c29f84e30cee1f843ca86db19a60d6467385d10d6604d428b414b8b22193c312853f09c619dc41c864f110a052c1ac86b284630b64118453f8c9e23fc49685d506b2339c359813502950fa649a8ce7026a225a004c4c3143614fc00484c30c4a21ec2c883e90ede020443f84e30cee1f843ca86c4910312b4459476f925a118c271837287d321ec2c8800909861a5403680010c4a1bac326887f09c619dc3ed87870ede1fec31983e88edf020428988cf121631d41698d8d12650fa644287ff111209c4196876f07d121fe46d8915125a0d2416981fb0f8a22d243dc4c30fef01b449a8081112d002650d84c30d2a01b400087f7125a24e40368935119e16e4124864f055a19bc312859109c6002433b8b730fc2152c2a6879512662c544088c75032e126c49547f7865a2fe2261c69500da00043fb84c318261c8a43bc4ad11b121663268341068a1acc289887888eb11d44bd4723920e263c21488e289871fdc0368675063220743f087db0f2a1e1c261871b0fa22c5416c803111fe034c39144c38d2a01b400087f7063220743ed87e70d9e2c9c3f087730cea0bbc312864d10ae1cbc17280310a262a843598ab5067e0d04107808908ae1d7c1bf89e50986138c17484b10216121242bc64d0df620e6289835d0d652076312867b0dea138c2c8897a8fef286c34a806d00020ff43fb84b70fa212b440e886510d2263c47182491516287412c481d895a0a0c34a800106322b2c19b825915160a6c45c88df007225ea3e8c97112da25d43e888d88fef1a5403680010c4a19343fb898f1136144c47186b318ea0d744c48d8f12391fde326869500da000431287f70a261acc1a0835d0ffa118c2718deb123206ac46347fd863218943af86a48fef225c44888790fa30d140d54095865a35e2036c7d1012a01b427683bf18be226a3e8c09500da16843e887f70dc21ff41728031182612dc49c897511362474256835b1546)) (q (ReplayFast.packedGroup 6 0x106a02ec6730b4216342f785f515f207c412b8525017d00f60048885002a168435c83fd06ca274c0438421089e172c60a8ad90bde2cd401e81f1140e1da43b583a5014e1b9c5fb805d088e27ac0a98a44810f005428d802715c500561a3889c800b005400289350172225a013c89d112213ec44440058012005401383eb000a02e4033c92d127600e427d8926800b002401383eb00e216142c585890042168400a826f0d721954442851b065a3304627811d0592027409c80ef000a0b8c17082b500ce06440d285ef0bea0f7c2948257010e28b40738ac714062afc3c189e681df09bc07b82b7057e06940d681250a36168435c85ef0bea0f7c294825717aa021c20b814f01de039c5658abf08fe289a077c0ef15a1009e0048021002a189401380b9105624e449d88cf0c6e170c1a680f30263287445440f38b320c945c740b9826a280201cc92d1272332c49d4027801200842d080150d7219544428673065a00e4102808918322e9c3da813d0272094c12a80b9035e03cc0138c2d00e20b2461b85e5083e379425440f3806603dc02d839f002d00e60048015110a008435c8655007203cc00282e305c206440c285c70b960154029853d08b617da002c009002a2214196802104de1954163800508a2113c3ef80e90322072402a4005865a002435c81670b96027400280e9086503ce33980268073002400a8885065a00841378655006603cc15b8b410b0e00e2092c45117dd03ce07b803300120054442867304de1ae432a802701e6172c04e800508a2114c2f085e5097a065457680e71581001600486b9000a12f41ef8418800b002435c80050b960ff409280e71542280c5658ac705b60b740538427095e20d4225412595a22ad457683750bc62a3a079c009004200e2077c3771569039e0268073864a21d2026cc2f132d00e633985a10b1a18cc57c40158012189400a899112f6263c31b83470632138c33d87db15f62dac2e188de802b005400483eb00e210e407e802104de00e40268337011223240cd8dac80e321c44348853029220ea026c3f1009900e600480210872020c2c280fd0b4209bc14186b9055a189409f803905960b8c1708073173601c40c885ef0bea152c11f837d1a0203664728c9511c501c6004808309ea05e40be818100e101ce1f58585001200842d086b9037a057427a81910bde03bc1ef84a2809b2e1c61b80e70262036201cc3f107d6161421c80fd001200842d0826f05061ae432a82c7037a00d40ae84f502ce114c20681e30be203bc209817a802b10e407e85a104de195402685870b8e172c01c8015066e02245d2822f0bca094c0d7841f039e379416384a305c60f5a00ac039009a172c2e3843901fa002401086b90caa005417182e10322015429e85f707be0f4c2514055897a03ca00ac13f007201342e585c70b0e002435c843901fa16841378655055a0b1c0d1807308a203cc25e805501d2073c00a819b077605aa079c4a5094611b41dd40738b96171c24583fd024a2b1c5508a3305ba03cc37e8759007a109c2118a031586018c6c44039809a171c2c3843901fa1684137865509ea068c1708039066e02241178299035e073c5cd817902fa059201cc6550b4210e407e80090d72008402685870b8e13d40d1858304de0a0c15683fd027e05740de8b9b02f205f40c0820d05260a5c0d2861f007201cc61b4039900a21a442980391019068e1378283058e06f40ae8337011208bc0cd841482bb00241fe869108c605742718b0f0d8d05764cb88bd0baa238a092c5c70b4204942fb81e7039e066c1c9816102ba106a092c1a303c6021c69281610925013600486b9004210e404180fd0b42013409282e305c206442f785f507be128c3878255030906462288453097a30c402d41858b4217bc2fa83df19ea2fb42518c2d017e1eb4155412584de102c092417b986e12a2092c26f0caa03f416382c50b4204940b384530822078c2f881e70826155c0e7416b8952184c15341678b4217bc2fa81e719ea013c61683df094a128c236817a824b00d42d0825108a2113c22981e30be2079c02d80e90322049418389a10b1904960b380630309020e1a3834511c9013621c84f500121ae401080fd0b420ab4026817902fa06040928071066e083418c849880e30b2c00485a10d7204fc1068293052a0a5c03881670106104429940838c4a17bc2fa854b047e0df4680874f11c61f0c46d40718b42021c0418bed0bea01c429941258872002401080fd04de19541638035143a002435c8021087203f431285a1009a05e40be816b04de19541638035037a060427a8283055a04fc1068161092a114422981e30be2152c0f3805b024a12ac34886e30c6e358434e46e380120ff44cb86c7917e00e447246919302236c45a85d58c6e1b2a24ac5a10bea124c3d681a28927066c1c9c633054d05ae1c98337011205aa1c9c26f0caa0b1c01a85a104a2114422981e30be2079c02d80e9024a059c2498495010601c406c8393002e104e0cd843683c7078c12b42518b4217bc2fa841b03ce1dda106ca3314ae290c50180bd8146038a026c51109ea03f4177826f0d722e6c5b380bd13a206841288abd066e0134106815502b601ac0c142518c4a0c644bf899712b218dc34e83e708261fb2026c9d3066e0a5c026825115b9145e28f83e71b8d) (ReplayFast.packedGroup 6 0x107444781ad000a06d4050888f010e18dc34e87ef0f2a2c5416c887c83a302840da81c9910a052443e41b5943606720d6c4f9112106760ce8087014106760048005033a09dc0d6889d00121ae43128191036a13d427c88910282320a0dac4ad0c6e1ae425b86250d3a2bac3f787ed0a321e543648141162a314c16c88a518e2241a0c8c63711fa25d416c8323192a0df411f8ba7032222cc60a80f30b8225420d6c19d00121ae400280a1096e0cb444784ad03560fac0d684f509f222440a084ed1b1506b62568461065a18dc13b84b70d3a2bac3f785190ef61e540a084ed0f8e123c2488b15142232142a78587075203b4165854b0c26185c2a082c7054607840e7419d80121ae400284b7033a22740d184ad06ca2b720d5c51d02762baa0d1c8fd029224aa0cec0a100121ae400284b70c4a0d9456e84ad12ea24ac46c831919fe312c2cc8337116506464b88975116606362da80f282770744447413992ea31c445941038ffe005a050c0091139025e2e18138800b18940048655000a11ac1f784ed10e604ec31b8c8509aa01fc002846b07de13b426a84f50c4a002432a8873027618dc6428141002a1a743f68b190182286c0048141002a049c4428149020501fe27a8141002a1a743f686c91632049c27683ef097e0ff435c818d041e0224639809706ca2b844f58a07014201fc372874b09d21f5c4424015802a22120c6c69d0fda2c64364818d18e2322c49c418d917a22a418c873e827732140a084ed1276005409d89910d76063462f8996831b32140a0893b024e19c42c8831918d20984132861f0c66242209dc671190a049c0a0893b1022242416c831504ca0bec3a0872b050e069c14480db164e1d345e887e70b4213b41bf837d031a08fc09d8997031222fc19e8d94831324240c2c2d9028e239209dc86d10e213b43388c71117e0224602813a82f718dc43e82d910f221d4010c3210f9d0016010800509e20cd4080416b826a2272010c021000a189403e863702f623bc46782d9069a170c5b587ef0fea1e54367865d0cbe0b64414882509e205aa0bdc637000a16ac32a8625068e052440b8813118607f42e18b6b0fe21fbc3f687f509e22d3c3ca8b190d9e21f407e816502ce0b1c165865d0cbe05ae02e83130201059e0de82350482030445241658c2a0984349831305f101f600486251276242447282d9028e22fc278833d011201f20aec4591789054e055843c82930d1c31b866705b2099418a80711aae047e3a0811e827b01c430787bf17a2047e3f78d58823b2e4452587ec8207322c45240718ae62b7a034c08d047901761be837f03be091c21e4021943600160048625000a174c010807101fa047413b8c3306ae2d9c08181bd03ca0b2c1bd853905da047c12e813d024a01a402e8431069a0edc46e413d8d7200d4541824911c5047601080050ba6002407b809d006903de391893880e301c406cc087113901c644d80358c4a164401a86370b6a02ec5c787ed06461b2403888fe806b242411888e4804300d405c800900420276041893b01230d344674021800a00241fe80210842027443288691272265c47185b5017609240fe87f10e322d3c67c8a1d012222f409f8cfa813b008400280090c4a164402e86370b6a02ec5c787ed06321b24496807189c619da010c0050ba600240338021009a0c6440e87db15f602ec4c081ab11c900860048071033a00d407e826f000a1954312802112fe265c4ac84630c6e16d405d83e70fe21fb45a78789178a133c17b88e3049208d40de8a1d058e04fc2f382cb0f9d008618c8020806b0014004809d113600d402e8087869a21e201ac89b000a02740048035110a189402e86370b6a03cc3e2887480bb18944c088e509c609242dc8b730a96153401ecccf131500d60048625002a227444d86370b6a164418c8b8e804318942c880f70b6a15d2002c0090caa18940028021132225ec4c789030c6e138c16c832318f631bc33d84f512aa1f8c3f087db112e1e943ca8afb01fa197432f854b0956333c25184a5130a0ea430e8b910b760d04699853a8043001400486b90caa008401e80fd01b209dc619835716ce040c01a81e506f6015c59c8b3d023e021c034844f0b960fac5b7805c80d30d5c03484f50239021e56e8a29010e11fc23e8ad3081e2b8208ec125017e0472034c189030e01a404c40bf86262efc05f4125932e0d34471411d8c4a03dc31b834d18f6236a07bc9810f66256a043cadd145211fc23e8ad315c2104404340d98012189406c83eb01ed03662d080090d72047422785cb182a14442f78c79047e10d42a583a901b224ec4678933069a14da06cc0410106049416c816d01b20df2092c9090a6e240208ec0090c4a03de03380830082047407b80ef04ca049431b8c09168a2e3c09cc5c111a504964c088e509c606d43e0411d8c4a25fc483899712b2238c23183e704ca18dc2e081fd0fb2346207bc0f70c6e1a7463d87ed11b6300447f40f7930223944ad8909184e2f6c3e0404186320c54483403d8012126c01e8277001200842d086b90caa027422785cb182a2cec2d085ef03e2095c020805c813b0024013809c81df23fc48484fb11e90276004809c81cf02fc4838321117902fe19183251149027644e88911996226a043c27719aa19542d0805d0b0e3544188815502a2))))) (q (q (q (ReplayFast.packedGroup 6 0x24746378331121e229c5fa818c8237001404a82e50062002435c89c113861894484891f132e260431e82630646138c23187bf0e2501fe002809505ca00c400486b902ca189408d807f0261059624584ad096e2aba098c11b097e002400280950c4a242449d891f132e0c541a180be8237002435c8095000a18940bc811b121624ec4778939125a019c271832303a9046e04a811b02920594483806d11fd046e0028009123e265c0368980812b04c408d8201000a04c408d81f10626012c14b804b0656201404a4297864a21a404a429586960d34463418d923a063448c4251959612b44ba8c95084907c6098832d000a04c40f8811b00121ae412883ef04e20a540a08d54852b050c5ce8c19096e05bc459425184a20b4c31b87cf065a012c406809484a3207c41180948237286c08d420d89f62f8a0f0c8d3012e13ec6308b6a823704c4002800903c2094414a8c350262002435c81f1041a0d2c31b8625117a179c63788af10ea04d462788a30b02161c2e18b6b02361fbc45c8795089e2ef407242958262078410681f1064a0a4e44d825d90ce218c169834b0c6e189409a8c4f11c607d412bc5c3048208e65b587f10fde1fd45a787950d9e08e411a813301ca0e0c051825383ae10f2128c97f186a08c619288b483c300140988009046230d40f8820d0696094445e880310020782128c20d05a607c431b87cf03e20d2c471880b100e0782118c0050262002410682d303e20d2c312884d10a225fc3528c35192a1f8445a837d06fe1e54125824d045f10f4099420d800a24542318005104204c41418009065a286c61a86b9123a229c2718325110604d46578c4f1486231c1a081f5170507c6098800910e221b404a81f0840316ac318832f09d61a4a0f8c00913020024002891f10d621bc0988a1b132e30d445f832503c20d2447241e189c60b4c312867b0fc21f9c3ca86cf1a05077e2e08b6a82ff118c16986370cce189466d8b5f0f9606f43fc80e4827b199c09e4165800a078448a413182ca0014004862514361ae4098848b08c212b425b81df02fe242c1a586e915ba13d41c7836282ff27541a381d315ba05fc1b141df8262122c25b800914361ae40b284ad13aa118431b80050c4a077c01c84f903a631ec48e41319436059400280090c4a04c403fc1f100fe24aa0f8c637068e01fc489897504ce0c640a9cc0917b901fe27683ef0c6e11ac4398c8500fe1352098ca1b000a04c4495873112e904c60ef800914361ae40b280050c4a054c485882b104e24e403384e303aa0c9409841d585a60d2c64a867b06fa1f6c11f8afb182a297c49a415388c6286c312834703c201b4431886703aa01c40a981d283ab286c4348865143a04fa0a9c26705a60d1c31b86670c4a01c42b78b5f0e9a0df41bf81d502a507861a38637000a189448e831918de31ec271890f09ea19ec3ed8afb172202ec48b8d6f1231077e0b2892d068e286c00287fd12fd05960048165127507460ce87ca82cb0024002891f0686189450d8997063201b405fc99b014304bc33d406d8c4a1cb2002c009000a12dc050806d02ca02fc0e88181024b12b41ab82770d722b741a6862519aa04944618df51145074605081650302001403680bf02ca002431286b903220d3446c40bf801201b448482d9000a25dc25680a102ca0d5c25b8b150f961b2405f8181866a2ea205fc6250d72265c05f8c7115960cc445f416582ca06040dac347012106060368005096e00244bb8909127602342d5816784ca0c5433582d90c7612b42308625162a1f2c39487bd019e147c4ea89c9034e262c35d86830aae14ba0b2c18102ca00140da806d034612b42308637014204dc6428c830eae187430b84f50a160cf434e87f10fde2d3c3bd879509221b6c58a873901da052416581f91186025c0b382c682cb00140da806d034606040b280138c6e1b6c009849d0f91059627884ad08c218dc2d5806d0292230c47f81fd0b8613e45b587f10fde1fb45a7877b0f2a2c640b38491091e2c54508816501da0b2c16386110ca61a4c480833d0a6a1b2c45241b580da0014004862512ee242449d84610c760b6418a8265109206763358b190899060603680a1000a12dc15680090d7202340d184ad15ba05e40bfc3ef09da04dc05e84d882f302340d186370072052448388ff09f231ea046c6b9096e18944bb890912761184256863b05b219ac13289d51b9501b605080b91436023403680a1000a00240bc8341068e00e42308637026e3214641861709ea142c35189270fde2dda01cc013007105e600486b9011a12b403680a1000a12dc156862502f105f62e18b6a82f32b7405e8aeb09f20e3c0ce8012817b05f40bf81790302291c51a8a5b017a28320cec97f11b60c640fe85c30fd21a92046c0051256286c3128005014201b41a3863700121ae44ba8319011a06744b641ad8c6e34343ed408d8c6e1894271808d0cf625c43ed8afb017506764238671026e321464186170a1625442e080f3040102366378c7b09c6254427a867b182a30b43f1823f011a2d3c46c85c319f101b6002800912ee18ec2568461014212dc1fe86250172286c49d86b9132e19ac18c8acb13aa0cdc45f8c710fc21e543df8b1505ba067417a837100d9067663887e70d9e1f6c59381f906320bf46fd88e481430744050819d000a) (q (ReplayFast.packedGroup 6 0x37c19d80188113317c07b8463000a0cec044803105ca0c4c31284df02aa056c0b08163067a05e408341db896e189466387bf12de12b44dc4179947e294c51289e50152042c174801f028e32ec463410780620b9433588f3121a22ac132863d0686076c608819d0e821ccc66682b11332267c083803e81ef167c19d8089006219ac1898625122a23fc31e8267067a22d43178c110e821cac3ca80cf0512069c297854b0aae19844bc847919610226002833b0c9e1f4c0ba84f501121f4c44840df8032031e01a8b3080530014014894681131bec44387450d9a1e7203ec915116a36ac4bd406d848622e201ac6b7000100660028625043613cc01a8313003225344c0893b0d72265c231806d0cf6247c3f087db0e561e1c537879d09ea0224484817905b2099432a8ab30512015c0758d4700f902264378283066e22fc03dc5f311c9006618980190112001410d84f300620b944de89310c4a01ec48588ef0eb624e203dc2e50062001410d84f315661af42e4862500f6218c48e8907129625fc5fd863d068636d46e98463033a07341bf87330f961e1203dc62500f619ea044c0190626031c04489390dc2052a044c08903e203da044c00509e6086c312867b01121f6c5938857096e07cc3e840c780320cfc1078313000a086c31286bd0b92031c49c867b0fc207bc38240c78d7a1724189800509e6086c044886310ce241c16c88e3005e05b4055823f048a226c21e835d070a12dc14540898b92022200cc0df0626001410d86250032242c412882912720e8c169867b0fc21f9c3ca86cf01ca233c1a4805c80330014279821b0032276406f89310c4a031c48e897f0c7a099c23187bf066e1d0460888bc818f0c4c002821b0c4a19ec39781fb0c9a1edc28988590d660cdc3af80c700da24620fdc00509e6086c25b873103e712b457441f18fa6226a06fc64f0626001410d86250032037c49c892d1242233c33d87e30fb61e6c3c3879d09ea2ec463a8935135e24ca06fc019000a13cc10d80df11c60d1406a8ae081bf0064189800509e6086c312867b0fc61f843ed87e70e321dcc59386cf066e037c12c8a8d053622e40eac24111bd037e1378283000a13cc10d85c90d4e250c46d829d116900d600284f3043600d449d86b9132e0c645674035800a13cc10d803501be0b940188a9b008223bc191893881bf037c0738041041e1dc449c40df800a086c2798acf0d7a17240ea88ef05b2037c256892b03df0e1444241d5800a086c2798acf0d7a1724044886310ce241c47182d9005e05b41228247087a037a044c6250e4a19ea02cc597168900d600284f3043600d4026808900b2000418482d3156608cc546837914ba326c0f9803a812b0dac1b68369151a297455981ef1935016601a804d000a13cc10d8059012a0d7c2ad84b706e62ba418c813f895a25d204acb4b15c20dcc18c8790811300d4026866f0c9e00146d2407d95d211fc572404d827e342a01ac00509e6086c56780198d7a00260f68005803201f420e801900fa13ac002809500620b940448313006a199c31b804d0696002447782631b9e1fbc5b5818d8b86233a004c035009a0d2c31b80890626006403e84eb07de001404a803105ca002431282670ade04f43e484610266068c23b887306c60752044c01900fa13ac1f785ab000a025401882e500121894349861309aa13d404486670c6e01341a586e90d3a12b43f781a310e60d8c4da8aa508ee1efc133876e8113006403e84eb0eae049c002809500620b940048625123e07c449d8a9b1366022423b806e80fb006403e8313031907c61898909062a0c8449d88bf09e206441b387cc832316ac27886930c2a1c4203ec07d00320cd40c841d5954e1a2455241918032063627881008237359462940898012001448f80951212098c00c803105ca18944d8800f03d21c9c144847d09e22a6a03ec019000a025401882e50012189401a8637009a0d2c03e814904c624b4009811d12661944609826300fe0d2c31b86670d761a240bf8dcf0ad61fbc5b5407f86962a844d8817f0d7501f647788ff04ce118c09e404d812a00144738149121500d600c809500f9006604a807f003200d418980e7040a16bc21d804d10d235e2026c313064620646bc4035806a006403f8005012a0b9401880090d7205943128aa1009a0d2c5538305190a11ac0c8404d80320fbc03f8005012a0b9401880090d7205944898b9d110500d600c807f000a0254172803100121ae40b2870d12ed006604a800502360134098834b000a025402681310062002435c82e501ce02244f2801900fe2e9c11f811b0c6e27044e18625006a219c4bf890708c6098c0f4800f16be1d343e4838311d202a4129403580fe025402680e7040a046c31b80050062002435c82e5138a270419188ff18de23d45fa80350cad04c6473832312390136002811b052a001404a803105ca002435c8aa100fe0cc408d8637138a27044e18625154e0c0c098804d114a22f42f3875a809b01fc002809500620b9400486b915422a9c181811b138a01345fa818d120e2ff44c7418d800a0254172803100121ae44e0862503f6195a026c11b0c6e001404a82e50062002435c89c113860634483804d0736323a0c6c637000a0254172803100121ae44e089c30c4a31c407987e10b820e6c47a4131922a) (ReplayFast.packedGroup 6 0xe448582d3088900e62e588271056195440880f908da11bc4998d9f02e206cc0fa8cbc805f00b44968463000a248404280190c6e1a54333862509e61ae449c8067007227642cb86770fc21f6c3df8afb04c200bc1898091172602ec4998185126900be49c85970cee1f843b98463159e013419188ef0b52284a016c0190c6e0d1c0a4802f00fa00b4189807711fe0f94038833d114901c6038859b01bf2c244614077805a0cec017402d805e2cc40bc8019005e01f406f84e107ca118c0a483470c6e1a5431286bb00ee051c40b881311ce00c4133811d039a24040958129005a15ac0e9817f095a19440d1402d84ce118c1a386370cce18945b58c1b0fde00b439a87bf09620ac4290852301e1051e34a86bb0b3e037c03e8463068e18dc3128631028e063c2b585c30b76170434a86bb035e00ec15488dc835f001431288a7116e06bc0e986511101063e270846307ca0d1c31b8b6b18361fbc3f687730f2a1e241068a6f05e6047434a86bb000a18940c78619035e00ec2a582a901ca245a0d7c8af116e172c07c41478b3e04f41308267104634d4453407780321a5435d8179005e037c03e84e107ca05241a38637028e205440c81c9036e2dac60d80770fda068c3c4820d14de1e7447a82f309ea04740d78900836f170c46140778c4a006431b802f01be118c1a3813d04c205240bc88a500fa13840e48813102e167c1f2800516d6306c3f887ed0fea068c5a78789163230ec367865501fa083417b88f50b9618bc07c88c300ee0b2c16381bd171a1c1c11a842f036208a20a3c6950d76167c06f807d068e09bc0a381b70b86228c4068d34836f09bc270846307ca18dc3128b6b18361fbc3f687730f12083453782f3023a063a0d7cccf0bd230e20c7ca13116622bc45b81858aae333a0a3c6950d7606142e18146830b167c31880df00fa138423183e502920d1c31b8b6b18361fbc3f687f50ee61e2458c8c3b0d9e0834312801b04de0014509880310ea228c45988af00ee195407e85cb059603e415182c7036e06cc0e74179805e2cc400c802f00fa037c1f283470b360c5c31b8071161216cc4638019005e01f406f83e5068e166c0fc83171a3218dc0388b090292230c0a3c6950d76167c2dd85b1000a18c446e865301f3155c62c852c81bf2cc41a386370d2a189435d80df122a0b4c13388db0b862dac3f787350f2a0abc0728b15037a152c4b681c31b3225e206fc14911fe18c434a86bb0b3e214c03e826f01be34d445a40df829223fc13786370b36236c18b81f90b861f3c120869b05961c54044c8a1054501f60a4800511e60cec59880051286118c0a488f3068e18dc34a86250d7601f44868267023a04f44a28317044622aa03ec0051286052447986950d76167c419826f00fa0c5c69a88aa80fb00140a488f304de118c31886950d76167c34984df110e20c44168833105e19b41a386370c4a23442e18b6b0fde1fb43c48b191876083403e81fd1a361dcc03b893d11560b2c2e582a5054634b406d81af172e12142c684ab095a081c4a0865501f101f62e183470c6e07e43e782410d36346c16582dd07021c5415181a7007e0852017c019000a086c2798625068e00bc03e80890626052406f8147120e165c67f88c2828f0c4c1a38337020f22f445180f78b2e33fa06fc625000a18dc10d83470d2a1ae4279802f00fa0f944ec81f90b362c246a18d190b76238c0f088dd18f613e446c8ccf0aae237a044c625000a18dc34a86b9068e27643338acf0632022406ecb6b0b86238a044c4630fde1fb43df82f3054101f61a3897f0632165c67f88da805f001410d83470c6e18944a583190cf61f6c57d8b6b0053170c4684019803200a449d802f0676242419e8185117d00f616c8146805f2cc44c0846310d600144a68625005e247c31e834304ce07342d988bf007a01f418a890880fb0b4c31e86250076152c154865d1b9a262a01ec26706860b4c31e8625033a1ccc3a787cb088900be35d859f130200144a684e110d621bc01e890905b2040434088e5005e05b41228247087a06fa01ec6bb0b3e2604438863104de00f469a88be80ef07f431282f906fa0dfc3038245048e007c21e865f1a1e1212036c46309c229bc3c58773142500f62318005129a13840fc8317113a01b401e87d50d9e23940418c9c807b00144a6859b062e07e433483e50c4a2c544bb88e501060904680837d0a961d4c3a78b190dba15e459785bf007a256a036c005129a166c13782cb054a0a8c06d81a700da1c5c10b824111c901b613786250ee6121424484ad072a06cc4bb852d0caa03f41548707058d00a600c803501be00a4036893501ee23bc16c807705ca0cf42614077926a00144908593125a0f9433481c7031e233c454829b04b21e542dc81f70aaa26b436d82e712661ec410e406d925a0014042833b0dc2317c19e862506260b9423188ef05b2242c131863d1b3622a4002892107ca05540ad81630a5622142ad84b7125612b452889e3144602a4085807701ba1bfa014c0df003200d407b808900da01f401484e100620b941898ab302aa056c0b0816302f101f619e807c80db02240028475020e0f940f7833d05b20f94335800500da07e42cd814711be21e42aa835d17b223720f7c1071206230c43e835d01a6115422e410791e6251c21488d081ef))) (q (ReplayFast.packedGroup 6 0x1410d8007001e118c27986950d722b3c00c804b012a18942cb8b0f064a01cc5ca84f9100a22cc09a88b70c66021200cc0b900e6226a007c007000a13cc00086950d72086c31b80130c4a25fc62087db15f6003c567801911fe0b6419888ff116a01b601088da80330cb4567400f8c6e0c8c19288ff116a36441a08b6b0b86236a003c0010d2a1ae400284f30436004c312894b110e001c0078331159d003e1918c2911e5001e4a586950d72080c3f386cf0d820d5c570834d11a100060098007066a0064000898109c2001c009800509e61ae4196890905b22acc1bd88e5066222fc5f68241151900060038013066a001c00983310032001c016800509e6086c18980130c4a003c1728031137a2acc4df80010b9201b406380e9040622f2074c4630062001431280c7040621ec48e88e30ea2379a063c463006218943f087e70f2a1b3c58a842504b620e2036c62512fe23fc48a8c41005f0e6c3f0400f800e006401680050436004c1778625001e00bc45e8c4102961f6c2e4878705ae35ca017c019000e00b40078013000a086c312802f024e04d453786cd0fca0146101889a805f004c177862519ce28c427a86a90f3a1c243c586cd120e1e543f282d9162a04e4289889a801f004c177897f116a052c2e48708800f004c0038051005e2604484866908c601b448f82e5001e22fc08080c706822f7c44e40c788c619a40b585ad040a098c31e82d9000a18942ef830f0d761a0430c88e5016e36044c540b78b8e03e2048c5ad170217ac297400f8c7a242416c8625064204046cb89b11542069c00786810d0a1f246e0852e80a3004c138802f00a20d040b5830a80a300640178013000e18c44c0803516621a14036816b123e0b4c3128051117e166c27083e508c619a4436887104e2001418781f50416239412080771316021425b8977095a2c54266839109c2325c0ac815f016e10044f140858ca22bf203bc51f0b7e070c3c7405184e20142036c007005e004c0c0889c80a33064093806c806b1a3c5dc8692805f031c003c01900260014312821b09e6001c01a802f00a201dc1728031137a2a6c0738131040a18f41a480391882238a03bc3e50cd20d04002862519ca05cc67e812701ce29bc15089cb0f1a1b343e587e50406241c47188bd05b2166c58a8b2f09910146002821b09e6001c01a801305de25fc47f82d906462b3c54d800105ca17243848760806b1ae44cb890906462b3a017c00509e6086c0098625005e00d41728031153626f455280e702620d6c102863d0072310444d403988c619a43f087db0f7e1e1c1308cdd14dd00d61ac817301ce2aea017c97f11fe0c8c01782d905ca2a6a003c00509e6086c00c8013000e0d046c880350d72265c5e988be806b004c13883410616049c5a085871b22001410d8625006a29bc36687e50406238c1a4891d11362fe467e825b050a25d201ac4c70025001e00284f3043600640098625006a001c35c8997159e165c1928677117e1f6c60c80098f0e049c5374007806a004c00284f30436006401c8077001202140008ae115660d6c0288233000e2a341bc8a5c810b004c002821b00ee004c138800509e6086c04081ed156601440038a5d06f22a346bb8bed01d2330a004c005043613cc0048ace80ef09c431282cb05a6247446385970cee1f8c3ed87190f0e29bc093863318920c3c15188a703ea069c1928241042d00e60098bf900130024000403580260014279821b003218944c0897f0b2e236c33b87e70d9e00bc48a82d30cb60e3445a402f86b205cc1188aba80330064002894d00260cd4002802d11e60b64189894308c6189410d84f3129619ec3ed802f121a0b9431e8d20805f001401688f305b20c4c312821b129619ec3f08795162a004c177814b0b920eb2016c32d00250066002894d002600641a0802d006a1eaa016c005129a006401688f305b2004c177821b09e6252c1918acf1536000417285c902e61c24455402d800a004c4688349121a02e44434019800a2534009801911e60b6406388f3043613cc4a5832315762c8c54d4019800a25340098019006a18c46b58bf919b2167c0bb4019802600144a18625043613cc4a58019115630640b98127121a0a8431e82d30f9605a432e4019841e0c946388abb0fce0d6436786c0802700640168091002600b400c802f031a23bc16c83131052209431b862516d61fbc3fa87950d9e2dfc32e402f80260cec0174013810a00b401c88a9005e0014496801901e223bc00982d9031a16b449084630c6e199c3128b6b00ee1fbc27d8795110a249c32e865f0c5e152c255852d199e0e1c4998d5b0a3e1dba078c5ad000a18dc34a86310d1a1aec0c6892100ee13d427d89270b9636841e6803b074217a406b4039805a00640488038810b00b4048801880ef2e143ce4039805a006431b803900cf23bc16c8021119d00e60178019005a03c42cf866d125a0014042863100ce063431b8b6b0fda1e2410689270fde1e543f88763000a24841f28c1b1256166c23186250072242c03b80e51266152c0b8852d04220e5467040f18d2a01f635d8b3080cf00bc318866d005a24b400280850032167c0c6806680ef155c2968ccf072a24ac25684cc80cf0014490859b07ca209431b862516d6306c3f787ed0fea24ac39a87950f121b3c1068a6f124e) (q (ReplayFast.packedGroup 6 0xb4c074cba10cb501e6026862501b6037c2738597188201e45a287e70062229447386cf1bcd037e45e891d04822d1a03cc28303fa1894273859718821f6c5938bc71bb60be441088a70c1a01e206dc001097e189447188c709ce1c2c62040d5800212fc31284e718821c2c3ed88e7114e2c9c583407f800219c425f862509ce310438587db114e2c9c0fc82f904c23312039c64d1acd003e000800f068201b40098083127501b637c888480271434009853e80a3172435e4039853e1414009c6bd0b922bc2007c0070c4a00e4327800f00260d7402884e718821f6c59386fb1109014649c8275117900e60268001117e1ae44728abd001209041b2846b0a0e195407e8b5514f61294027839c801f09bc02686250c9e003c009835d005a12dc01c88a9127224ac467859b188212b40fb82410fc62b2c53c87190d7a1aac31985eb0bda37b201cc875000a189402881f90fc61f843ed87e70f2a2c9c36782f90c1a00e458a837d0482236201cc7730e32166c16586330c4a0a8c15281a701b6085c242824110ed00b6327801b800219c42358810802701340008abd0d7a172435a85050a1a12dc43f8ab8801f013400084e7127222f4471866b03f2090406a859b09be2af44e38be514ea1af44ac85ed07c6171455b87a70806129a004c4b702de25da003c04d000a1894490894b115631c43ed87e7164e1b3c46883450ab209046f88dda8003189400980010c6e006c0078127005a001c537878b0d9a1e543f9800906960b4c0728b6b17222c542a585c3012e237466788d8801304d444140078036001c00485ad000218dc0028625122a0d2c169803911fe236c2e18b6b0fde1cd43ca8c0f162a19740de81c312da152c4bc8547070e311201cc01b0012004c0008695186900b60078013000a00b2007c01b0012001c0098333040a16b421d800f000218dc34a86670ce6001431285df1832153c187830d0d760b94018861504c2186430e827f068200e40368463018e047427a80730b862dac3f787950cbe12ac05b8735122e076c15880ed094901ce40681e119d62372036c013000e00241998205061a0d0418786190036306401880010d2a177c35d86370c4a23fc48a88db0b862dac3f787350f2a303c32e81bd0386152c60189788073004c0038009066608141868341061e1864130861500021a542ef86bb0b5a00144a1811d016e251200dc013001208140038333000218dc0028277177e2d6c1878341024e221c03980388013001c0098335003601b400484630002199c009862501e201fc0938a6f0f1604d401882e510ea21f419089b1107101fe078806d0036002400086370026153c14a80c700fe13e427d88a5114e22cc4578263023a22dc06ec3b70ca2173c632407f8026000431b8007001e006c03682e50062002407883e50b36037c2a78695018e13e427d80dd04c2186408e807f004203bc47e89010b9e0edc632407f80620b9434a88c3118e01fc46e40dd8b3600c41728637061e07d406e8021161220544e0899d0d0203a206ec30f03ea230c404832101ba1a0455040df937a2a6c58f83210682037a03fc32100fd03c600d8001000a006204ac34d02f901b600d80070002004c0c0817a803318dc00c88aa804f0b64010401b8012001c00086370d2a004c0028271065e18c401a806d0036049c0a78135054a2c84441888703d60d2c0638a6f05d613d427c80270d9a045c091888f0fe6128c5c883b71129006e0098271000e0cbc036804b000218c4141800908c6003c33a863705de1894627830b03ea0d0404a83e5018e13e406e84fb0b862dac3f887ef0fda1fd45a787730e6a1e543c486cf003629bc0748803100a229c459808505a604cc07288b7095e01740e18551065208f411a82b30e92029436b40e986160d0431b85c316d61fd436787ef0e6a1fc45a7859b04822f3458481710c1603a416982b10a4e0e0a074c8231226021448b40dd86160d04451880d0b36236404288dd0b7605c2063cb2b0d39025631b80050c4a20b441888ab11a224342e1824105a608e2036c0050026001c197800104e2002431b8181010e01b41878127110e01ce43c8a6f0b861b343f98b6a80db004c00380010c6206041388009001e01b41f288790ffe1fec2e18daf1836223a036c0050026001c0c088868013000431b88b50012004c45a803904da245416980010696004c428884d0c6e189462781f504ae236a01cc00700260604448402d826a221a007c013001e001c19984df0201003e26f8007000218dc34a8013000a003c27088ab066a00d4318801991e60b6401088d0801f137c00380010c6e1a5400988b5066a00d4318800991fe0b6403640078026006419880010c6e00b400388bd120e0b6401088e2800f0004002821b09e61a5435c802d00e6001c00783e508c618dc00986250b2e2c3c62087e30fb6002401c407385ca00c4559403993b200e40438879161221d2016c02d003100e64ec866706ae318c57081f50d2e15e200cc00f000e001427980010d2a1ae410d89d90c6e004c3128acf0032039c10280391882241c16c8ab305ca2d6c44d4019801e001c00284f300021a5435c821b13b218dc0098625003208146c88c1900720d040938c4105421fb406e40198026001410d84f300021a5435c8acf003201cc45e8293123901ce00982710002) (ReplayFast.packedGroup 6 0x223c43e82d9162a1f2c36481170cf622f2011c14100462bda015c00700021894015802d05ca00c401e84b700f224ac23084ad137626e41df4079805600b40008007067e13bc01e80cd00f204dc0454079896e000426b861702ea0ebc03c40cd8002143444280010a1a022e25b83af111d00f619f84ef0a0a2d0c4f981370b0a311c039402d8056001c19d8087005a01940fc8283000e0c4c00286250242036c1a2824101be2d1c2738821122611842568b83007900b600380010ce20014235864d0a0a027c2bf83f90059021e0038313000212fc0028625115222ac45e88a709ce31041a1812e80df25d46f5891280a7014c4864065800a248449c84e706e5014e273891c808f001431289211272139c1d1403d800a18940378c8b121a24745e884e70fce3102016c6331b3e0a4430f402b800e0c4c312802d005600f445488b3114a118431d826511460d140ce87cb0e7100f6000800700560cfc277802d096e193c002804702ea00f40438259095a2a2c343805306ba1cea029c08704b22a24640867100da29fc355805307ea13640a68a1f09022a141c383a707aa10d2029c08704b211544438a8708060ffc4ee8a8500ca022c02983a6808f0004003802b067e13bc01684b70c9e1434036803d095a011c3568c5e808f1304043888a807b24ac46c803d11f9008e0238049032a008a015c02d096e193c00380010ce20014312833b04de00ac45588bd1166139c6208461095a18ec3f087730f2a120c5088b15072a152c16588110c6614b4071859d09a21af4574402b800e0cec016864f005601441ae80cd111e18ec25680010c9e01441ae826f000a189409187730f2a284458a854b0596038e22f86130c4a038c24380250a5a06cc1ca8c770906011426f80fe81c715ec2ce86bd0d5d033600086711021027e26a815509b9014635980510d6900ae137800706760a0c01684b70c9e0ab400086710c4a13d4286888f08c212b431d81230ef61e543518491091e284458a86ad01da00ac1e182cb05b60b744ea89d7058e1efc066809f01ce134c52380e314b6055c1de8a2a813f027c12681e31515048e3f0811798e2226a016c64f000e0004338846b0a0a00b419f84ef09aa161403986590d06187c13c82bb094a12a401b83d101fe012425e40e78c9e2042004c50508d6193c11b84a5006e03ec15f81a5002d001e00080070012039c07c410783ee090465a40f989de041c30a803481cf0024003804b0001021e12781d4809705042778b1f1b161ab434786130c2a03e2004c087000e000400286250012039c138804b0282313c1858341022e0d9c09188ab117a201445388bf09ce165c3f5863d025313d45b24123864a247412e8996822f000400380090282039c627858b0206021c0028625022e000400380090282039c627858b020612dc138830b010e012c1928869123a238c4ba87eb05a6090425686ad02ca1404545410388d6141426e4009810e001c000814102061ae40948caf02460d0425b8251001104a617280311541048e0a08271189e35542c58b9c822f22ac45e88a71166139c62082d31be5040e08b84b7010e189408182e5006226c44d98a99095a244c09c802f11f9040e08b8007000205042a7808704e2012c6578c4f01022e8c2c085870b16048c23884730205048e25b800109b6137426f86ad15961df409f4121929631c45d086c0822f001c00081410a9e0014235850509ba15fc2c583f9061e313c30a8d5e810f021c00382770002045c083c4ef01f2184c01a40f9828213bc187858b09b5021e00380f9010e039c19280b9113503e60028625115622f445184e718821f6c57d80f9117e18dc04a40f98c4a001445588bd09ce31043f08795000e00041ac864f01aa33f4459873909ea18e2043c0070002189408b86b9020e18dc04384b7159612b44ba88d9069a170c079408781f2021c0a08502810f021c04b80f31135041e0008007022e1ae40838008822f05046724107800e000406a86b901f2227206ac3590071001e007800680ff17041f18d18809b18c469c4007800e18dc34a8001000a189402686b900fe248445489390b36139c62087db15f6041c23580d512160e8c1a58c250f3e12ac079893309ea358c2e0892681ab001c02686950d7201fc083800101aa195423586950682005409b80fd16aa141c252818707a2206a083c4b702de24aa06acabd01f20d9203fc007009a1a5435c8347157a0014312810706c601fc45588bd114e165c5ee407f8d2a1ae40028625022e166c03f84b7159612b44ba8bdd122501fe1a381490c4a001408b80d503f2166c08e800108d6194403f891d078e04dc2e0850312b1035606a8906823b04744c48747123904761a38b9317ba245a08bc94b121a16645ee4107800e01341a380050c4a045c08388aa822f001c02686950d720d1c55e86370002001431280290b360d9407c84b7159612b44ba8cff11b103e6235865501fa2d5428384a507620f4425e8121009e2b02014c94b005203ca078c3450686231a03cc22712e1001e003800f990e0002003c001009a001c0078079068203bc25d807300a20a7a077c62501de24e449584e7095a0e8a077c4b70002189433583431106247448984e718821184256863b0fc227243df82f5026e290203cc00f000e01e431288a91272233c48584e71882)))) (q (q (ReplayFast.packedGroup 6 0x242c49d834b007d014e006802500a6019e1a384ba80a700940038337001a1ae401fc3611579007e09b801e801b009402d8065096e001c19b8001097e189401f80ef00a6003456584ad12ea0284489400d804a001c19b805b00ca00fc02980ef000219c400286250d7a172435e85a3007636846bd854b0bd600340fa8d4f04c20be43a08bd10f2a1f9c0728c411239014e25b80050c4a014c273897508c212b44e481d2807f00144868343007d016e012800100b6005600a8659004704dc011405b8002001c012864d0a0a014433880050d560d7c09b81030b1635ea01fc001097e0014312890d129602fc4904025800e00043388005066e09bc6d28c49079a00ec2d48da10c66009432982e105c60e842af800d00b609546a7403d89ce226a016c9210632252a00bc58b07f20fec21d8016805713bc36a40278c5e14ba011c5850205006e481844311e9006623084ad13aa074a00ac35f053d004e1fa8022800f001c00a833b00020cd40098019026e072200cc013000e005419a81b50026006431b8007002a0cec00084ef066a0c4c00d80670c6e0004002814903f223cc2cd807100fe0f8447a80238a16136200fc5071685006e0098007002a0cec19a81c88033001c00a833b066a22a40a488a48027001c00a833b066a004c49d8189117d005600980070626000435c801b002a0cfc1728031028205944e089c300322474483899712ea0d2c31e839b0a061fbc0ef89588033004c00d801505ca1ae401889c313820004003833f0282059418980050c4a007c14a803d0032140c2cb808a803f00c40038313000a189448f88ad005e242200ac01b00261ae40038001000a18941968087003e049c09b8155029a0d8c00a8ae114522744029802308f611f40e98938803f006c003832d010e004c1898625003e24e44318867123a265c1a382d30ade2d1c3a687c9049a092c117837e803f006c003832d010e004c189862518e2009c24f80070626004c00d832d010e189463880270c6e1f6c57d87e10ee6166400f82830d7200040028b8f19be170427a80790052140c1d984b700ca117c03d806e8053243c5ee8926804f000425f86251276247c25d812e803f006c003832d010e004c18980050c4a005400f894b127224744cb859b03f2047431e82671bae01fc09e854b12b211846678974803f004c00d8007065a0d8c35c8015148a021c1418001000a189463887db15f6227431b8cdf09ea01e4570815b02c2058c52c8a29018a27aa00dc013000e0014312801b096e007c19f8019005a139c62087e10f2a1ce438d80290c6e049447e802711b100a648486d312ed007e009800700020cb400f8127026e055444d80150d720014312802b06ca2b8200fc007065a0a0c00d84b700261ae41898001000a00a400f803f129624e445e8975132e166c1a381f9095a01fc523895907ea13640ad816102c6296c0668a2a807f00a400f8007065a0a0c00d84b700261ae400080050c4a00fc31b807904061f843b9807b12560d1c0d6407b88c212b4574815b02c6036203cc4df09ce13641fa8078807f001c1968283003612dc00986b9000a24ec45f886f129a25dc2738461095a01ec523401f800e0cb4009831300020014285803f129624e445e899712b2166c1a3801e807f000428584f5000e0cb418980050c4a00fc31b80790b2e025c2ba4079924222ac49e83470b8203ca01fc007065a006c25b82ad00261ae449d8977095a02f40418adc8053226c0148013000e0cb400a8283003612dc35c8001000a189401f82030fc21f6c3b98afb00f218dc5b58cdf0b8604ec1fa84dd09b2117c0ad816311b2036631284ad148e121452d80cd818a27b203cc013113900fe25b86b90002001426f84e709b225344a083f5095a06aa014c89b002613d4003832d002a0014312802904061f6c57d803e8053001431284e7129a22ac31b80288037004c003831300020014312846b00360cfc0a082770a06006401684e71882165c3ed8afb00f2027c2c58cb906220d0444e808b8c6e025c5c7407989ea141c06c803f99be2272016c8bd120e265c471802185b218dc01040198032253200dc655003500ae27388ab004731c427387db12422c9c645401f83f201fa009c0010056050403c8007066a0cb40098023096e00c417283130c4a00b426f815b02c2058c01e8461095a18ec58a89bb137228f45288a2313c61f2c054810b007e1ef400f8263011500f609c8ba1084900b601184b700620b9400080050c4a1f7426b802d06b6117c01e84ad137626e42874079805600040a08007066a0cb40098023000a189403c88ab117a1ce42738c57188101e6000850d005605040038335065a004c01184b700620b94002862500f2137c0ad816102c60484045888f08c212b44dd89b9147a294451189e303d20316054801e8117189448e89131be6310203cc023096e00c417280050c4a0484016803d08c212b455689bb1372139c0f48906807b18f400383130c4a25d409c88fd0cca0312016c4b71226014c3bc4023800e0c4c00080050c4a19342828b430206014426f857f07c216141a0835b0cb21af443a80310242220c08b863d0b361f8c3f087e7165a1d8c39586cf0882379c1be84091186084c6894013800e00ac196833500020504189862504ee0d6432780d5002630ac188802309be) (q (ReplayFast.packedGroup 6 0x167c31780b6806303d41ef402f826e004a00bc59d002d00b626f801e805314346ba40258d6e02c2011c3530b8607f468a401b86761c0200cc63106761a3200bc5570be1003e1f3808e801b099409e400995f62c9c6ac40078b7614ea002c64f00a1000600480070002003c002833301f100160078009001a001c35c801905ca00c40b28331000a2a84014832312e9001600680190062003c35c82e50012001c00080050c4a050419880170a062a84098863d00461154555801b0646252c4ac8443131d006e00d88f28047081418683410b4610ec011832310d22e24283836680472064479890712122e242cb84e7025100660038009000209dc00bc14118a5003e00380090002003c199804a801f0034007801905ca00c400b86bd013605944b84017800e168c2e48009040a000431281410662153c629843b04c209fc5cf8b3b07f20fec00b8c5b10d2208c406884b10aa20ec332863d08c2070c2df80b28033001c0cc8008801f0024003800101aa0504007857f0205003e3268505040a0504198854f0206314c281814508760fe413f8019171100260118009001e24e2004c00500462484004800d0c4a007462b86da8047008c00484b7000e00942d6802d0292059c4bb402d800e16b4006890911fa18dc1a38461095a230c2e18b6b0fde1dcc3ca8a110a9600b426f8114805b1894241839518890096011802d00120034312808d00820d1c0a480328047002425b800d000e0004002802300620ebc489894111fa0d0c18a802f11b2009401b402f8cd618944ba8039003a1b740174023801e008a01bc6f708521d045828970804b13bc4fb400f801e001a011c009001a189402080230052099401b80390dee236401288e2807318943a08bd10f2a1f9c58a801d12e900de002862512822344230863b162a0d140e84029801a001431288f3120e23f4012cdf30039008e003800d0082002425b80050c4a0b6c16e82d91026205c4798907118623f4273801d068a1184256863b0fc21f6c57a87730f2a2c9c1358269141612145088457072a0e641cb854b0b5214c40118225043e038437786f30d7e2ed402f824713b9008e1da8ab880130024011890b0c7a003417288ef05b2000431280251276199c1a58029119e0d842e189b516d61fbc3ca876f026611dc2778aa480530024012893b0cce003447780231216098c31e82e505b20014490862512721ae4191801d13821b12012c0070002327c00085050c9a003400488ef0046242c131863d05b20014490846b0c4a24e40288323003a0d0402387e109563502011c009000a24840008625119e008c49d8637069a170c5b587ed0d92007449c80250c4a24ec467834d0c6e170c5b5800d11de0b643f787950cbe19743fa86cf1052209402e4023800e003c000800900720d74442401d89ce3102004c00d001200c41728001003a019c1b08aa70d72321c006803105ca2a9c35c833d000d0076000801d004600961898c868047007400480f1001a00c41728007004a0cf4000846b0c9a03c42828175001a00c40118037000e16b434a82e5091612fc54e84ff0f321bb409b803c804b0d7c19e8a90803b000400480f1001a12fc3128041004a00a400e84e71882165c5a2812f118d007648e801d11c500f611f81030a0628ec2c58d1f045a101c0318a6113fa02940304037801a00c46e9816d118d00a6020890709ce00a2012c00d000a2434479801d11a10026000800d004a00240418007006e003e19e800e806f0024016800d0c4a00cc0a4899700b22392019c8c3120e03dc484402d801a00144a6814911e500260068001001200961898c870081008e00680010ce2230c4818ca104c218bc30f4009800200241a0806d004601ca004c0010a0a11ac245800d000e1894004833d013e15fc2c58585004a00b401482d90066238c37b816d0e8208fc39580cf034e08ac0b18151168500ce13282d908d6027c2c5857f1882165c3f087e718d21cac3678127019e0df45a181a7047e2fa2016c00108d6027c2c5857f000e0cf400684df09ce2d0c48388e302a20b6437b816d0e8208fc3958dd10455009600283ac801300046438001001a001c0028625004a002435e87230cb2139c2cb858500522d1424b88de8013001c2d18625000a00040068505004a1954028835d0cd6002425580eb007a00a416c8265136221e437b87410ee61cac3ca8d57019e198c30281a70a9623c424140298cd6230c48381fd1882165c3ed8b2708ae1b7409381030a060f8465688f4801318940028001000e003428280250caa01442358389094a00dc1c382b701f60aec0898a9305b2205448384e718821f6c5938457024e040c2c583f907f6005c0d88008804b23cc4a588d105b21f040b6874117a208fc39587e7019e19ec0d384df1a3e27ca006c001001a00ac003400d800e0004195800c8033316c022803300860152006c0250c4a0034184803f0d7200a425b8065063200644ba4029807e009400683090c7a0014016862500a624e449d84e71882165c1a587e10fb62e543ca8afb126603945b5854b0b82333c0144053800a001c000867100a604dc5bc858b0b0a35ea029c00d0632226a01fc025001a016c25b8065063225d423084ad004a0c240038001000a189418081d30316137c4ea86ad19023682006c025001a1ae4003833700a6) (ReplayFast.packedGroup 6 0x39c2d187f30e8a000c49b88e10dee0d1402c89050c0e006404a808882272384001893706321f94073874510c2217437b834500b224143008a1d0cf2165c4a440ff800624dc07cc1fd11c1039e45d80e711761d140018937062e1f9447086f7068a0164482860118e2264c2cf801881cf23840018937062e1fcc3a287e5068a0164300860718e202544c980898d6e265203cc003126e0d1c06d40678182264a027c003126e0d0c019c91b01a62262014c34f1842070c6068234804b09f41048310800722644708117009e000c0128357123626542e180331176090436f8112804b013c0128335132500964708003132a170c333804f006622ec0fb889901f201e4430885d0cea166435c8a4513a20cb407f890509ea2c5c6ba87e312fa13142bc400391320204430889910ba00a44be866906b6238408b8033117609040fb8079120a000c16582e506f6034c5f68957134e0df43a9800f0b3216544c980251319000e44c835b11c200cc45d824103ee01e4001891b04ee034c3278957058617140de82350e3a1b2458b81811325000e44c835b006622ec470824100f20ab41668a6904b2019c32589870006308a033c2cd0982264c3158066809f238408b80331176090444c80f900f212e448d808906b60c2c53a8271009e2f0c5f089048113226407c84b91236045c01988bb048226542e180890dbe2412044c9950b86226407c84b91236190c08b8033117609040fb80790c6609c407389930b322dac3e787f105961c6404440e781f209c41858633132a226425c891b0c86045c01988bb048207dc01a80e70f9e1fc416587190546069c10b859b09e2252208bc033117609040fb889901f201e4430885d06260c8419284b9120a264c48d8633010203bc02d8a1b006a26542c5897d1306252426f86430b86166c1f28b0b00ee306c27a84fb130e25cc076895682270cb4482410d94362412085c1e50781040e314896681ff00cc45d89930b3201e4189832d120a18ac63680db8d3e02ce2e188e080f301e447040918b7a2d7203cc3410692226448d82771a1200cc45d8079120a0c84430889910ba0d344ca802912fa0d2448d80d312ae024405989930b3218ac06d8966816722641a481811235024603c8899069a26541a4891b01a6255c430885d005225f43278277068200cc27a84f7050201440d4857d02ea25cc3418c330efe203a03cc341176e2262019c103132a217443080ff1326016c4be896708c603041998b310202137c31785a9040a19cc35d8091036200cc44c8b5b17be02cc1a0827f00aa01e44ab40338c6a18fc019898681ff226433a80ff120a081419882bd16b6246c17282cd0215039e1ab80e68217264c35c83231541040e15e889881ff306407cc135113103de3388dc88087183430285ff06320d1c60480430aba19e207ac341050223841a7891a81e30d1447040ef826a313a076c5cf0ca2333c01883b718f2186c2a4843f01ba02d40d083dd0b4e163204bc0970f5d03ae6a586b4813f0c6404f40cf8b820c641a38b8e816f171c60180b7037a033a01fc929007e2442074c09511a900c6288803081cf23845cc891a81c701141db8c790aca03ec5cb40e183fa003a06fc4e312cd036e61384e316a50366333826716522d5a06ac5151665019e0748c708063333c03380310089033e11f8b60819b092402340c587ea142426a40c38b26041205fc24f008d00161ae8004817b18dc34c40bb834e2da205bc5a10d7217c202dc05b09de1ac2005c00b0e0604b2059c11b19a902c623284f71789005e2ce80170aae2c72052c00112d5026e18c809a81430f942bc409f8c4604cc3e5809b96321b245e385690cf1025e334851680530d6c014404d8cda0132047c33d0321012e320804a800f18fc003408d8c9a0fa200ec6290039022e35b8c1680b713bc19a8141061e185402d87c6810f042c36c403984ce00e4610407b8b5a0a32037c64b032d016e2bf869280b307f417c40478b262eb201fc001007d01163288058807f011403d8351007e2e445eb80bb12ca258c4b084f9030a2572022c03f06a218f45b585c1129d007e277801e80230f2c008403f80021fb458c8c111162011c2d6804500560fb401f85fd0c4a1fc44b0893f015e23541f2806e807f18f402d87ef0f2a011402386d50b5a006434a86bb0076152c2f5865d059600fa022c0450c4a189c47b40458fde1e54072854b0e6a0d44133863d05a60abc02385ad0e56016c34a862f16620304013852d034e0e1c35d80830002152c0de804511f2070c4604083862a0a1a03dc04700b6321a023c07b0632011a03dc00112d101e62e58cbc80e704241b74071807634c4697406f8cd6170c0fe857880db18c434740678a22358a032c795023d015602a84fb02b9018e2d6833880c30b4c158405b80b60004189863d04ce008c46b80478c7a188c023405f8a9a1eea02dc05b0c4e0c4c133863d0046000419d88c080b7016c19d805d800223da02dc3130c7a0d44133813d023e1e5439a872b00020b3c57f82890cbe0ac406183cb091a043202cc3b7095101562e084fb0d41014e26b84d90c26310a025c5c109fa1a82023c26706a2054a022c5c70a89010e6048b8e808314241fa8d831125005e2e38016807f06e40cf403d8b5631fa01cc1c30e821cd4157403787c6175c635842a8067))) (q (q (ReplayFast.packedGroup 6 0x13d444c84fb12ae010c01d891b04ce118c1a3866b03fa070c00387bd1b02036438e83750469001e0158043000624dc27a8017132a226427d89570076246c0e18007075207f42dd834700a2264c310803d12922cc41f286bb16d6011c2e587f107e62d3c034843e800f005c4ca80070f461fbc04a403b88c600344b980511326000c49b866b10c2217432a88e10076261c28f804f009a2414132862d16521bda027c00d12e6005c4ca80511326184c236803d12920f94023c9490b86000c49b81fd068e2dac0b887ed0b362c6445d86f71b422412021c017132a13ec4ab889909ea00344b9886110ba18fc3218987123600ee1db85650b9e00c461b803387ee024c21f402b80561b344b3879d1292005c4ca80511326286c4828033000624dc1a380790fda2c643e088e080532414132862d0279003600b899500a2264c01586cd000624dc232864109f200a445d8347067a259c3ce89490066286c01e89050c420032014c003126e005c4ca834709f21904028899300f21fb458c8b07120a286c4b380c71291005e02889930b4a2384028899300521adc4c6803b12ae005c45d8003126e00ac3b28249009e25242c980470886010c3d88a0f16320e5437b83cd1209013e00b88bb00a2019a01dc89911c2000c49b80d3123601444c980290d6e263405d803b009e174400b88bb0cda19ac430885d03fa092403189490b2601dc4c3864b1b761d0c37b8db31209018e028899300521adc4c68003126e034c48d8267009e00cc65082cd021900ee02889930052013c2e886b7131a000c49b85770ace0f842b683e51292238412480331132034c28a891b18421d0c5a7879b14122dd42ed4033800624dc18a810c8053005c45d80511326018c482803312ae00ec4b98899000624dc046855b0a2623841ae898d18ea0c540fe85c50492246c0148986807701444c9802b0d9a02c426f807a8067000c49b8017117601444c98063120a099401d866b0dd625cc232804f1132034c28a80d5123631d431a82cd130e36044704017800624dc01d80170ace15b42b883e507ce255c05386eb12ce25cc2318ddd0065029e4ab804f000624dc028899310be216c35b898d0066093c18b81f9182203443a18b270e321e6c3a68d5304322df42ed837d015207741e4844905a21db200bc003126e0c5c01d8051132602cc00b86b7018626343a180a701e21b72053c595000602dc49b40179132000c49b81f9041e19ac00b898d0b2a093c05385790e86304448d835d11c209641a28a82814f01444c9802b0d9a147c304898718be31d426f81c4802f000c49b831703f201444c980a70fa6147c2b1891b130e304431786d1002d030e3cd8719000624dc18b81f90d6e26342ca8d5316fa069c2a58b68814f01444c986b70006029c49b40b38ad600ec0288993000624dc05d898d0d6e2264053c55b0fa625cc48d84651bb900ee0288993014e02cc35b898d12ce25242c983e50bfa01444c9802b0eca1b34001893709c218b43ce890509ea02ec05b88bb079a00ec17f83d9080a378422089570ba2035a05bc66b03f20c5c05b40bb8b72238205bc7a719321c542a580bb1aa502ce00c89050c5a259a053c0511326259c316810c80a3037c02840898cd619e43f187db0d860382028c899003a000c49b83190cea040c33d80890fb625cc593851300a10226232808880a3193402888e106ba308448d408980561b3400189370162255c02780d31a0a246a017c899005e255a011c3150045010e2708966805b00b4283886110ba0e3c09b894912ce165c314867f0fb62c9c02189050c6609cc07b864d0039010e001893701e23324470401d90c2217404485970b32252445d801d143a241200ec003126e02242b48561132a0c641a380430b2e252400e898d0cea0994315813d05f218d431f8743130e2d3c2ab80b711c102260018937063226540018937068e26540598995000624dc07c8070803b265400189370b2216d400e88bb03f20c7c1a380718e7a01c43008b7a80e32dac2fd873c803b26542c88003126e0074482831d0c56022200ec99500e2246c2da859110c209bc00e87e30f3616a401d854b1bf21762044cb5111c101c60018937063201c200ec86110ba28744b3801d129101c600189370b6a190c1a88b6b0fda1b244f789051632022445d8591066e1fc43cd8b5703ea01c2044c31f078900ae01589930fca02244c68591000624dc18c81030cf100ae05380890d76000c49b802b03f222ec19e8b308057029c4ca802b0e8a000c49b834705f20c5418b890500c622ea053c745000624dc05389050dee2382053c089131a1ee43908003126e029c48d834311c207f42dc8249046a06f40e189871436192c2e685431292152c06140a7811226343dc8a1b129222640698957008e0924470402b811226343a28003126e18041328905014e0bc417980ff1326322c45d802b1436259c4be89490e3e238207fc003126e0c64053c003126e03c43008089131a1f94073899301fe029c2ca8593117603060608948814f02244c68003126e1ee43aa872110be216c470826704ca16e4124810507160e041be8cf9046a0f240eb80a7021e0b7a073c5910cf10226089899301ce168c3f98003126e022418a8905003200ac35b897d132a0d1c03c8b9109f213ec4c38973030a255a044c1131326) (ReplayFast.packedGroup 6 0xdc49480050006000419d804905b2010a002c0030002034c4a780af12d20014311850d12c200cc0484037866a04d435e8ce68057000c00080d3129e174c03e896107ce19a4327835d175224a403d84f50056257423280570b9a2f6435e810109be13c4058803700ed015e001863b0ba616dc00080af12c6147c2a6805f00fe1e8447b82e700ae07e4458407b80fa2584069894f06ba02bc00281a9020202444b184f103fa025c03d407d8a1a321c00240619222099c001863d012a36ac1a188b10b5a018450d8091011216e40fe824912c61cdc32585cd037206f42a48387086d018604a8049008709ec46a4035812a000c00085d3006a0cd404082bd00920b94458829b037500d62e980608057000c05184f50a26141c28880930002253c4b083e7000225ac177803f0caa122c01587ed0f12027402188f70c66013419d803508be3132021c02b0fde1e543f887670b8218dc16c808d00fa010a051c09300021444289896b015e25a44a78637019d024e28885070a2613d404985fd0bf60004335896b015e253c4b085c107ce1ea2049c00103fa2352021c0930cba0f2c021407d814602b42164061866a01f2008c31903fa2f1c593874d0e821e5439a8267068a01c4311809f000203940308247048a0042052c4df17cd011e1e5804681430d2c1a688c4811b0c54046409b8692041a032c31500c9018631e80608087044402140998b3e357204ac00300020b4c48840938c6e33dc32f40918006000446a406d80da32e2046c63705b209941a3800917e101be29883b900dd01b60a1806c8113153416983491b1e1804659407185a60d241be4069828601a403840838686188c04140858e860162041c267013e1e5c04d848d0e66017203fc6271a9100de01b878c800f19240e18349179e001a03dc8d5127e03344a740378b2600da020c54d0081019631b834704ca01945814079807201e449480af003a25aa03cc03912d1007600e88d480b30d1402c40778006000449f40758c462e3a006c59f0019007e286801e80d7144c5d7402d800600fc01640418b22188c0204067807202bc4b0894f1bde258a030c2d50562042432f40458c6609c419789f4807b13bc00d4033868a0c64044402f8ca6173c2a9803d076e333c0e58033005e186c03383f718f210fc05a806b15e6169c1ee402f999e00f40f381cb076e194c2e7855300ea128402280fb02320184017843e806703f40198067095100ee33480a0805f00bc01d4075805e038a02dc02f00b501ce017808480e300bc5c5406d805e1faa034c02f1711019e0178c3680c700bc5dd4061805e2e5a01fc001007d017631e8060802f0d3c00b4031864a00c200fc35b003d015e2d48db6801f19a400740438f02010a029c6230c5623ea01bc5b70f361d9c221803680a3099437b82b9010500be017885c803b0d4c0fe801c809f025431b80028097070c011404980ba000a023c0cb00e5010e2598001096901062ec8b7101cd00f62e783b717fd00b60528002804b00b4012403b87b62faa01cc001000500c62cc86f4805f000441f402d809230cc1ab8bab03ca02e4176402598660d5c5d581e50caa09dc61580fd017204d402b837b062200940c9820b0132060a015c5c10179009607e851106ae318c012820b1a9a30dc022402983ee16641a685c30cce13941f2867d0fc61f6c2bc8afb0c0605f2013c1f71799008e321834b181d007e0a186f10c321874075401d8b8601c200ac5ad06660814677869280270c9c2fc400d8aae009a003c6450121000e44c80131326001c4be8003126e00344b9831900590036009899312ce18a4230800d0026264c00e800712fa000c49b86bd0f2e17241e7891a8027001c4be84ef0026241419d810080270054003897d09de007c0118013129200340018937160e0c6c3a18bd10e321e6c3fa8029132a1adc4c68003126e07e4003897d07de16ac277824f1aa608640d3807516d2106c2a585dc8053001c4be802901b5008e0098949000e25f40068003126e008c45d8b070b2a2f444c687f50d6e265403c802989ea0e3c44c40238182004e003897d09de0054009859b003f045445d4015800603c449b4013802622ec0038c9f12f9004e1fe800712fa13bc0068003126e07e4583831b0e861c643cd862f0b4a004c4ca86b7131a02fc6a98957034e03145b48da30a65004e003897d000624dc03f802e801b226400680130206264a009c00d0c42001c4be8137000624dc2778c8d0d1630f400f80130d1e22ec2c7859f129214344ab831303f226341f18d4313290036003897d001a241400a899309de0cec036401f89de014a00ac01d000e25f409b8003126e143429f804118ea246c4ab88e1130e099c2e286470386007c00a8972803f000c49b866b07560a3c2308966801b001c4be8003126e0c5400689950a1a14fc07a8c75123623844c382cd002f191c01c400d800e25f409b8003126e1a541a3801d132613bc00f807b002625cc45d8957160e2c6c025400792ce005c4ca802b000624dc1a380511326118c021800706260cec01440078056010c00b899509f6255c44c84f5001a25cc02889930cda000c49b886110ba00ec48d8267000e261c32880ed076e173c018857f0b161524309861d08de33ac0cd810b054623840118904800f238400b89950b76147c00189370056)) (q (ReplayFast.packedGroup 5 0xc8c32185f880170004494888d000a04d447b800911aa170c057883d10820604488864306aa1a843f887ef0fda1cd43c4800f1162023c00a893f09be0f940118be709960704304846708d200ec0ff800a801f235400288f70042000a002c009111a23542e18001125202bc421863304e204d419680b901de30a4050891103ea22c432186cb0d42070c3f887ed12c61c645a7878900e6009c4ae801112c21194007801712d2286c0028044802f090401483251bb10046004888d000224a405c80a111aa170c48886430d421fb43648c2911620cb409a884300b6018c4b484df0cf9003e000892904e218cc446813510860cb446a80b91222190c0048c2911621b2c0e1896300e6257405085c30d421fb43c487f101de07d405780b1001e137c2fe804501e625a2004c4f5001a258427c84fb12ba253c446800112520094488813511aa170c5cc87f10fde2d3c39a800712d20cd42a780dd12c6012c04d88f7183222c2003c8d5111a0004494802512222e643f686c906aa04d42e180af001230644588325000d00260578008801b223446a85c3000224a4057884300b601b4034896912220284189832d0c86014c5c7400991ee014c11d4007800618dc03a4005814a24fa000c00500020bbc0164001911a0014488800712ca20f442080030012122c46a8011000225a2004c95d000a24440038965000601840418968800b001c4b2888d000a25ac00386bb001a25a42d28008800f001c00b896b0b92007418c801b11aa07f400c401d8c46000a00dc003015e1bd43ed8b270fc21e5439a86231222099c041809f0686039402e8047194500660158961079e223200bc007015e0c6400e400d8d2a0bbc33a831900f1001e4b4800711ee18cc006896b06760262006c003000e23dc2cf82ef007e18dc46a804f0fe21fb43c4800d007a2582006c8d503fa170c1a3800711ee02bc0068a1b003624fc26f803b07ca01545f3851f1836253c27a8963005e2572006c45f08ca013432a895c8013001c00c88f6800f001c4b5826510820c541a380030c4e0b6431b8065011a04f400487270e9a1f2451c828906fa197406481d901560f2c0434007911a001c13280af12d20c7465b87db164e016446a4007862a000c00082d912ca172435b82211222001c4a7851518ea235400b8962800f1adc2e48221122201ac4ae82d90c4e099446a800700a2258c0d3800c805700cc4a780af00562352019c319006e1f6c57d8b27178e00cc44689110c0e034c074896a806f02bc33c4033978e0be44468911068e034c4b5402b863207f401985fd0c02003c0424001800a000c0008060800b000c00085d30056) (ReplayFast.packedGroup 3 0x720004494800512d6000c446835b066a0604045803512c9000e0008929000a25ac00188b1057a2232001c969000a25ac46a8241064a001c4b285b900061af401880410fc6258c2e6864b05822f62003c00512d600044948969064a000c46a824100621f9c367807112220d642e4864f015e07dc3f18719042e069c332859d111a007c12f825b00ce155c037400591aa000449480af1086170c4468009000a23dc003896100b600344b4850700a6003c4ae88b10c82004a003c00b12d2003c458800500a623542e1834d01e6001c4af400f800a014c0008929111a23dc00488d50b8602bc1028ca91222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26992 : (runProg 6 (evenMask 217) (s26992,get4 s26992 0) p26992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h48 h64 h78 h87 h96 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4161 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1043 53),(R Z6991 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z1937,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z262 78),(R Z4948 u15 15),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1282,Z7656,Z1282,Z1282⟩,Z2154,Z3196⟩,⟨⟨Z541,(R (R Z5398 u48 48) u112 112),Z541,Z541⟩,Z1473,(R (R Z2426 u15 15) u48 48),Z3445⟩,⟨⟨Z751,(R (R Z5822 u48 48) u112 112),Z751,Z751⟩,(R (R u32 Z1630 32) u64 64),(R u117 Z2741 117),Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4343 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,Z7118,Z1114,Z1114⟩,Z1977,Z2946⟩,⟨⟨(R u4 Z335 4),(R Z5058 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,(R Z7696 u64 64),Z1335,Z1335⟩,Z2236,Z3237⟩,⟨⟨(R u68 Z590 68),(R (R Z5525 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u32 Z1511 32),(R u57 (R u53 Z2524 53) 57),Z3542⟩,⟨⟨(R u65 Z849 65),(R Z6348 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u114 Z1741 114),(R u117 Z2782 117),Z3786⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1184 32),Z7357,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2030,(R u57 Z3011 57)⟩,⟨⟨Z387,(R (R Z5198 u87 87) u106 106),Z387,Z387⟩,⟨Z1387,Z7750,Z1387,Z1387⟩,Z2302,Z3319⟩,⟨⟨(R u78 Z635 78),(R (R Z5673 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,Z1553,(R Z2660 u113 113),Z3593⟩,⟨⟨Z928,(R Z6529 u64 64),Z928,Z928⟩,Z1817,(R u53 Z2820 53),Z3839⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,Z7578,Z1235,Z1235⟩,(R u57 Z2086 57),Z3076⟩,⟨⟨(R Z461 u14 14),(R (R (R (R Z5295 u48 48) u87 87) u112 112) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1422,(R Z7793 u64 64),Z1422,Z1422⟩,Z2353,Z3375⟩,⟨⟨(R u78 Z697 78),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,(R (R Z1601 u87 87) u96 96),(R u53 Z2721 53),Z3674⟩,⟨⟨(R u68 Z999 68),Z6830,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1871,Z2891,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R Z7015 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1948,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z274 78),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1311,Z7678,Z1311,Z1311⟩,Z2161,Z3200⟩,⟨⟨(R u4 Z555 4),(R (R Z5402 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1495,Z2441,Z3471⟩,⟨⟨Z756,(R (R Z5845 u48 48) u112 112),Z756,Z756⟩,(R u65 Z1692 65),(R u117 Z2749 117),Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4395 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R Z7144 u64 64),Z1124,Z1124⟩,Z1995,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z5108 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,Z7718,Z1339,Z1339⟩,Z2241,Z3245⟩,⟨⟨Z618,(R (R (R Z5544 u48 48) u106 106) u112 112),Z618,Z618⟩,(R Z1525 u14 14),(R u114 Z2602 114),Z3564⟩,⟨⟨(R Z887 u50 50),Z6469,(R Z887 u50 50),(R Z887 u50 50)⟩,Z1765,(R u117 (R u114 Z2786 114) 117),Z3803⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4595 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1191 32),Z7423,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2052 u48 48),(R u57 Z3015 57)⟩,⟨⟨(R u1 Z396 1),(R Z5220 u87 87),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,Z7759,Z1393,Z1393⟩,Z2318,Z3331⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u32 Z1558 32),(R Z2665 u113 113),Z3601⟩,⟨⟨Z952,Z6549,Z952,Z952⟩,(R u4 Z1837 4),(R u117 Z2834 117),Z3858⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4668 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),Z7634,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u57 Z2102 57),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z478 78),Z5325,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1444 u124 124),(R Z7845 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R (R Z2372 u14 14) u48 48),Z3384⟩,⟨⟨(R u78 Z701 78),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,(R u32 Z1607 32),(R u53 Z2725 53),Z3689⟩,⟨⟨(R u68 Z1008 68),Z6851,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u53 Z1888 53),Z2902,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4275 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1084,Z7041,Z1084,Z1084⟩,Z1961,(R u121 Z2930 121)⟩,⟨⟨(R Z303 u15 15),(R (R (R Z5029 u15 15) u48 48) u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1319,Z7688,Z1319,Z1319⟩,Z2212,Z3208⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5466 u48 48) u106 106) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1499,Z2445,Z3498⟩,⟨⟨(R u78 Z785 78),(R (R Z5849 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,(R u65 Z1703 65),(R u53 Z2755 53),Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4487 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,Z7233,Z1128,Z1128⟩,Z2012,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5150 u48 48) u106 106) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1364,Z7727,Z1364,Z1364⟩,Z2258,Z3259⟩,⟨⟨(R u78 Z626 78),Z5564,(R u78 Z626 78),(R u78 Z626 78)⟩,(R u78 Z1534 78),(R u114 (R Z2609 u113 113) 114),Z3572⟩,⟨⟨(R u114 Z897 114),Z6493,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1799,Z2806,Z3827⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4623 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1202 32),Z7439,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2068,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1400 32),(R Z7767 u64 64),(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2322,Z3341⟩,⟨⟨(R u78 Z686 78),(R (R Z5718 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1566,Z2675,Z3616⟩,⟨⟨Z967,(R Z6597 u64 64),Z967,Z967⟩,(R u68 Z1853 68),(R u117 Z2846 117),Z3862⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4672 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z7640,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2126 121),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z515 u15 15),Z5335,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1448,(R u78 Z2394 78),Z3413⟩,⟨⟨Z735,(R (R Z5798 u48 48) u112 112),Z735,Z735⟩,(R u32 Z1612 32),(R u53 Z2731 53),Z3708⟩,⟨⟨(R u68 Z1015 68),(R Z6916 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u117 Z1907 117),Z2907,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4288 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z7109,Z1100,Z1100⟩,Z1973,(R u121 Z2938 121)⟩,⟨⟨(R Z330 u87 87),(R (R (R (R Z5039 u15 15) u48 48) u112 112) u124 124),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1328,Z7692,Z1328,Z1328⟩,Z2224,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z5490 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u32 Z1504 32),(R Z2450 u112 112),Z3531⟩,⟨⟨(R u1 Z825 1),Z5985,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1723,(R u53 Z2762 53),Z3754⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4527 u48 48) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1153,Z7338,Z1153,Z1153⟩,Z2026,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z5174 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1375,Z7736,Z1375,Z1375⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z631 78),(R (R Z5570 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1544,Z2635,Z3579⟩,⟨⟨(R u114 Z908 114),Z6513,(R u114 Z908 114),(R u114 Z908 114)⟩,Z1813,(R u53 Z2810 53),Z3831⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4660 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z7460 u64 64),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R Z2080 u112 112),Z3072⟩,⟨⟨Z436,(R (R (R Z5278 u48 48) u87 87) u112 112),Z436,Z436⟩,⟨(R u32 Z1407 32),(R Z7786 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2345,Z3355⟩,⟨⟨(R u78 Z691 78),(R (R Z5736 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,Z1592,(R u114 Z2696 114),Z3620⟩,⟨⟨(R u4 Z982 4),(R Z6697 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u68 Z1860 68),(R Z2881 u64 64),Z3868⟩⟩,⟨⟨⟨Z244,(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),Z244,Z244⟩,⟨(R u121 Z1276 121),Z7647,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2140,(R Z3180 u64 64)⟩,⟨⟨Z532,(R Z5377 u106 106),Z532,Z532⟩,Z1469,Z2413,Z3424⟩,⟨⟨Z741,(R (R Z5818 u48 48) u112 112),Z741,Z741⟩,(R u32 Z1620 32),(R u53 Z2736 53),Z3716⟩,⟨⟨(R u53 Z1032 53),Z6971,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u117 Z1914 117),Z2911,(R (R (R Z4093 u15 15) u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4163 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1056 117),(R Z7000 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1939,(R u57 Z2920 57)⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4959 u15 15) u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1288,(R Z7659 u64 64),Z1288,Z1288⟩,Z2157,Z3197⟩,⟨⟨Z543,(R (R Z5399 u48 48) u112 112),Z543,Z543⟩,Z1475,Z2438,Z3446⟩,⟨⟨Z752,(R Z5836 u124 124),Z752,Z752⟩,(R (R u32 Z1631 32) u64 64),(R u117 Z2743 117),Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4344 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,Z7123,Z1116,Z1116⟩,Z1982,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,Z7700,Z1336,Z1336⟩,Z2237,Z3242⟩,⟨⟨(R u68 Z592 68),Z5527,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u32 Z1513 32),(R u57 (R u53 Z2525 53) 57),Z3559⟩,⟨⟨(R u65 Z851 65),Z6449,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u114 Z1744 114),(R u117 Z2783 117),Z3787⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1186,(R Z7361 u64 64),Z1186,Z1186⟩,Z2033,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R Z7753 u64 64),Z1389,Z1389⟩,Z2308,Z3321⟩,⟨⟨Z641,(R (R Z5680 u48 48) u112 112),Z641,Z641⟩,(R u32 Z1554 32),(R Z2661 u113 113),Z3594⟩,⟨⟨Z935,(R Z6531 u64 64),Z935,Z935⟩,(R u4 Z1828 4),(R u53 Z2821 53),Z3840⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4665 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),Z7579,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2089 57),(R Z3078 u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5296 u48 48) u87 87) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1423,(R Z7795 u64 64),Z1423,Z1423⟩,Z2354,Z3376⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,(R Z1602 u96 96),(R u53 Z2722 53),Z3675⟩,⟨⟨(R u68 Z1002 68),Z6834,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u53 Z1874 53),Z2892,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4227 u48 48) u87 87) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R Z7021 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1949,(R u57 Z2927 57)⟩,⟨⟨Z277,(R Z5007 u15 15),Z277,Z277⟩,⟨Z1312,(R Z7681 u64 64),Z1312,Z1312⟩,Z2189,Z3205⟩,⟨⟨(R u4 Z557 4),(R (R Z5424 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1496,Z2442,Z3472⟩,⟨⟨Z757,(R (R Z5846 u48 48) u112 112),Z757,Z757⟩,(R u65 Z1694 65),(R u117 Z2751 117),Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4396 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z7166 u64 64),Z1125,Z1125⟩,Z1998,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z5131 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1340,(R Z7722 u64 64),Z1340,Z1340⟩,Z2242,Z3246⟩,⟨⟨Z619,(R (R Z5552 u48 48) u112 112),Z619,Z619⟩,Z1531,(R u114 Z2606 114),Z3566⟩,⟨⟨(R Z888 u50 50),Z6473,(R Z888 u50 50),(R Z888 u50 50)⟩,Z1782,(R u117 Z2787 117),Z3806⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4596 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1193 32),Z7429,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2053,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z398 1),(R Z5223 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R Z7762 u64 64),Z1394,Z1394⟩,Z2319,Z3335⟩,⟨⟨(R u78 Z682 78),(R (R Z5691 u48 48) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,(R u32 Z1560 32),Z2666,Z3613⟩,⟨⟨Z958,Z6553,Z958,Z958⟩,(R u4 Z1838 4),(R u117 Z2835 117),Z3859⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4669 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1254 57),Z7636,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 Z2121 121),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z490 u106 106),Z5328,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7847 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2382,Z3385⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,(R u32 Z1608 32),(R u53 Z2726 53),Z3690⟩,⟨⟨(R u68 Z1010 68),(R Z6855 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u117 Z1900 117),Z2903,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4285 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z7056,Z1088,Z1088⟩,Z1963,(R u121 Z2933 121)⟩,⟨⟨Z322,(R Z5032 u15 15),Z322,Z322⟩,⟨Z1325,Z7689,Z1325,Z1325⟩,Z2216,Z3209⟩,⟨⟨(R u68 Z574 68),(R (R Z5474 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1500,Z2446,Z3505⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,(R Z1706 u113 113),(R u53 Z2756 53),Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4488 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z7256 u64 64),Z1135,Z1135⟩,Z2014,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z5158 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1366,(R Z7729 u64 64),Z1366,Z1366⟩,(R Z2264 u48 48),Z3260⟩,⟨⟨(R u78 Z627 78),(R (R Z5567 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,Z1535,(R u114 (R Z2611 u113 113) 114),Z3574⟩,⟨⟨(R u114 Z899 114),Z6495,(R u114 Z899 114),(R u114 Z899 114)⟩,Z1802,(R u53 Z2807 53),Z3828⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4624 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1221,(R Z7443 u64 64),Z1221,Z1221⟩,Z2072,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1401 32),(R Z7775 u64 64),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2334,Z3351⟩,⟨⟨(R u78 Z687 78),(R (R Z5725 u48 48) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,Z1568,Z2683,Z3617⟩,⟨⟨(R Z968 u87 87),(R Z6600 u64 64),(R Z968 u87 87),(R Z968 u87 87)⟩,(R u68 Z1854 68),Z2859,Z3863⟩⟩,⟨⟨⟨Z225,(R Z4727 u124 124),Z225,Z225⟩,⟨(R u121 Z1270 121),(R Z7642 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2128 121),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z518 u15 15),(R (R Z5356 u48 48) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,Z1453,(R (R Z2395 u106 106) u112 112),Z3417⟩,⟨⟨Z737,(R (R (R Z5799 u48 48) u112 112) u124 124),Z737,Z737⟩,(R u32 Z1614 32),(R u53 Z2732 53),Z3710⟩,⟨⟨(R u68 Z1016 68),(R Z6945 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u117 Z1909 117),Z2908,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4303 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1102,Z7110,Z1102,Z1102⟩,Z1974,(R u121 Z2940 121)⟩,⟨⟨(R Z332 u87 87),(R (R (R Z5040 u15 15) u48 48) u112 112),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1330,Z7693,Z1330,Z1330⟩,Z2226,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5491 u48 48) u112 112) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1505,(R Z2451 u112 112),Z3536⟩,⟨⟨(R u65 Z840 65),(R Z6100 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1735 u50 50),(R u53 Z2763 53),Z3756⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4528 u48 48) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1154,Z7343,Z1154,Z1154⟩,Z2027,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1379,Z7737,Z1379,Z1379⟩,(R (R Z2292 u106 106) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z632 78),(R (R Z5571 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u78 Z1545 78),Z2639,Z3585⟩,⟨⟨Z911,Z6515,Z911,Z911⟩,Z1814,(R u53 Z2817 53),Z3833⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z7482 u64 64),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R Z2081 u112 112),(R Z3073 u64 64)⟩,⟨⟨Z440,(R (R (R Z5285 u48 48) u87 87) u112 112),Z440,Z440⟩,⟨(R u32 Z1412 32),Z7787,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2346,Z3357⟩,⟨⟨(R u78 Z694 78),(R (R Z5737 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,Z1595,(R u114 Z2704 114),Z3633⟩,⟨⟨(R u4 Z984 4),Z6818,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u68 Z1862 68),(R Z2883 u64 64),Z3873⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4933 u15 15) u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1277 121),(R Z7651 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2143,(R Z3181 u64 64)⟩,⟨⟨Z535,(R (R Z5379 u106 106) u124 124),Z535,Z535⟩,Z1470,Z2415,Z3425⟩,⟨⟨Z746,(R (R Z5819 u48 48) u112 112),Z746,Z746⟩,(R u32 Z1623 32),(R u117 Z2737 117),Z3719⟩,⟨⟨(R u53 Z1036 53),(R Z6981 u64 64),(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u117 Z1917 117),(R u57 Z2914 57),(R (R (R Z4094 u15 15) u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4164 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),Z7004,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1945,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1302,Z7662,Z1302,Z1302⟩,Z2159,Z3198⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1476,Z2439,Z3469⟩,⟨⟨Z753,(R (R Z5843 u48 48) u112 112),Z753,Z753⟩,(R (R u32 Z1632 32) u64 64),(R u117 Z2744 117),Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4393 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R Z7127 u64 64),Z1119,Z1119⟩,Z1984,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z5081 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,Z7701,Z1337,Z1337⟩,Z2238,Z3243⟩,⟨⟨Z595,Z5528,Z595,Z595⟩,(R u32 Z1515 32),(R u114 Z2600 114),Z3560⟩,⟨⟨(R Z859 u113 113),Z6453,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u114 Z1750 114),(R u117 (R u114 Z2784 114) 117),Z3789⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4579 u106 106) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1187 32),(R Z7369 u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2046,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z5212 u87 87) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z7754,Z1390,Z1390⟩,Z2310,Z3323⟩,⟨⟨Z645,(R (R Z5688 u48 48) u112 112),Z645,Z645⟩,(R u32 Z1555 32),(R Z2662 u113 113),Z3595⟩,⟨⟨Z940,(R Z6532 u64 64),Z940,Z940⟩,(R u4 Z1833 4),(R u53 Z2822 53),Z3841⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4666 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),Z7593,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2095 57),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z467 78),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7814 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2356,Z3380⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,(R (R Z1603 u87 87) u96 96),(R u53 Z2723 53),Z3677⟩,⟨⟨(R u68 Z1004 68),(R Z6838 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u53 Z1879 53),Z2895,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u87 87),(R Z7030 u64 64),(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z1951,(R u57 Z2928 57)⟩,⟨⟨Z281,(R (R (R (R Z5014 u15 15) u48 48) u106 106) u112 112),Z281,Z281⟩,⟨Z1313,(R Z7684 u64 64),Z1313,Z1313⟩,Z2193,Z3206⟩,⟨⟨(R u4 Z561 4),(R (R Z5447 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1497,Z2443,Z3488⟩,⟨⟨Z758,(R (R (R Z5847 u48 48) u112 112) u124 124),Z758,Z758⟩,(R u65 Z1698 65),(R u117 (R Z2752 u113 113) 117),Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4485 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R Z7171 u64 64),Z1126,Z1126⟩,Z2001,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z352 4),Z5137,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1341,Z7723,Z1341,Z1341⟩,Z2245,Z3247⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5559 u48 48) u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u78 Z1532 78),(R u114 (R Z2607 u113 113) 114),Z3568⟩,⟨⟨Z892,(R Z6489 u64 64),Z892,Z892⟩,Z1787,(R u117 Z2788 117),Z3823⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4621 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1196 32),Z7434,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R Z2054 u48 48),(R u121 Z3037 121)⟩,⟨⟨(R u1 Z401 1),(R Z5227 u87 87),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1395 32),Z7764,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2320,Z3337⟩,⟨⟨(R u78 Z684 78),(R (R Z5692 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u32 Z1562 32),Z2671,Z3614⟩,⟨⟨(R Z964 u87 87),Z6577,(R Z964 u87 87),(R Z964 u87 87)⟩,(R u68 Z1848 68),(R u117 Z2843 117),Z3860⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4670 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1256,Z7638,Z1256,Z1256⟩,(R u121 Z2123 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z493,Z5332,Z493,Z493⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7852 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u78 Z2383 78),Z3386⟩,⟨⟨(R u78 Z703 78),(R (R Z5789 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,(R u32 Z1609 32),(R u53 Z2728 53),Z3691⟩,⟨⟨(R u68 Z1012 68),(R Z6877 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u117 Z1903 117),Z2905,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4286 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,Z7070,Z1097,Z1097⟩,Z1971,(R u121 Z2934 121)⟩,⟨⟨(R Z328 u87 87),(R (R (R Z5037 u15 15) u48 48) u112 112),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1326,Z7690,Z1326,Z1326⟩,Z2220,Z3211⟩,⟨⟨(R u68 Z577 68),(R (R Z5481 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u32 Z1501 32),Z2447,Z3527⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5851 u48 48) u112 112) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1712,(R u53 Z2757 53),Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4525 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R Z7286 u64 64),Z1151,Z1151⟩,Z2024,Z2999⟩,⟨⟨(R u68 Z367 68),(R (R Z5165 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1372,(R Z7731 u64 64),Z1372,Z1372⟩,(R Z2267 u48 48),Z3263⟩,⟨⟨(R u78 Z628 78),(R (R Z5568 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u78 Z1536 78),Z2623,Z3575⟩,⟨⟨(R u114 Z903 114),Z6497,(R u114 Z903 114),(R u114 Z903 114)⟩,Z1805,(R u53 Z2808 53),Z3829⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4656 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1224,Z7449,Z1224,Z1224⟩,(R Z2077 u112 112),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1404,Z7777,Z1404,Z1404⟩,Z2342,Z3352⟩,⟨⟨(R u78 Z688 78),(R (R Z5734 u48 48) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,Z1571,Z2684,Z3618⟩,⟨⟨(R u4 Z976 4),(R Z6685 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u68 Z1857 68),Z2878,Z3864⟩⟩,⟨⟨⟨Z228,(R (R (R Z4914 u15 15) u48 48) u112 112),Z228,Z228⟩,⟨(R u121 Z1271 121),Z7643,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2131 u106 106),Z3158⟩,⟨⟨Z526,(R (R Z5366 u48 48) u112 112),Z526,Z526⟩,Z1459,Z2401,Z3420⟩,⟨⟨Z738,(R (R Z5800 u48 48) u112 112),Z738,Z738⟩,(R u32 Z1617 32),(R u53 Z2734 53),Z3712⟩,⟨⟨Z1023,(R Z6958 u64 64),Z1023,Z1023⟩,(R u117 Z1911 117),Z2909,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4341 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,Z7112,Z1103,Z1103⟩,Z1975,(R u121 Z2944 121)⟩,⟨⟨(R Z333 u87 87),(R (R (R Z5041 u15 15) u48 48) u112 112),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1333,Z7694,Z1333,Z1333⟩,Z2230,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z5492 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1507,(R Z2452 u112 112),Z3538⟩,⟨⟨(R u65 Z843 65),Z6249,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1736 u50 50),(R u117 (R u114 Z2780 114) 117),Z3763⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,Z7348,Z1155,Z1155⟩,Z2028,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5176 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1381,(R Z7740 u64 64),Z1381,Z1381⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z633 78),(R (R Z5656 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u78 Z1546 78),Z2649,Z3589⟩,⟨⟨Z917,Z6517,Z917,Z917⟩,Z1815,(R u53 Z2818 53),Z3835⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z7485 u64 64),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R Z2082 u112 112),(R Z3074 u64 64)⟩,⟨⟨Z450,(R (R (R Z5293 u48 48) u87 87) u112 112),Z450,Z450⟩,⟨(R u32 Z1413 32),(R Z7790 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2347,Z3372⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,Z1598,(R u114 Z2705 114),Z3637⟩,⟨⟨(R u4 Z986 4),Z6824,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u68 Z1863 68),(R Z2885 u64 64),Z3874⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R (R Z4945 u15 15) u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1279 121),Z7654,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2149,(R Z3182 u64 64)⟩,⟨⟨Z538,(R (R Z5383 u48 48) u112 112),Z538,Z538⟩,Z1471,Z2418,Z3427⟩,⟨⟨Z747,(R (R (R Z5820 u48 48) u112 112) u124 124),Z747,Z747⟩,(R (R u32 Z1628 32) u64 64),(R u117 Z2739 117),Z3721⟩,⟨⟨(R u53 Z1038 53),Z6982,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1924,(R u57 Z2916 57),(R (R (R Z4095 u15 15) u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4225 u48 48) u87 87) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R Z7008 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1946,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1310,Z7673,Z1310,Z1310⟩,Z2160,Z3199⟩,⟨⟨(R u4 Z551 4),(R (R Z5401 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1487,Z2440,Z3470⟩,⟨⟨Z754,(R (R (R Z5844 u48 48) u112 112) u124 124),Z754,Z754⟩,(R u65 Z1689 65),(R u117 Z2745 117),Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4394 u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1123,(R Z7136 u64 64),Z1123,Z1123⟩,Z1986,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z5095 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,(R Z7704 u64 64),Z1338,Z1338⟩,Z2240,Z3244⟩,⟨⟨Z599,(R (R Z5535 u48 48) u112 112),Z599,Z599⟩,Z1518,(R u114 Z2601 114),Z3563⟩,⟨⟨Z864,Z6457,Z864,Z864⟩,(R Z1760 u106 106),(R u117 (R u114 Z2785 114) 117),Z3801⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4594 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1190 32),(R Z7391 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R Z2051 u48 48),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5215 u48 48) u87 87) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1391,(R Z7758 u64 64),Z1391,Z1391⟩,Z2316,Z3325⟩,⟨⟨Z651,(R (R Z5689 u48 48) u112 112),Z651,Z651⟩,(R u32 Z1557 32),(R Z2663 u113 113),Z3596⟩,⟨⟨Z941,Z6533,Z941,Z941⟩,(R u4 Z1836 4),(R u117 Z2833 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4667 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),Z7633,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2100 57),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z5320 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7816 u64 64),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2365,Z3382⟩,⟨⟨(R u78 Z700 78),(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,(R (R Z1604 u87 87) u96 96),(R u53 Z2724 53),Z3684⟩,⟨⟨(R u68 Z1006 68),(R Z6847 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u53 Z1885 53),Z2897,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4243 u87 87) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z7036 u64 64),Z1076,Z1076⟩,Z1955,(R u57 Z2929 57)⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5022 u15 15) u48 48) u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1317,(R Z7686 u64 64),Z1317,Z1317⟩,Z2210,Z3207⟩,⟨⟨(R u4 Z563 4),(R (R Z5457 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1498,Z2444,Z3489⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5848 u48 48) u112 112),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,(R u65 Z1700 65),Z2753,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4486 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,Z7227,Z1127,Z1127⟩,Z2008,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5141 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1363,(R Z7726 u64 64),Z1363,Z1363⟩,Z2256,Z3258⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5561,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,Z1533,(R u114 (R Z2608 u113 113) 114),Z3570⟩,⟨⟨Z895,(R Z6492 u64 64),Z895,Z895⟩,Z1790,(R u117 Z2789 117),Z3826⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4622 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1197 32),Z7435,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2059,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,(R Z7765 u64 64),Z1398,Z1398⟩,Z2321,Z3339⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,Z1564,Z2672,Z3615⟩,⟨⟨(R Z966 u87 87),Z6581,(R Z966 u87 87),(R Z966 u87 87)⟩,(R u68 Z1851 68),(R u117 Z2844 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4671 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1265 121),Z7639,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2125 121),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z514 u15 15),(R (R Z5333 u48 48) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,Z1447,(R u78 Z2384 78),Z3412⟩,⟨⟨(R u78 Z704 78),(R (R Z5797 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,(R u32 Z1611 32),(R u53 Z2729 53),Z3692⟩,⟨⟨(R u68 Z1013 68),(R Z6900 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u117 Z1905 117),Z2906,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4287 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z7107,Z1098,Z1098⟩,Z1972,(R u121 Z2937 121)⟩,⟨⟨Z329,(R (R (R Z5038 u15 15) u48 48) u112 112),Z329,Z329⟩,⟨Z1327,Z7691,Z1327,Z1327⟩,Z2221,Z3231⟩,⟨⟨(R u68 Z580 68),(R (R Z5489 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u32 Z1502 32),(R Z2449 u112 112),Z3530⟩,⟨⟨(R u1 Z814 1),(R (R Z5852 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1717,(R u53 Z2761 53),Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4526 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,Z7332,Z1152,Z1152⟩,Z2025,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5173 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1373,Z7735,Z1373,Z1373⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3292⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u78 Z1543 78),Z2634,Z3577⟩,⟨⟨(R u114 Z905 114),Z6505,(R u114 Z905 114),(R u114 Z905 114)⟩,Z1808,(R u53 Z2809 53),Z3830⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4658 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z7452 u64 64),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R Z2078 u112 112),Z3061⟩,⟨⟨(R u65 Z431 65),(R (R Z5275 u87 87) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1405 32),Z7782,(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2344,Z3353⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5735 u48 48) u112 112) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,Z1591,(R u114 Z2693 114),Z3619⟩,⟨⟨(R u4 Z980 4),(R Z6687 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u68 Z1859 68),(R Z2880 u64 64),Z3866⟩⟩,⟨⟨⟨Z238,(R (R Z4921 u15 15) u87 87),Z238,Z238⟩,⟨(R u121 Z1274 121),Z7646,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2137,(R Z3179 u64 64)⟩,⟨⟨Z529,(R (R (R Z5375 u48 48) u106 106) u112 112),Z529,Z529⟩,Z1464,Z2412,Z3422⟩,⟨⟨Z739,(R (R Z5801 u48 48) u112 112),Z739,Z739⟩,(R u32 Z1618 32),(R u53 Z2735 53),Z3713⟩,⟨⟨(R u53 Z1027 53),(R Z6970 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u117 Z1913 117),Z2910,(R Z3963 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4342 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,Z7113,Z1113,Z1113⟩,Z1976,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨Z334,(R Z5047 u15 15),Z334,Z334⟩,⟨Z1334,Z7695,Z1334,Z1334⟩,Z2235,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z589 68),(R (R Z5493 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1509,(R u57 (R u53 Z2518 53) 57),Z3540⟩,⟨⟨(R u65 Z845 65),Z6305,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1739,(R u117 Z2781 117),Z3784⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R Z7352 u64 64),Z1182,Z1182⟩,Z2029,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5177 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1384,(R Z7747 u64 64),Z1384,Z1384⟩,Z2295,Z3317⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,(R Z1548 u96 96),Z2659,Z3591⟩,⟨⟨Z922,Z6519,Z922,Z922⟩,Z1816,(R u53 Z2819 53),Z3837⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1234 u96 96),(R Z7487 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2083,(R Z3075 u64 64)⟩,⟨⟨Z456,(R (R (R Z5294 u48 48) u87 87) u112 112),Z456,Z456⟩,⟨Z1418,Z7791,Z1418,Z1418⟩,Z2348,Z3373⟩,⟨⟨(R u78 Z696 78),(R (R Z5758 u106 106) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,(R (R Z1600 u87 87) u96 96),(R Z2717 u124 124),Z3642⟩,⟨⟨(R u4 Z989 4),Z6829,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u68 Z1864 68),Z2890,Z3875⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4947 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1280 121),Z7655,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2151,Z3183⟩,⟨⟨Z540,(R (R Z5390 u48 48) u112 112),Z540,Z540⟩,Z1472,(R (R Z2424 u15 15) u48 48),Z3441⟩,⟨⟨Z750,(R (R Z5821 u48 48) u112 112),Z750,Z750⟩,(R (R u32 Z1629 32) u64 64),(R u117 Z2740 117),Z3725⟩,⟨⟨(R u53 Z1039 53),Z6983,(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z1935,(R u57 Z2917 57),(R (R (R Z4096 u15 15) u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26992 ok26992)
