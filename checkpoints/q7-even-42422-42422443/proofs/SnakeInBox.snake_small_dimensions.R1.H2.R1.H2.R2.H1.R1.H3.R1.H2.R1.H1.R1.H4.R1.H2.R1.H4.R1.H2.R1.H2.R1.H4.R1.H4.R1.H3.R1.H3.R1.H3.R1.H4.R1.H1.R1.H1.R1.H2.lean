import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s19156 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646433361948) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 6936696429023057936404) (lf 11611234443) (lf 11611234443)) (lf 123709085556937) (lf 8121131097)) (node (node (lf 7453250302387237781643) (lf 138553095848026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995749) (lf 8560081968405024210970) (lf 103915996995749) (lf 103915996995749)) (lf 123709622509721) (lf 3277077)) (node (node (lf 10182836929063844724740) (lf 9371954898024021098554) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16980091053) (lf 990888681219276848) (lf 16980091053) (lf 16980091053)) (lf 53332690018337) (lf 3342681)) (node (node (lf 85837127663781805736280076) (lf 8559982881516640485388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6107553867) (lf 1958091) (lf 123154362925152))) (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 8560117993903508357140) (lf 103915460010125) (lf 103915460010125)) (lf 14430134419) (lf 139104127525053)) (node (node (lf 81605370723237347941498886) (lf 8264952087519248678956) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107957927) (lf 8560226083593100328986) (lf 101717107957927) (lf 101717107957927)) (lf 9224362949183415074970) (lf 3260709)) (node (node (lf 963870386017198214) (lf 1135019264605880396) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4765294659) (lf 999902477678002236) (lf 4765294659) (lf 4765294659)) (lf 123710025179297) (lf 3359083)) (node (node (lf 88253503491431971867082756) (lf 828739301411323916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 121510062301381) (lf 16980484269) (lf 17046683676))) (node (node (node (lf 1237127) (lf 12214730806) (lf 1237127) (lf 1237127)) (node (lf 1071953480082866342) (lf 7674593214670058078230) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1761367) (lf 8523849825)) (node (node (lf 5435957261) (lf 837765196256067630) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289616048152) (lf 8560280130087163756576) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14832853197) (lf 3391803)) (node (node (lf 14563877013) (lf 1144037459111051360) (lf 14563877013) (lf 14563877013)) (node (lf 118211393167559) (lf 8560289170271767347292) (lf 118211393167559) (lf 118211393167559)) (lf 15839297700) (lf 3375485)) (node (node (lf 8486322024707362447494) (lf 5903624714399380570126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 52232104501263) (lf 62129722695761) (lf 1144013269854748700))) (node (node (node (lf 1646737) (lf 138552156323916) (lf 1646737) (lf 1646737)) (node (lf 3959873587) (lf 8560226081394077073430) (lf 3959873587) (lf 3959873587)) (lf 122609976533143) (lf 3227913)) (node (node (lf 1543675923) (lf 981883682867068980) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 8117396146029278461990) (lf 1548349) (lf 1548349)) (lf 140202833862875) (lf 3375437)) (node (node (lf 15944730714125) (lf 666609714825691148) (lf 15944730714125) (lf 15944730714125)) (lf 5973352521) (lf 62129454243881) (lf 13691314252)) (node (node (lf 15637749927) (lf 990869989521604622) (lf 15637749927) (lf 15637749927)) (lf 8781587041621250719886) (lf 1728691) (lf 1008919572671741980)))) (node (node (node (node (lf 548871) (lf 95669054717996) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 8117288049742616723476) (lf 12550758563) (lf 12550758563)) (lf 941365585509941392) (lf 66527500640313)) (node (node (lf 80999653353768227677749252) (lf 138553498501216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915996881045) (lf 8560117997202043240474) (lf 103915996881045) (lf 103915996881045)) (lf 1794139) (lf 3211543)) (node (node (lf 810731505810817156) (lf 1144016568390189114) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705591) (lf 8117504237917893689392) (lf 69823216705591) (lf 69823216705591)) (lf 53332555800657) (lf 3473755)) (node (node (lf 1297089471455658008) (lf 720652910354235404) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 14698537163) (lf 1126030764565676202) (lf 139647037456504))) (node (node (node (lf 172037) (lf 139649654702126) (lf 172037) (lf 172037)) (node (lf 8707709976289488486540) (lf 8560136008302017871892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564352197) (lf 1139548160517701820)) (node (node (lf 783705509597364358) (lf 837764096207568940) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669463) (lf 6936768493214165762080) (lf 135802102669463) (lf 135802102669463)) (lf 68725987057755) (lf 3326247)) (node (node (lf 2214797335) (lf 9298167932724164952142) (lf 2214797335) (lf 2214797335)) (node (lf 945866985711370435) (lf 7969930291925018607676) (lf 945866985711370435) (lf 945866985711370435)) (lf 123709890896033) (lf 3539307)) (node (node (lf 99517413499043) (lf 7969840193544191967244) (lf 99517413499043) (lf 99517413499043)) (lf 121509793800333) (lf 7584211023) (lf 837764092583575580))) (node (node (node (lf 335889) (lf 112162668904506) (lf 335889) (lf 335889)) (node (lf 1071952929991475342) (lf 8560081966206000955414) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 52232641372183) (lf 8389599345)) (node (node (lf 9731956877) (lf 1144009971320422446) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 6936768495413189017636) (lf 12416622761) (lf 12416622761)) (lf 139103322218701) (lf 3522875)) (node (node (lf 1269787) (lf 1144052852273938552) (lf 1269787) (lf 1269787)) (lf 7896134315035445444742) (lf 108203214782563847118798886) (lf 3473789)) (node (node (lf 3288670247) (lf 5903651735997144842254) (lf 3288670247) (lf 3288670247)) (lf 114912858300559) (lf 7583965233) (lf 1008906378532012060))) (node (node (node (lf 7379454317793767374980) (lf 123159127523406) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 720660606935629850) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 3195149)) (node (node (lf 10403094675) (lf 9372080995515052818484) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 990883183661137958) (lf 33539064438813) (lf 33539064438813)) (lf 140202699612375) (lf 3440975)) (node (node (lf 51129237069837) (lf 8559955859918876213260) (lf 51129237069837) (lf 51129237069837)) (lf 14027399367) (lf 893027) (lf 15033491552)) (node (node (lf 12416589993) (lf 6789077440436839301140) (lf 12416589993) (lf 12416589993)) (lf 1712209) (lf 8389566517) (lf 1008923970718318620)))) (node (node (node (node (lf 1138821) (lf 119858310889516) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 6789194534027151147028) (lf 59926403915789) (lf 59926403915789)) (lf 1728595) (lf 2072827)) (node (node (lf 774698310208405636) (lf 138553901154406) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846776247694688404) (lf 8117414153830718210074) (lf 846776247694688404) (lf 846776247694688404)) (lf 104576584816600607743361050) (lf 3326231)) (node (node (lf 84023517546404981246148614) (lf 8265123241897275113548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685090977) (lf 8560289146082511536176) (lf 12685090977) (lf 12685090977)) (lf 6510288977) (lf 3318163)) (node (node (lf 15100813457) (lf 8560009903114404757516) (lf 15100813457) (lf 15100813457)) (lf 1679437) (lf 7584194605) (lf 13825064988))) (node (node (node (lf 1220741) (lf 117659824472116) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 8560226080294565445652) (lf 26941189316623) (lf 26941189316623)) (lf 14832836757) (lf 140204310388959)) (node (node (lf 927837190347636870) (lf 9371954890327439704108) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1107986675685277846) (lf 7674692299359418548256) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 68725718605853) (lf 3457327)) (node (node (lf 3825410069) (lf 9371954915616207143002) (lf 3825410069) (lf 3825410069)) (node (lf 1459208065542299652) (lf 1044949469739221054) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1013431976446263456) (lf 3359091)) (node (node (lf 56628540203047) (lf 7674728317161321299980) (lf 56628540203047) (lf 56628540203047)) (lf 8707800064226900869260) (lf 7449731119) (lf 1008900880973791260))) (node (node (node (lf 598057) (lf 138550948364346) (lf 598057) (lf 598057)) (node (lf 11879702701) (lf 846759197478977558) (lf 11879702701) (lf 11879702701)) (lf 122610110881991) (lf 3195139)) (node (node (lf 10805715085) (lf 7600977391653600460852) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 8560118002699601379364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 53332690034775) (lf 3178821)) (node (node (lf 119857170497674) (lf 6124958620587021942796) (lf 119857170497674) (lf 119857170497674)) (lf 1646665) (lf 135805324288199) (lf 229383)) (node (node (lf 3825541157) (lf 7674566188674247294990) (lf 3825541157) (lf 3825541157)) (lf 122609573945487) (lf 811091) (lf 1135009369000722460))) (node (node (node (lf 9597722763) (lf 138552290541646) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 8191075029336124031002) (lf 12550824099) (lf 12550824099)) (lf 1777753) (lf 3162383)) (node (node (lf 12013723795) (lf 9298140897932261146678) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 846773491130138672) (lf 68723570810925) (lf 68723570810925)) (lf 1144037465621479638) (lf 3424599)) (node (node (lf 51129505521685) (lf 5903651734897633214476) (lf 51129505521685) (lf 51129505521685)) (lf 14564270277) (lf 811051) (lf 983045)) (node (node (lf 1400875) (lf 6936669407425293664276) (lf 1400875) (lf 1400875)) (lf 62128917192783) (lf 7986798679) (lf 119854284357660)))) (node (node (node (node (lf 1204363) (lf 11543707692) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 8560081965106489327636) (lf 103915728511141) (lf 103915728511141)) (lf 1794259) (lf 2072701)) (node (node (lf 918828891648401540) (lf 16912449656) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930775) (lf 8117459189826991996954) (lf 34638441930775) (lf 34638441930775)) (lf 122610245066907) (lf 3178785)) (node (node (lf 118207768879251) (lf 1008918474234003532) (lf 118207768879251) (lf 118207768879251)) (node (lf 12617973920) (lf 936849882932035640) (lf 12617973920) (lf 12617973920)) (lf 123710025212121) (lf 3457383)) (node (node (lf 11476967587) (lf 6936768482219049484300) (lf 11476967587) (lf 11476967587)) (lf 100344827939109294114947084) (lf 2072813) (lf 15435874332))) (node (node (node (lf 188423) (lf 138550545711156) (lf 188423) (lf 188423)) (node (lf 91277957880799342247591950) (lf 6789095455934860443670) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 120960776290452) (lf 140204511707358)) (node (node (lf 3288473615) (lf 1144008871808794668) (lf 3288473615) (lf 3288473615)) (node (lf 31339772813353) (lf 7674737335355692335136) (lf 31339772813353) (lf 31339772813353)) (lf 68725718491165) (lf 3424567)) (node (node (lf 12416393367) (lf 1144034160576233562) (lf 12416393367) (lf 12416393367)) (node (lf 98530627489893313900199942) (lf 8191327255104513048646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15637979301) (lf 3252619)) (node (node (lf 88859811120685952419553286) (lf 8117504218126684389388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1695823) (lf 17114718415) (lf 837768490630152220))) (node (node (node (lf 1384583) (lf 123158993305676) (lf 1384583) (lf 1384583)) (node (lf 11879686289) (lf 936831191234363414) (lf 11879686289) (lf 11879686289)) (lf 119311441649815) (lf 3547567)) (node (node (lf 14027071633) (lf 927840486801653812) (lf 14027071633) (lf 14027071633)) (node (lf 1126003273486450858) (lf 8117360117232259432486) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 69825498701903) (lf 3162439)) (node (node (lf 18143888236565) (lf 5903624713299868942348) (lf 18143888236565) (lf 18143888236565)) (lf 7047028807) (lf 1108016365787996358) (lf 139647037456412)) (node (node (lf 7046897705) (lf 7674638246268285353998) (lf 7046897705) (lf 7046897705)) (lf 131405532684431) (lf 2056439) (lf 112157702848540))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 6789194537325686030362) (lf 31339638464533) (lf 31339638464533)) (lf 12691900407449987383320) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 918836586081779770) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107373) (lf 7969840213335401267248) (lf 12685107373) (lf 12685107373)) (lf 53332690051153) (lf 3211609)) (node (node (lf 33537050976269) (lf 693631312589963276) (lf 33537050976269) (lf 33537050976269)) (lf 15638143177) (lf 2056429) (lf 16912523388)) (node (node (lf 3959775243) (lf 8117261028144852451348) (lf 3959775243) (lf 3959775243)) (lf 62128917192777) (lf 17114783927) (lf 1135030259721961500))))) (node (node (node (node (node (lf 548869) (lf 138546787581980) (lf 548869) (lf 548869)) (node (lf 11745452195) (lf 720657308400746516) (lf 11745452195) (lf 11745452195)) (lf 123709085556881) (lf 8121032793)) (node (node (lf 1155085) (lf 139652607492186) (lf 1155085) (lf 1155085)) (node (lf 103915996995733) (lf 828746997992718362) (lf 103915996995733) (lf 103915996995733)) (lf 15101272265) (lf 3293461)) (node (node (lf 99516071190675) (lf 1135009369001164858) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905971885) (lf 7674728336952530599984) (lf 139100905971885) (lf 139100905971885)) (lf 6510338129) (lf 3359067)) (node (node (lf 53328528777233) (lf 6493974566855176880140) (lf 53328528777233) (lf 53328528777233)) (lf 13893214411) (lf 1958059) (lf 138547525812336))) (node (node (node (lf 1597603) (lf 11677859886) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 846758097967349780) (lf 130303739076749) (lf 130303739076749)) (lf 14698569923) (lf 139105000063196)) (node (node (lf 9961593105863934074886) (lf 810742498443296812) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 101717107957911) (lf 8117540254620284813338) (lf 101717107957911) (lf 101717107957911)) (lf 9224371956382669815962) (lf 3309861)) (node (node (lf 963870385950048390) (lf 1144026463994839116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97322144410151951708749891) (lf 1044938474622795836) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 123710025113761) (lf 3391851)) (node (node (lf 10773096719422698307588) (lf 8117396131735627300876) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 114912724033677) (lf 15906480301) (lf 783720896249823260))) (node (node (node (lf 1368199) (lf 12214796342) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 8117315072439892623382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 52232775721031) (lf 8523817073)) (node (node (lf 3288604689) (lf 927837188266770478) (lf 3288604689) (lf 3288604689)) (node (lf 12416639157) (lf 8560289137286418513952) (lf 12416639157) (lf 12416639157)) (lf 16980353243) (lf 3440955)) (node (node (lf 12416458905) (lf 9372081019704308629600) (lf 12416458905) (lf 12416458905)) (lf 127008023060679) (lf 1892455) (lf 3391869)) (node (node (lf 8486322024707295297670) (lf 6124985643284297842702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 100949364644900102929465414) (lf 7584161873) (lf 918834384642424860))) (node (node (node (lf 1384601) (lf 139651667968076) (lf 1384601) (lf 1384601)) (node (lf 12282405043) (lf 6493974574551758274586) (lf 12282405043) (lf 12282405043)) (lf 135804653068439) (lf 3260681)) (node (node (lf 1812111379) (lf 1008905280094470196) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 8560118003799113007142) (lf 33539064504365) (lf 33539064504365)) (lf 140202833862871) (lf 3440973)) (node (node (lf 33537051025429) (lf 7674512144379207122956) (lf 33537051025429) (lf 33537051025429)) (lf 7047094345) (lf 13282196222757367775272) (lf 13825531982)) (node (node (lf 11879653541) (lf 8560226076996030562318) (lf 11879653541) (lf 11879653541)) (lf 8781650092566125297806) (lf 137455463973042) (lf 113257214492700)))) (node (node (node (node (lf 548875) (lf 98967589650476) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 8560009907512451268628) (lf 12550758539) (lf 12550758539)) (lf 1008921229322190992) (lf 1024123)) (node (node (lf 81000833945388945089052676) (lf 139653010145376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846777897163571364) (lf 846761396502233114) (lf 846777897163571364) (lf 846777897163571364)) (lf 52233044189211) (lf 3227927)) (node (node (lf 1237015) (lf 9372080998813587701818) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 8191291214212866113584) (lf 69823216705583) (lf 69823216705583)) (lf 53332555800609) (lf 3490139)) (node (node (lf 1297089471455625232) (lf 7674566187574735667212) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 13893197963) (lf 1941613) (lf 1144052852877934716))) (node (node (node (lf 303109) (lf 102266661453876) (lf 303109) (lf 303109)) (node (lf 8707709976289488437388) (lf 990873288056487956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14564352149) (lf 2089087)) (node (node (lf 927820697673220230) (lf 837764096744439852) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135801968320663) (lf 7674638256163890004000) (lf 135801968320663) (lf 135801968320663)) (lf 53332555816989) (lf 3375405)) (node (node (lf 3825410071) (lf 9298140915524447191126) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 8560226102284798001212) (lf 1613893) (lf 1613893)) (lf 123709622460577) (lf 3285391)) (node (node (lf 12148121765) (lf 8117414146134136815628) (lf 12148121765) (lf 12148121765)) (lf 130306960629901) (lf 7584210991) (lf 918828887084204060))) (node (node (node (lf 598033) (lf 123157785346106) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 6936804516513626652694) (lf 1450033) (lf 1450033)) (lf 103367511432038939215151174) (lf 8389599329)) (node (node (lf 10805715087) (lf 837768494254080052) (lf 10805715087) (lf 10805715087)) (node (lf 833265998702641304) (lf 7674638258362913259556) (lf 833265998702641304) (lf 833265998702641304)) (lf 16980353229) (lf 3350935)) (node (node (lf 50031738724379) (lf 846773493613166640) (lf 50031738724379) (lf 50031738724379)) (lf 8486430125394151096454) (lf 108203214782563297027211302) (lf 3506557)) (node (node (lf 3825541159) (lf 6125012664882062114830) (lf 3825541159) (lf 3825541159)) (lf 122609573945543) (lf 111225344864161882050265136) (lf 1008908577555300380))) (node (node (node (lf 1006739467) (lf 126457662455886) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 7674566195271317061658) (lf 12550856883) (lf 12550856883)) (lf 9076770979996205891734) (lf 3244301)) (node (node (lf 12013707411) (lf 837769594302578742) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 6936804530807277813808) (lf 68723570860077) (lf 68723570860077)) (lf 140202699612367) (lf 3457359)) (node (node (lf 51131384569883) (lf 5903633720499123699724) (lf 51131384569883) (lf 51131384569883)) (lf 14564270279) (lf 1007725) (lf 15436144742)) (node (node (lf 15637815465) (lf 5903651739295679725588) (lf 15637815465) (lf 15637815465)) (lf 53331750412365) (lf 8121147495) (lf 117655261069340)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 6936768486617095995412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6107619411) (lf 2089211)) (node (node (lf 918813498284261508) (lf 983152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846777897163456660) (lf 8560136011600552755226) (lf 846777897163456660) (lf 846777897163456660)) (lf 104576584825607806998102042) (lf 3162395)) (node (node (lf 10256777044238889312262) (lf 981896876469731404) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685025441) (lf 846777889176649784) (lf 12685025441) (lf 12685025441)) (lf 53332287299617) (lf 3514795)) (node (node (lf 123156108083344) (lf 6936723446222775697420) (lf 123156108083344) (lf 123156108083344)) (lf 44535388872717) (lf 8389501005) (lf 14362001436))) (node (node (node (lf 1351813) (lf 119858847760436) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 8560262109091584475156) (lf 34637904994319) (lf 34637904994319)) (lf 14564237461) (lf 1148555360443678942)) (node (node (lf 1187857) (lf 1135001672419770412) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 7969840204539308245024) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 68725987057741) (lf 3522863)) (node (node (lf 5972893717) (lf 9298194960918998990938) (lf 5972893717) (lf 5972893717)) (node (lf 1646789) (lf 7969930297422576746566) (lf 1646789) (lf 1646789)) (lf 1013430876934635680) (lf 3391859)) (node (node (lf 88858040197222780681601030) (lf 8560172032700990390284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854109071898132620) (lf 17114718439) (lf 94565516541980))) (node (node (node (lf 79791760605869320014184452) (lf 139650460008506) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702697) (lf 7305757412386998288406) (lf 11879702697) (lf 11879702697)) (lf 135804653084887) (lf 3260675)) (node (node (lf 11879456909) (lf 8265060178308352278580) (lf 11879456909) (lf 11879456909)) (node (lf 94905178115550791936065562) (lf 846766894060372004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 53332690034767) (lf 3195205)) (node (node (lf 119859250946194) (lf 639588117061419020) (lf 119859250946194) (lf 119859250946194)) (lf 4899528773) (lf 135805324288167) (lf 9060614172)) (node (node (lf 7046766629) (lf 8560009904213916385294) (lf 7046766629) (lf 7046766629)) (lf 131405666967695) (lf 811059) (lf 1144016568389681180))) (node (node (node (lf 10403029131) (lf 139651802185806) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 8560009910810986151962) (lf 1482805) (lf 1482805)) (lf 12691792317210438467608) (lf 3211535)) (node (node (lf 14161207443) (lf 1144014369366933558) (lf 14161207443) (lf 14161207443)) (node (lf 68723570810909) (lf 7231970450385677025328) (lf 68723570810909) (lf 68723570810909)) (lf 1144037465621479630) (lf 3473751)) (node (node (lf 33537319477261) (lf 6493947545257412608012) (lf 33537319477261) (lf 33537319477261)) (lf 15638012101) (lf 614443) (lf 1089656)) (node (node (lf 3154485291) (lf 693635710636474388) (lf 3154485291) (lf 3154485291)) (lf 62127843434513) (lf 7986798647) (lf 119854821228572)))) (node (node (node (node (lf 1335435) (lf 138550008840236) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 828743699457835028) (lf 97318390243469) (lf 97318390243469)) (lf 1728707) (lf 8389501021)) (node (node (lf 1171471) (lf 17046683768) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 7969930273233320935450) (lf 31339772698647) (lf 31339772698647)) (lf 9224371956933029675210) (lf 3211553)) (node (node (lf 118209782145171) (lf 9298167931624653324364) (lf 118209782145171) (lf 118209782145171)) (node (lf 12617908384) (lf 990893079265787960) (lf 12617908384) (lf 12617908384)) (lf 123710025212113) (lf 3506535)) (node (node (lf 12013838499) (lf 7231916387398939181068) (lf 12013838499) (lf 12013838499)) (lf 121510062301387) (lf 1941709) (lf 917532))) (node (node (node (lf 319495) (lf 112162400469046) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 8117261029244364079126) (lf 96218744414351) (lf 96218744414351)) (lf 118761350267028) (lf 1148555360443678942)) (node (node (lf 5435957263) (lf 9372080991117006307372) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136309) (lf 8560181050895361425440) (lf 66524279136309) (lf 66524279136309)) (lf 15101305051) (lf 3522871)) (node (node (lf 14563877015) (lf 9372081016405773746266) (lf 14563877015) (lf 14563877015)) (node (lf 98531217785703672605851654) (lf 8191327260602071187536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15839592644) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 8191291194421656813580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 52232238784583) (lf 17114718383) (lf 1008905279020367900))) (node (node (node (lf 1646727) (lf 126457528238156) (lf 1646727) (lf 1646727)) (node (lf 797232803100295312) (lf 990874387568115734) (lf 797232803100295312) (lf 797232803100295312)) (lf 135804250415255) (lf 3383707)) (node (node (lf 14027202705) (lf 927840487338524724) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486450842) (lf 8560081975002093977638) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 52232909938767) (lf 3211591)) (node (node (lf 18143888236557) (lf 6493920523659648335884) (lf 18143888236557) (lf 18143888236557)) (lf 5436416069) (lf 1108016365787996326) (lf 11678048302)) (node (node (lf 11342766245) (lf 8117360104038119899150) (lf 11342766245) (lf 11342766245)) (lf 131406606491791) (lf 2023635) (lf 112158239719452))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 6936768489915630878746) (lf 33538661720085) (lf 33538661720085)) (lf 15101272279) (lf 3178773)) (node (node (lf 1220629) (lf 8265069188806141919290) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 8117414165925346115632) (lf 16980091067) (lf 16980091067)) (lf 53332690051105) (lf 3227993)) (node (node (lf 51129237020685) (lf 7674539165976971395084) (lf 51129237020685) (lf 51129237020685)) (lf 5302231115) (lf 1941707) (lf 16912539772)) (node (node (lf 11745468587) (lf 8559982885914686996500) (lf 11745468587) (lf 11745468587)) (lf 101553901283135817486237712) (lf 16577781975) (lf 1144037459110920220))))) (node (node (node (node (node (lf 90119) (lf 139646433427484) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 7674566191972782178324) (lf 12550791339) (lf 12550791339)) (lf 1008921229322191048) (lf 8121032761)) (node (node (lf 24740957921293) (lf 15033303136) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916265447573) (lf 7969822186842263846938) (lf 103916265447573) (lf 103916265447573)) (lf 15101272217) (lf 3326229)) (node (node (lf 12147925139) (lf 1144016568390123578) (lf 12147925139) (lf 12147925139)) (node (lf 1135011022429913260) (lf 7969876242132420296752) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 53332689952801) (lf 3391835)) (node (node (lf 1297054836503805968) (lf 6789122472035066576908) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 14698520779) (lf 2056395) (lf 139647037456496))) (node (node (node (lf 7158066364012550996100) (lf 11677925422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 7969840197942238478356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14698569875) (lf 139105000063164)) (node (node (lf 113811198713999) (lf 9297969755648862617644) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107859607) (lf 8560262112390119358490) (lf 101717107859607) (lf 101717107859607)) (lf 1810525) (lf 3162407)) (node (node (lf 1253401) (lf 981897976518230094) (lf 1253401) (lf 1253401)) (node (lf 13356277955) (lf 7969885255928744820796) (lf 13356277955) (lf 13356277955)) (lf 123709890961617) (lf 3441003)) (node (node (lf 10773132748219717271556) (lf 846753699920838668) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 121510062301325) (lf 1957999) (lf 810742494416699420))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (node (lf 1071953480082866318) (lf 6936768487716607623190) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 52232775720983) (lf 8523817057)) (node (node (lf 5436088337) (lf 963865985285799982) (lf 5436088337) (lf 5436088337)) (node (lf 12416639145) (lf 6936723459416915230756) (lf 12416639145) (lf 12416639145)) (lf 15101305037) (lf 3473723)) (node (node (lf 14563942553) (lf 139646433427568) (lf 14563942553) (lf 14563942553)) (lf 118211393151171) (lf 57731273252903) (lf 3416479)) (node (node (lf 1384489) (lf 666610814337318926) (lf 1384489) (lf 1384489)) (lf 100949364644899552838074382) (lf 7584161841) (lf 927841584031383580))) (node (node (node (lf 1646745) (lf 117661569302606) (lf 1646745) (lf 1646745)) (node (lf 12550840499) (lf 6789122479731647971354) (lf 12550840499) (lf 12550840499)) (lf 135804116066455) (lf 3293449)) (node (node (lf 1812127763) (lf 1035926878395613236) (lf 1812127763) (lf 1812127763)) (node (lf 33539064504349) (lf 846767993571999782) (lf 33539064504349) (lf 33539064504349)) (lf 140202833862863) (lf 3457357)) (node (node (lf 51129237069845) (lf 7969660049559096819724) (lf 51129237069845) (lf 51129237069845)) (lf 7047159881) (lf 15638257865) (lf 14362402902)) (node (node (lf 12416524453) (lf 8191327224318187470862) (lf 12416524453) (lf 12416524453)) (lf 8781650092566125265038) (lf 8389599349) (lf 113257751363612)))) (node (node (node (node (lf 548899) (lf 100067101294636) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 738671706910261268) (lf 1417261) (lf 1417261)) (lf 1008921229322158224) (lf 1007707)) (node (node (lf 81000834017446539126980612) (lf 15435956326) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846777897163571348) (lf 7674692296060883664922) (lf 846777897163571348) (lf 846777897163571348)) (lf 104576584825608357357961290) (lf 3277079)) (node (node (lf 10256632912558071889926) (lf 8043708269816829296716) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216672815) (lf 8560226095687728234544) (lf 69823216672815) (lf 69823216672815)) (lf 53332555735073) (lf 3539291)) (node (node (lf 10625756950164750401552) (lf 7969714092754625363980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14698504387) (lf 8389533805) (lf 11677319196))) (node (node (node (lf 565253) (lf 112162266251316) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 1044916484390240276) (lf 1433647) (lf 1433647)) (lf 14832787605) (lf 8523735135)) (node (node (lf 7600842263877932630150) (lf 9297996777246626889772) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 828762948696850582) (lf 8117360113933724549152) (lf 828762948696850582) (lf 828762948696850582)) (lf 68725718605901) (lf 3408175)) (node (node (lf 5972893719) (lf 1008926170815397978) (lf 5972893719) (lf 5972893719)) (node (lf 11953832472922519257092) (lf 8191327249606954909756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1013431976714764448) (lf 3441009)) (node (node (lf 6641602578041397330052) (lf 8560136003903971360780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854109071898132676) (lf 7449927759) (lf 927836086473162780))) (node (node (node (lf 335897) (lf 12483166266) (lf 335897) (lf 335897)) (node (lf 62125695688749) (lf 7674674279463350894614) (lf 62125695688749) (lf 62125695688749)) (lf 103367511432038389123694614) (lf 8389533793)) (node (node (lf 11879456911) (lf 9297996781644673400884) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 8560081973902582349860) (lf 1531963) (lf 1531963)) (lf 1135030266232520908) (lf 3547567)) (node (node (lf 10404368996933625331722) (lf 1130506872374657072) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 8486466154191170060422) (lf 131407277777095) (lf 3383707)) (node (node (lf 7046766631) (lf 693632412101591054) (lf 7046766631) (lf 7046766631)) (lf 114912858267791) (lf 958563) (lf 102262098051100))) (node (node (node (lf 1812045835) (lf 13825343566) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 7969714100451206758426) (lf 12282388643) (lf 12282388643)) (lf 9076798002144061472918) (lf 3260685)) (node (node (lf 14161191059) (lf 918834387595395126) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 8191183127821809025072) (lf 68723570860061) (lf 68723570860061)) (lf 140202699579599) (lf 3178833)) (node (node (lf 18143888187405) (lf 6789077436038792790028) (lf 18143888187405) (lf 18143888187405)) (lf 15638012103) (lf 892971) (lf 1089648)) (node (node (lf 15637881001) (lf 6493947549655459119124) (lf 15637881001) (lf 15637881001)) (lf 62127843434573) (lf 8121147479) (lf 117655797940252)))) (node (node (node (node (lf 1138823) (lf 126455380754476) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 7674638249566820237332) (lf 95119232770189) (lf 95119232770189)) (lf 5839151171) (lf 2056411)) (node (node (lf 7527046280383705464964) (lf 16912449648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 990876586591371290) (lf 1499191) (lf 1499191)) (lf 122610379350171) (lf 3244315)) (node (node (lf 10256777044238822162438) (lf 981896877006602316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416589985) (lf 7969840217733447778360) (lf 12416589985) (lf 12416589985)) (lf 6510288929) (lf 3408231)) (node (node (lf 2617548835) (lf 747674508118507532) (lf 2617548835) (lf 2617548835)) (lf 51132727140365) (lf 8389500973) (lf 14630469660))) (node (node (node (lf 1613957) (lf 12080513076) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 8560280123490093989908) (lf 34637770711055) (lf 34637770711055)) (lf 14832672917) (lf 140204511772910)) (node (node (lf 1140973581) (lf 1144008871808729132) (lf 1140973581) (lf 1140973581)) (node (lf 1107986125593821334) (lf 8117414157129253093408) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332555702301) (lf 3309873)) (node (node (lf 10268893333) (lf 1144034160576168026) (lf 10268893333) (lf 10268893333)) (node (lf 1679557) (lf 8191291226307494019142) (lf 1679557) (lf 1679557)) (lf 843875) (lf 3424627)) (node (node (lf 88859811084653856798556166) (lf 7674737324360576057356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8707854107422429315212) (lf 16040911055) (lf 94566053412892))) (node (node (node (lf 1187975) (lf 113263388508236) (lf 1187975) (lf 1187975)) (node (lf 11879702673) (lf 7969840199041750106134) (lf 11879702673) (lf 11879702673)) (lf 122610110881943) (lf 3416479)) (node (node (lf 14026940557) (lf 918833287546896436) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124557991190806554) (lf 6789194543922755797030) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 69825498701915) (lf 3260741)) (node (node (lf 119859250946186) (lf 7674485122781442850828) (lf 119859250946186) (lf 119859250946186)) (lf 5436416071) (lf 128108608413863) (lf 9060679708)) (node (node (lf 3825606697) (lf 8117315068041846112270) (lf 3825606697) (lf 3825606697)) (lf 122609439694991) (lf 679987) (lf 981896874993221660))) (node (node (node (lf 11476770955) (lf 14362214486) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 6936714446720102334490) (lf 33538930286629) (lf 33538930286629)) (lf 12691900403601495359512) (lf 3244303)) (node (node (lf 12013756563) (lf 7600977394952135344186) (lf 12013756563) (lf 12013756563)) (node (lf 68723570745373) (lf 7305757426680649449520) (lf 68723570745373) (lf 68723570745373)) (lf 1843297) (lf 3490135)) (node (node (lf 51129505521677) (lf 6789095450437302304780) (lf 51129505521677) (lf 51129505521677)) (lf 14564335817) (lf 109412288176133264657432618) (lf 1106040)) (node (node (lf 3959791659) (lf 7674539170375017906196) (lf 3959791659) (lf 3959791659)) (lf 62127843418185) (lf 17114783975) (lf 1135026961187029020)))) (node (node (node (node (lf 1597579) (lf 102266258800686) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 7969822183543728963604) (lf 103915728511117) (lf 103915728511117)) (lf 1728659) (lf 8389500989)) (node (node (lf 9961448974183116652550) (lf 139654889193596) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638307581975) (lf 8117504225823265783834) (lf 34638307581975) (lf 34638307581975)) (lf 9224371956933029675162) (lf 3244321)) (node (node (lf 819738705199775878) (lf 9371954907919625748556) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12349472928) (lf 936852081955291196) (lf 12349472928) (lf 12349472928)) (lf 123710025212065) (lf 3539303)) (node (node (lf 12013854883) (lf 7674638245168773726220) (lf 12013854883) (lf 12013854883)) (lf 114912724082829) (lf 1941677) (lf 983068))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (node (lf 131403384938639) (lf 6936714444521079078934) (lf 131403384938639) (lf 131403384938639)) (lf 120960373522580) (lf 8523849849)) (node (node (lf 2214731789) (lf 819750797746552878) (lf 2214731789) (lf 2214731789)) (node (lf 11511025036863824265240) (lf 8117504229121800667168) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 123709890977997) (lf 3309881)) (node (node (lf 10805780629) (lf 123153356292192) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821732469624815622) (lf 8560280156475442823248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15839592612) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 8560226075896518934540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535523106831) (lf 16040714415) (lf 98963563118620))) (node (node (node (lf 1253521) (lf 13691125836) (lf 1253521) (lf 1253521)) (node (lf 3691421747) (lf 8191246163922941165590) (lf 3691421747) (lf 3691421747)) (lf 122609976631447) (lf 3178761)) (node (node (lf 7674638256168252850316) (lf 963869284357554228) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126003273486385306) (lf 6936804525309719674918) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 69825364451407) (lf 3260743)) (node (node (lf 33537319477275) (lf 6789068428839538032652) (lf 33537319477275) (lf 33537319477275)) (lf 5973286981) (lf 1108016365720617126) (lf 12214919222)) (node (node (lf 11879653543) (lf 8560081961807954444302) (lf 11879653543) (lf 11879653543)) (lf 8781650092566125297862) (lf 2023603) (lf 1135019264605519900))) (node (node (node (lf 13624270987) (lf 14630649946) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 7674638252865355120666) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14564384969) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 927843785336537146) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058221) (lf 8191201142220318539824) (lf 12685058221) (lf 12685058221)) (lf 53332690018385) (lf 3277145)) (node (node (lf 51131384569877) (lf 7969687071156861091852) (lf 51131384569877) (lf 51131384569877)) (lf 5167996995) (lf 1941675) (lf 17046741118)) (node (node (lf 11611234467) (lf 6493974571253223391252) (lf 11611234467) (lf 11611234467)) (lf 101553901350691461164236816) (lf 16577781943) (lf 126451354222620))))) (node (node (node (node (node (lf 155655) (lf 1144052852273938460) (lf 155655) (lf 155655)) (node (lf 11745452171) (lf 7969714097152671875092) (lf 11745452171) (lf 11745452171)) (lf 8265082710607389065360) (lf 8120901689)) (node (node (lf 42334217805837) (lf 15033368672) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 8117396139432208695322) (lf 101716973625493) (lf 101716973625493)) (lf 1008925627905540248) (lf 3162391)) (node (node (lf 12147957909) (lf 1135009369001230394) (lf 12147957909) (lf 12147957909)) (node (lf 34638576148527) (lf 8560172052492199690288) (lf 34638576148527) (lf 34638576148527)) (lf 6510338081) (lf 3440987)) (node (node (lf 10625756950164750401552) (lf 6936696424625011425292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 13893198019) (lf 1663147) (lf 138547525812344))) (node (node (node (lf 106501) (lf 138550143057966) (lf 106501) (lf 106501)) (node (lf 8707709976289488486564) (lf 8117414150532183326740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832836819) (lf 139104999932092)) (node (node (lf 113811198697611) (lf 9371756731943835041836) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802102669479) (lf 8560280126788628873242) (lf 135802102669479) (lf 135802102669479)) (lf 53332555817037) (lf 3309863)) (node (node (lf 1677910037) (lf 9298140911126400680014) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 8191246184813662093372) (lf 13624729795) (lf 13624729795)) (lf 123709890961569) (lf 3457387)) (node (node (lf 10773132750418941878276) (lf 7674692288364302270476) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 130306155323533) (lf 7584211047) (lf 819749693805658140))) (node (node (node (lf 204817) (lf 139650191573046) (lf 204817) (lf 204817)) (node (lf 1071953480082833550) (lf 7674638250666331865110) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 48934106488855) (lf 8523751521)) (node (node (lf 5436219409) (lf 1035923579323858990) (lf 5436219409) (lf 5436219409)) (node (lf 12416639129) (lf 6789194542823244169252) (lf 12416639129) (lf 12416639129)) (lf 16980386013) (lf 3506491)) (node (node (lf 14564139161) (lf 1144052852273938544) (lf 14564139161) (lf 14564139161)) (lf 127008023109831) (lf 108203214782563847118798918) (lf 3441021)) (node (node (lf 2751782949) (lf 8191029986742780477454) (lf 2751782949) (lf 2751782949)) (lf 122609573945547) (lf 62129454063665) (lf 963870381587218460))) (node (node (node (lf 1646761) (lf 119860592590926) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 6936696432321592819738) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571270) (lf 3326217)) (node (node (lf 10134659219) (lf 1135006070466281524) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 936839987327385638) (lf 68723570860085) (lf 68723570860085)) (lf 122610245099727) (lf 3408207)) (node (node (lf 33537051025421) (lf 8117234002149041668108) (lf 33537051025421) (lf 33537051025421)) (lf 13490512069) (lf 128108541313192) (lf 14630838362)) (node (node (lf 15637749925) (lf 5903633724897170210836) (lf 15637749925) (lf 15637749925)) (lf 8781650092016033906830) (lf 8121131061) (lf 981902372551442460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266124582956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 747678906165018644) (lf 26941055082509) (lf 26941055082509)) (lf 1008921229187940496) (lf 1007675)) (node (node (lf 112711552868493) (lf 15436021862) (lf 112711552868493) (lf 112711552868493)) (node (lf 828761849185206420) (lf 7969840201240773361690) (lf 828761849185206420) (lf 828761849185206420)) (lf 104576584825608357357895706) (lf 3293463)) (node (node (lf 10256777027746147745798) (lf 9298086866831360507980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685090993) (lf 8560280138883256778800) (lf 12685090993) (lf 12685090993)) (lf 6510321697) (lf 3277151)) (node (node (lf 15100813465) (lf 8117288045344570212364) (lf 15100813465) (lf 15100813465)) (lf 14698504331) (lf 7584194637) (lf 13690830876))) (node (node (node (lf 1155205) (lf 113261777895476) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 8117504222524730900500) (lf 34637904994343) (lf 34637904994343)) (lf 14832836805) (lf 8523604031)) (node (node (lf 927837190414786694) (lf 1008900882047959084) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107986675685277862) (lf 8560081971703559094304) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 51133398229021) (lf 3440943)) (node (node (lf 2214797333) (lf 9298167939321234718810) (lf 2214797333) (lf 2214797333)) (node (lf 1459205866317692932) (lf 8560262131081817030716) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1013431976714698912) (lf 3482023)) (node (node (lf 1368103) (lf 1044912086343729164) (lf 1368103) (lf 1368103)) (lf 8117504253868195217548) (lf 7449927727) (lf 963864884028997660))) (node (node (node (lf 598041) (lf 12483231802) (lf 598041) (lf 598041)) (node (lf 11216124826914795094032) (lf 8117396137233185439766) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 122610110882003) (lf 8121098337)) (node (node (lf 14026940559) (lf 9371783757939645825076) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665770) (lf 828752495550857252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1826911) (lf 3424579)) (node (node (lf 102264984453258) (lf 5903597691702104670220) (lf 102264984453258) (lf 102264984453258)) (lf 8486466157489772093574) (lf 131407277777063) (lf 1105925)) (node (node (lf 3288670245) (lf 6493974567954688507918) (lf 3288670245) (lf 3288670245)) (lf 131406606508239) (lf 974947) (lf 102262634922012))) (node (node (node (lf 1812062219) (lf 13825409102) (lf 1812062219) (lf 1812062219)) (node (lf 12282388627) (lf 8117288053041151606810) (lf 12282388627) (lf 12282388627)) (lf 9076798001593970114710) (lf 3326221)) (node (node (lf 10403111059) (lf 9298077847537477845046) (lf 10403111059) (lf 10403111059)) (node (lf 33538661785629) (lf 8560118009296671146032) (lf 33538661785629) (lf 33538661785629)) (lf 1008928926708973774) (lf 3293521)) (node (node (lf 33537319477269) (lf 6936651388628737638412) (lf 33537319477269) (lf 33537319477269)) (lf 14027399365) (lf 909355) (lf 1106032)) (node (node (lf 8560118009301034123428) (lf 6789095454835348815892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 62127843434569) (lf 8121147447) (lf 1008926169741606940)))) (node (node (node (node (lf 1204359) (lf 11543642156) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 8117360107336654782484) (lf 103915460059277) (lf 103915460059277)) (lf 1761491) (lf 2056379)) (node (node (lf 918828891447050372) (lf 17046683760) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930791) (lf 1044919782925123610) (lf 34638441930791) (lf 34638441930791)) (lf 121510733439131) (lf 3375389)) (node (node (lf 100615582834835) (lf 9298140910026889052236) (lf 100615582834835) (lf 100615582834835)) (node (lf 12617973936) (lf 8560136028093227171896) (lf 12617973936) (lf 12617973936)) (lf 6510223393) (lf 3424615)) (node (node (lf 11208532131) (lf 6789194529629104635916) (lf 11208532131) (lf 11208532131)) (lf 100344827939109294114947140) (lf 7315497005) (lf 15033171996))) (node (node (node (lf 122887) (lf 12080578612) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 5903651740395191353366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120960776290500) (lf 140204511772894)) (node (node (lf 2214731791) (lf 1135001672419835948) (lf 2214731791) (lf 2214731791)) (node (lf 1515577) (lf 990879885126254624) (lf 1515577) (lf 1515577)) (lf 68725987057693) (lf 3424565)) (node (node (lf 10805780631) (lf 1135026961187274842) (lf 10805780631) (lf 10805780631)) (node (lf 56630687948871) (lf 8560226107782356140102) (lf 56630687948871) (lf 56630687948871)) (lf 15906709669) (lf 3473779)) (node (node (lf 88859811120682653817520134) (lf 7969930265536739541004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8707854109071898083468) (lf 16040911023) (lf 1135001672419213340))) (node (node (node (lf 1253511) (lf 119860458373196) (lf 1253511) (lf 1253511)) (node (lf 11879686313) (lf 8191201127926667378710) (lf 11879686313) (lf 11879686313)) (lf 135804250415303) (lf 3514795)) (node (node (lf 11879587985) (lf 8265069185507607035956) (lf 11879587985) (lf 11879587985)) (node (lf 103916399648923) (lf 6936768496512700645414) (lf 103916399648923) (lf 103916399648923)) (lf 53332690001999) (lf 3342661)) (node (node (lf 981886983751221386) (lf 5682263784414951669772) (lf 981886983751221386) (lf 981886983751221386)) (lf 5973286983) (lf 135805189808295) (lf 138547525812252)) (node (node (lf 7046832169) (lf 6936768483318561112078) (lf 7046832169) (lf 7046832169)) (lf 122609439662223) (lf 111830139851395718072385586) (lf 1008918473160097820))) (node (node (node (lf 13624254603) (lf 14362280022) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 747682204699901978) (lf 33538930286613) (lf 33538930286613)) (lf 103972048137830297584074776) (lf 3260687)) (node (node (lf 14161240211) (lf 8265060181606887161914) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 7674692308155511570480) (lf 12685107381) (lf 12685107381)) (lf 53332690051161) (lf 3178841)) (node (node (lf 51131384602653) (lf 6936669403027247153164) (lf 51131384602653) (lf 51131384602653)) (lf 15638077641) (lf 1958125) (lf 16912449541)) (node (node (lf 3959808043) (lf 7969687075554907602964) (lf 3959808043) (lf 3959808043)) (lf 62128917192781) (lf 17114783959) (lf 123152819290140)))) (node (node (node (node (lf 1335443) (lf 112161863598126) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 8117396136133673811988) (lf 130304007577741) (lf 130304007577741)) (lf 14430134467) (lf 114852565098911132447113276)) (node (node (lf 9961593089371192508422) (lf 6862999537914772619308) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730989123407855654) (lf 8191291202118238208026) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9224371956933029609626) (lf 3277089)) (node (node (lf 963853893275631750) (lf 1144026463994773580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103366442483872) (lf 990895278289043516) (lf 103366442483872) (lf 103366442483872)) (lf 123710025179345) (lf 3260777)) (node (node (lf 801734203301724323) (lf 8560081960708442816524) (lf 801734203301724323) (lf 801734203301724323)) (lf 121509793849485) (lf 16980484301) (lf 16912449564))) (node (node (node (lf 1171591) (lf 123157516910646) (lf 1171591) (lf 1171591)) (node (lf 792729753094504590) (lf 6936723451720333836310) (lf 792729753094504590) (lf 792729753094504590)) (lf 120960776175764) (lf 8523849841)) (node (node (lf 3288473613) (lf 9371765740242601426990) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289750265880) (lf 8560226086891635212320) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 139103322218715) (lf 3359035)) (node (node (lf 12416393365) (lf 1135030259722092640) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821735768226848774) (lf 8560289163674697580624) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15570862244) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 8560280119092047478796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 52232238784527) (lf 7584210993) (lf 1135006070465789980))) (node (node (node (lf 1384593) (lf 13691191372) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 8191291199919214952470) (lf 3959857203) (lf 3959857203)) (lf 118211661586583) (lf 3211529)) (node (node (lf 1204243) (lf 8265123228703135580212) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 7674674288259443916838) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 12913288357932669026382) (lf 3342663)) (node (node (lf 51129505521691) (lf 6936642381429482881036) (lf 51129505521691) (lf 51129505521691)) (lf 7047028805) (lf 66528037642343) (lf 12483354682)) (node (node (lf 12416524455) (lf 846754799432466446) (lf 12416524455) (lf 12416524455)) (lf 8191291231262545068174) (lf 2056403) (lf 981897974504865820))) (node (node (node (lf 11476885643) (lf 14630715482) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740197) (lf 8117360110635189665818) (lf 101716973740197) (lf 101716973740197)) (lf 14564384921) (lf 3227925)) (node (node (lf 10182728842672787832836) (lf 1008908578629353530) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091061) (lf 8560136023695180660784) (lf 16980091061) (lf 16980091061)) (lf 6510338137) (lf 3293529)) (node (node (lf 51131384569869) (lf 8117261023746805940236) (lf 51131384569869) (lf 51131384569869)) (lf 6107537483) (lf 2056431) (lf 17046757502)) (node (node (lf 12550774955) (lf 6789122476433113088020) (lf 12550774955) (lf 12550774955)) (lf 123709085573265) (lf 16577650871) (lf 138546787516444))))))
set_option maxRecDepth 524288 in
private def p19156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44a086c039021904060148100813b00dc04e40a1806e0282051c037014506d601d81b4836f00ec0db41b3807606ca198c02d0661069e01581a6837300ec0dc40ff805203fa19dc03d06750cf601e833c867300f419c433f807a0cfa2a4c5350a91199e3a68666801f1cac00746d58e561b52350c72b0d4119b6395866c8dbb1cac38f46778e5619da366c72b0db91a2e39c868a8cff1ce433f46bb8d9a1aea37ac7130de91b5e397872686471cec19146b78e761ada365c6cb0dad1b7e36587008da71b2c36f46b58e221ad2353c7110d4d1a8e38886a28ca31cfc32846cf8e7e1b4a352c73d0d49175e39b85d68ccf1cc42eb45758e5215d2332c7250ae90c8e367832280a7199c029465f8cca014a32ec65f00a5194e32e8052801f194c00746518ca2003a167c60f059d0b5630782d485a7183c169461f8c16187a247c60d091d124e3068492891b183424644918c1a12425c0c04117012dde01f8bb888db16ec23646338c2618ca2dbc0430b6d2dc60228b76824701040914b4d8c222d325b0c61716e100c60188b60804707840114b6380622d8a111c0d5044506ee02181ba837b010c0de41bf808606fa0e1c04303850d36022834c869701141a54349808a0d221a7c045069d18de30986368c6b184c31a463b8c2618ea0e0c0430381127e30a849e893b185424e44a38c2a128a24dc6150935128630a84a0968718545a146278c22189a04bc02f012d024e0178092821300c408440ad807e02b2058c03f0161047e020811e8243010409040af807e02ba054c03f015102ae01f80aa812b00bc04a4099805e026208ec041023906b601981ac85b3185c16c42db8c2e0b6a314c6110c51189630886248c4718443114baf8c2a2eba5f7c0a900f601f603e8588946f13840a949e7892a054a4b5c96b13ce058451b4bed883e10840124b2996522ac42888ab29653145c28a8b2897d72b5c575829b148911a6022846897a300741c58bd097d3105c21d4be782b205b44bf49c99382007c07781bd0569270602080430569253e4e4894f02c2270235fc5350b5e17cc0d885488cb7196c35f4be594c627f40b089828dd71cbc3754be397c2261c0b08a6697c305640b6897697bf183c0fb8307059d1ac635886c497af2f5c02947178e2e1cec3744bdd84d60aba04fc037013d198639c866100a51a1e39e86868e8b1c6438447338e8a1ccc2eb4bdb830e2f3e5e7868a97b31be433ec73f0cf92f5e334865e97ab1a740c64bd381c2043a5e8c34d07cd1ae639d86b88e6b1cec39a85d68ce31cf433846fb8df62f3e39c869c979b1c6436246f38be2112c37985468cd31cfc3344bcb828a035c0344bc981b201a25e3c145063d198e02986630df905560a3806882a7055400c8152978b0ad415780ef0272047a34bc6130d2d1b2636486cd0e192f0e30985f50b6618d25bfc61516fd2df63088b7c974f2e9c31a46f18e761bc25a1c41916851c8e2d483ed0aea1c8c1e145d58c1e052c25785d497831b343644bbf84a2090238cc72f0e3118e62bc85770c712ef6182831a97772d5c3a044d1882613442464b878a6a2e1a5dcc0cd01552ede19b8546976b057c0b889f2976709ac2bf4bb186e601a25d7c3850832130425046938e7a1a4a5d6c69f1757198c0294ba983ce159a391c7230e8a1b9a37fc6ff0d7b1c4435e465b8cb61aaa5d3c5dd05b11c9e39385748e8712fc31346558caa1d0a5d2c2050b112e8e19a83ac9743178421c47038e9a1c0a5cfc06100ca064a091c0ef02452e7630b826b05b5106e20d841d00490b7e30b82de88db185c31c446988da176c2344b9b87160e1c012454b8a6a152a5ccc5b5068e17ec2ae4b9387062e4a319c5f70c651c860f081db0a791c2e1cc8b7b0dc2174432d87210ae91ab62ba82370e461d1435642dd8c2e0b7232bc6570e151c163a28704972f00840a84b958e921b9639786e4969b13245a64b938b462d925c8c59b0b112e3e2cc853c8d67081412246598cb21aca357c6af171b1cec38b4b8b83ee08da5c4c1f3049a08da5a3cb470ae92e1e19b854a8de71c6439786f2970b15d4384872f0e4d15fe2c1857f05b12e0e0fb826105a92e0609d811c96ff130c3114b7d898e188a5bdc48d07321c0c3a686e0962317242e18b1096f31c0c3a687408d631cbc35845b7837616dc0df46638e56198a5bbc32506952dd633e873f0d352dce07680eb0bc52dc613282d896df098c1584b6d8062098c137810896d7113c22985e296d300c409f8068804715541b68022864f0114193838306912d9e02181fb03fa06f25b2c61703fe1622111c02f04460e9c04a40238086008a5b1c0e902112d86074813f0211008e0df802306992d7e022836d00d12afe2e285c9157d2d7630985f50bc50886110809096b7024404985a3044d0246017809096b30c541888af096a7010c0ee81c08003002c002800100a60ce432e86d98e7a1b62200c40100d11a5e2dd86348303183c1bf814b0302196c35f87030bab0b4c2ea849083031a5c3708b53030115b630885990c4915a62b4856d0bae0b3c39a873b0d852d5e3a686be8817185420c849a880b1014030840a96ab185c0ff82f905b92d4e28b839896a318442d083010c492d3e2ff85e2969b167c3144b4b866a1502360c7450d812d261b98566968f1d143914b458c2618e25a1c4c30935) (ReplayFast.packedGroup 6 0x64a22ec45d01e6047a67fc0ef17010af60e88299057933f61eb834899f7071c0ca81a499f307b40f2853c99ef316407f4b75830e2dd407f432586ce0f5c1924cf5805a0d745d54cf380de0272389c71312ae05744af4cf1854a06fa677cbab0d0203fa676c0c919d701c40544ce9874a024a673c01500aa024a672c07101591b1636b86c505a5338e09a80e70211338600c809299bf0f341a54cdd8252043a66dc6d50d1933661e88c7299af16843114cd5837e0902331c66308e51bfe15f86ff08e9334e60a8cd18b3a14ea232c67d0201117e22f84650bc5333e0ef81be982b065c0d6499381a602424b7c993053a25ba2acc55d182a1562562c54103ce14ea51ecad3158a0a7451e4ccd82822d8a1d8c0d90761332e1c284bd093d33262098492998f17ec662c4170bc525165bd84ad12891ca629a8728998704dc08f4cc18b860f0a5eac66117a932fe0de82ae8baf1b5c2eb463b89c218ea65ec2ff0c4d32ee13185e28f4707d43d14cb98bfa178a65bc197037532d62ee828a996714e421d464b8b3a192a658c405081e033c1f3469582d21a5235bc23503650c9e1a68349064e1ada657c0f301e2178a369c071019202440498c7301520e0c2de88d88cf31b4c33c43b781c204021d7c3b70af60eba1d5c3ab073e1622656c0fd057a1af43414c9386a60c8407f8c9306591aa614e8545036d06d62a281b5067e1b4c354454d804e030432943d98a9a0f641a54cab8aa2115c1a64ca9817a009c01c80e10cba329633e8ca4994f0ddc2074ca582da03fa651c0e302b203fa089c051009a0ef419c81130da61a421f2c32106590f7e1ef83e48cdf0cb4365866e9943159c64fc063090d327606d840e993701742434c9981aa103264bcc1917760d3a205c385081532562ed8438876715dc2c083b291b3168c46c4c938d961a12648c145090d323e033805f081932361ac8660991717e431b43a78af6161c11342b3873a0e9c2c442ad856617741564c89826603842238110885310a42f14c7f824e038407f8c7f013d321e1e680ac990b03d403982d702ad320e38c85d6990309bc13482ca98ff19fc33a4c7d81ea178a63dc0e101fd0a8e15482a30bc531e6071816101fd1c3e33b870e98ef01cc0494c758916039203fc07f02a11a56035809f011619a433940a180d60282072c0e5029a043c345869498e701c406480aa98e301d4637c0d501252e6e5cd86b698db12b425887d698d704a463280e50cea1a2c0874bb1806a2ec2634c41b0875319e05c80b715553196037809e939f031405d89ce960b0d841ad8b048e770d9c39d4c63832a0682630c0610325317e068809898bb04dc0904c5b819602ba62cc67d0d111ade2da858884fb1adc13e4c578b72312a62ac26b1892312a629c2db05ba17742c1863498a3081416f4c4f97561bf423a4c4d81de047a47ec72f037a006c0a848f991fa0fac47c4c4b8bf218d2624c58305bd311e2da85fb068e1562392c2f918450bee17d87250c4931162fc869698870bfc3124c4184da06f261fc1fb048923660fd858891ab23541f588d88ddf0e042d883c48d6b1ad4377457f8c6e2d142ee857e987b164c48c4c1385ee2d142c18b6097ef17a460949458b262fda49ec1350239192e0d5853c8c83190432589448e831d04325863d12811d064a286411279199e3338740987722544428c398c96224a5d6cbad030930de3308674986b04ec09043b181a20ec2473cc3511ce0b944814c3585e60bb44654c33870613ba618c05f00c6064a392c5770afa1c92617cc2f05e60bbc4594c2f91ce0bd44514c2d86f2159a615c05d081d30a609b811c984f06ac612c59d0a81308e0ff82d8984309942f14c1f80f602c2105c2090416106a60ec07501212d6e1c28b5a98370bdc5b04b43968615ec5bf4c198bea16cc31d4bf3883210da0cdc19b03590c961928348899313245f94c17882e10da60ac1e10375304e179861e98232e142604c0f865a1b2c0294c0d8b32188a605c4c30c4d30262cc853a980f17dc31b4c0583da159a601c245048e080c0df4c0188961bc43834bff827e04225fec07901612fee5b9810897f3197c35a824e97ef2de430f4aa5950a18145524bf582221a1c3294ba38b362e8a5f9c59f0c45134603c80aa84ab095412980688983129c1bf84d0881713042054bf18b762d125f7c59b066a14ea5f3c5f70d2d0b460fb82d097c30bec2b64bd38b322df25ddc5b916890b46176861f17760b425e8c0cf015d2f1637587089773167c3124bb78b7218ca5d3c451090d2e262028b838b3e132c3114b7b882612b4246c37f09192d6e25e849a939316e4272863a8e9b0e04246425984b2095c034474383d6159a39fc5b90c751ba637486f108951cf606680ae87bf16041ef473b864a0d32385c60d0e15060625781808e470dec39147398c1a2dea39bc03f17dd1cc600a8bd08e5f09bc4e446f38a6a1bca2eac37f0ba91cae4e08bc48ad700bc5ad45698ad615a2394c5f1176d1c9e30a87428e4b184c5d3471f82e22f9a389c16f17c11c4601c8bd289a3183426845ab8b562e22380c30717050b4630782d081fb00a407e45478a6a151a0d1c02b0345069601581a4834300ac0d0432d805a0cb2197c02d065d0236013808c8113009c044408b804e022a088c0390221043e01c810e822b00e408a41138072)) (q (ReplayFast.packedGroup 6 0x40c57c8051024e037c190832f054e1b425b9c0df0cf60a9e3438d048207071c0818a1306f214e457982a70573005c00980b300d2051c57582a985322bc2153c321024e00e401480490551071e1a980508207284c0938039005201240818af906f214e45798321038e112457e82a70553014c365832e854f006400b8013016601a40a28aa9018a02dc57b89d707a202aa0e3c11306f200e402480df002e004c088868d175602cc5e3806882270de401c804901be051c68c8d43016611045fa41039902014629c8af2809b049c01c804900320ddc1b98af715e615346838998809301441548a45038e2bac0ec8aff00920db41bc837315ea2be4579804d1426353415c8c80809b0aa452281c715d6076457f804906da2bd41bc8af9088e0dcc579832106ee2bdc03081cb15ae014402681c501be006400f894d16e6154c0df829502221a3408986cd13ae0ce41dc80aa8093071c57581d915fe074456481cb15ae0aa45228051009a01240e280df003e00844a682a701d203b45b98a7b0aa6155c0df822d052a17fc1a685370a722bd45798321021a1a2434686cf0cee0cb4679839113ae08ec691899904520e4c0d68af70206033c68c4c818642322466d832e8df7051401742a7838e0a9c2a7c26905190a9e00b8013003e006420d8a13038e2bac0ec8aff03a22b240e58ad7038a25340d685370a7210ec21e862f0a9e08a437d81bf04de178c2ff82a719360eaa37dc62f038e2bac0e88ac903b22bfc29c8af3002e004c00f80190836072c56b8051129a150c2aa855315ea178c19080f5065e29ec36886cb0db21a1419e8ca3088232445544557803e06ec0de826f1971153e00f8b6703f6154c0dd826f0bc50eae10a83ab01250a9e2a78566838f071c57f81d31592007c0e28557035a167415381cd15ae06ec0fd822917de0064165805d0125155e0e282a7003e071c57f81cd15ae06fc0e98ac9002e004c00c841b00a2013406f894d04e609a4082827f198e284c2ab810115ea19ec34086d50df62be40a3862f090e01841b8837515e62bdc190832d072234a427c46fb8d0e0aa4522804d01be34120e3c0170026007c00c841b054e0714010894d1902284c37d8af506da351456b81c71592351c13f8cab1965351e6a48cb2990304146a546fb854e0aa452281c5190209cc6a48af9088e07141538051009a01246a48af90596050c37d8aa8990303ec15382a9148a01340e280df020219ec3438d4715e632046828af89903051c6a48c810a720a426a3c0df009a040434086d500a2351a6a6c32100a201341db86810daa0cba6a5c13f059535260a382ca9a8b15540df46fb8a2a1bec0c545018a26140457b8afd06d20f2c1a44d3f83762b5a153cd451592071c56b82a71a7d351614a82a9148a013406f80211a7e17f415385ff15ae073457f8d4315f2351457a844702221a2436780510a722bcc6a3c321065d35161b6834c9a87051c1bc8d418c5e121a69fc26f129a10742f14cd18c0611d233fccd103590f960b0899901a20aae1d48092855325341f282ab15d60aa465742ab87ca25340e58ad7055632ba1f2c1c50cfe2bac09c83e505952f2600b801306de2f2269ec32d133234ee1c88d3781a2024a61fc441024119fe0e2801f129a072c0ec8ad715fe06fc2a98cae88cb1a6c33e8ca287cb0f944a684650bfa32ba232c13907ca03cc4a6846515ae071c69d8ac888cb09cc0738a1301de29ec026804901be119469b8aa888cb071409c80e71a7a2bfc1f2855515ea007c2db81bb0a8609cc5098051009a037c00c867f019602ac09083b908820cfc23286da8cff08b40738a1301de29ec026804901be00644eb8c3f19e619d433f80fd02c2266406880909a7b0f94079894d03a607340ec8ac915ae2bac15281391a7709fc2fd812087cb071400f83e515fe07340ec8ad719e22baa69cc0ab13ad0f9613980e7142607141f285669a6f056407e867d0d3606121f2c051009a037c00c806106da0ddc1b98af515ee2bcc08086810daa0f94387c391072613e6049899889bf06fc56b448b81760efc27c848b013e1c3c26f4d35988a16ec5e18ccf048134ce0608393011534c6036808a9a5f0d5419c4bdb82522f6c0874d2d83da01a2695c419094134a61ca839315f6349e2178af298af13bc62b84f09a4b1b4c4eb4d2380e203240494d218746024a317c62f0635347e1dc83cd15ea0c842248338992f122c0b487948c5f0c5c241847b090a18bc5228191023e04841628d188eff106424e462f8a56148457e848308f6121464b81ed180a30645ac81910c5e1df63bf877d00d1325e57b8afd15fe170c5ac862f10ea225c2248c9715e934761ba852b090d346e039856a991b00f46464d198026005c034401180220054034427f84fe178a2a5c7330e2a152a68bc375079611441a44c0f807a0c84607455b8b6a156a651c12f1945345603a80770b11001e014818d0d361a7433e8661000e03fa689c3bf013d30560ed8c149a230ef404f4cef805233ba687c02902660d846774d0d8642151419d408d80d60e4c0464d0b898e189a237c0c901210f4e20b846e805f00bc068806887930f241e9858899d70f7c1c183dd076616f46754bb789da2eda684c0e302ca324a683c35100c21b441f2839101253416223810e9a07038c13c80fc8df71bec2394d018a3a) (ReplayFast.packedGroup 6 0x2b2402689990582045c06f804919de0d4407f867d0d3619ec3438af900462bcc694842f15ee2bec04a8aa90a1e0632011c35101be00844a6835306b62bd457b8cab012a32bc5548a45004633742208d428583045c06f804919de0d4407f86830d7a1a043368017002600844a6808b00da01ac53d89d701de03dc07a8a450bc60b0457c8cab15ea0d5457b80cf00d2051c5758279057b0af457842c181be0124677835101fe00846878b7315ee2bd41e685510695045e01c81171489069e34186bd0581060e1bc86fa810b03541d28c710ad5013650980290092037c00c804d064e29140938085155205640b6817114f6266457d80f701ea069c57c818315ea0ffc240836106ba2bdc57983a118dd120609380390052012406f802117561a7c3468cdd088214040c543ff8166031463b83a515ed060e01c8357088e3414346869117561b7c0c18472834f2aa409380390052012406f8019085e2bcc0d38af506a60ffc049805d01662eac317868d090e110466e43ff86a60e441d28c0f018a2bda0d3c94d0042068665585e2810b284c0268327148a049c0288ac9005201244a681a114f603dc07a83ff133205ec57d80851a3202cc06c8af7034e2be429384871a5210bc2f18af308ae0d6c6078af4834f036457b80b3024e00e4014804900420d842888663088211142238afd15ea147424a834d178613c2042ca1300a201341938a4507fe26640bd8afb024e00e456480290092037c02e814502862be4575827902021a0435081a7009202145d58cf506c22bcc57b822b874214a42074225844a15f411543ff824e2b2402480df0032005c00f802f01a202440a281430ad6083457c8aeb03f609e4080867b0d021a1c3508c6315ae06ec5b382950aaa322457a41a1864e291409380490032005c0b0816513322bec01780d10122024c1d283e5028a050c106839115ee2bcc5758b0504f20edc34086a10daa0684006832c864f005c0778a7b02b205845548999026e00ba026c06106a20db41bb837906e62bd457b8af915e604cc02680ad148901361bc8af906e62bcc1b68af506420ddc57b835100c20064223804d0db234bc089c3b9077a34e2056c029009200644a680ef14f605844cc86d30126275c1c8848080a3284c01480490032005c4a68051148a03bc53d80ad02262aa409b832707fe05840b2899915f600bc06886d301260e941f2836d13ae0e4457b8af315ea120605d8c0e87ff284c0288a45064e045c0898aa9026e02b402480df0032005c009853919de2bcc059806916be0ddc57a8af7192603041c884f8864f25340998131038f2be45758caf08b6350a08bc01f004200f401d832715ea2b5c08d836d0aaa0d32089ca1300a229140778a7b02b204bc056804901be005c009801f129a044c0e38af706ee01a408b832719de02f405b83d99a4a2662193c03d00762bd46a28ad6838f014452280ef14f6284c062827f15f204ec1bc81c684ff03140ac812f01be09fa089ca1300a229140778a7b02b204bc05680df00c20174059811315ee071c57c827f8a262dd20e3ca1300a229140778a7b02b204bc056804901be18bc6778487007a116457a4113816603bc53d8159025e012406f80cf13ae00dc67740ad80a229140108351038e2bd429c8af306ba0d6c57c8af70276116468c808d86920ffc24340519426012406f801900260084085812700a22bd41b6853915e602341ae835b15f22bdc68b8afd012a2aa40898b5f028e0f6434786a704fe275c1e6834b015a150c2aa822d15ae2fac0dc427f824e0d7457c801301be00841ad8af71a2e2bf41b680951552044c5af83d90d1a19dc655804b129a09fc1dc8c6514f60ace07b8c7c84ff004c5af836d00420aca089c35b15ee012c09380cf01aa275c4cc816d00d6329434d86730d12061c04f84d719b902560a280d91a3102360288af50a722bcc1b68a13024e00e40148049002e007c010809519560c9c02e80b30ca61984343866b0226008c554802f01b2032c4cc8af713ae0234106854f0359044e00c80170026007c4a681131a860a545f6827f05950c9e093803900520124009802116be0f64346832717550f660a28aa9028e008e06f810b19ba0434220829500462faa193c14515520db406280b715ee275c1e682b386921204206409580a22bd429c8af306da284c00f8af9012a06b41598aeb07b214dc1b68127007200a402480df003200844a68bc706621b4436786cb0d0e1be432e8685076e2fd410a8093064e110408882bb08e92fd64cc8229018202d40fd8af7190e275a5e3c36d0072012400c8391012626641c98af708120f2c1e68afd13ae13fc22280b50cc50f6609380390052012406f80170166194c0298bab19de1a1c36f86cb0d020cc41db8bf5155205b44cc80d515ee043428982bb08f10ace00f81ad024e00e401480490566194c02986870d960cc41c883d900ba2f1a5fac05d005e03644cc839315ed2f1e09380df021a0a5416543d9824e012400c801316be024c0a1899919522aa2159c36d002600844a680b316be050c55480bd018a02dc4cc8af713ae08541e683d903570acc20440959426014457a853915e6049c01c802900920064009827304d206ac1db828d0d021b545d5833101660e445af80950286266405e8aa88207006400b8013003e31a2028ca13038e))) (q (q (ReplayFast.packedGroup 6 0x13450980190372019416089990556063457d42c1801e2bfc0008af902862bac304803906ca013450980290092030462741b986ca01240dc42b98c0611da0e3caff15f20d940e3408d948a0064046806106d20d9c57b8af30e1e088c0008af9142600e40078aff06ca01340148049047b19743678330837300e401481b9047a2aa20dcc0c5037108f601c80290446198c27a8192844725340d5c0c1058102365228039001e2bfc0008af906ca013450980290092005c009808d0882071c55481ab009a1c4450941c78052012400c815902da05c415e8a7b13322bec57b83ff0373144c33141ab8d1a1a445d586df016606ac034418d8072003c57f800115f20d940268a130052012406f8019002e007c4a6817b13321b4c01780d113ae050c048809315d6182423a86f70dfa1a1c5d5811101760a540e38af70b6e06ec1ce88d8811b291404680210072003c57f800115f20d940268a130052012400c801700261a343488bab0dbe02cc034818b15fa11140c68af7057a2aa40d5c14315d6182423a418d86ca031427e8aa908ee050c3048aea83170d241e58cfd02772bdc051c0bb13ad023601083490772291401c800f15fe000457c8365009a284c014804901be007c087810d088a0a5457e83cb19fa2bdc4eb80bb0ca619c4051822d0376022656b829d15e10006026800f15fe284c014804901be007c010894d00022aa40448af506d6023457b80c506c604ec193816d148a266401c86530ce21a1c087810d08820a541a483b9031606ec11680a31a49062e5f581471a8104ee0078aff011a2bdc1b18001155203140448af506d6013450980290092008409d83490772063452280ef14f6062c4eb8037186e31920c6c0c50092037c01c8cee8277031422c8451148a2bf4282813a83172aa40628a13005201241eb8afd0a0a1d445ea413b80722f52046c08915ea0dac0008017002602340678069028e0c62046ca1300022aa40448af506d6013400b801313ae02340348147063d02360468a4501aa266403580b70042006415e836b01be31fc1dc8349088203f667b8cdc811b01741b5802108b20232044c001155201340078aff1426012406f8019007a0d640448af706ea0af407e8a450276063468c40fd8032284c0008aa901122bdc15e8375009a003c57f804901be005c009801f129a062c05980bd057202dc0348999021a275c0a3868f0d122bac353867d01fa09cc13c8ac9044606b410a83c919ca08b40d5823d037106ae1ba81aa83170004554808915ee0064509818b057b05b40b8899915f6035467441b995ae15140dc418b807a01240078aff06b20134509802900022eb45544089942601340008aa9001e2bfc06280290092323434e800115520314026851703150006026800f15fe012400b8013028a025457b83630112291401c82bd15ea000457e8521064a00bc03489990166032c2a689d70ce20ef4035809e864b05146304001857a2bd40448a450072003c57f809515ee0d8c0a2804d142600a4024894d08920eec000837115e60c8419c86d90647194c2a682c181760f62000c3bb089200e40248017002600bc03489990166032c2a6800113ae19c468842bd8112291401c800f15fe025457b8363028a0134024801700260dac0178069133202cc065854d13ae19c403582111a262bf2108c36b028a114429084868113051400b80ef01e629ec0448af506d611640178999090e149c2908afb093a325c57e4089801e2bfc04a8af706c605140268a130092037c00b8013007a02245798371064e01a40c6c0b319dd022601e80ef14f60d8c0148049011226640b0806d01822f5c699408981de29ec0a2801901a234ec6848afb00a3149c0c9404d94260494027812f024e04cc5548a4515f203bc53d804d13320584036808915e6045c57a832100a22bdc04ac3750129045e1b58022811303c44a683710852116c6a04051872619bc699404d9426049c522813115d604cc57c812f1552011c0278125001e2bfc00c8017003e0344017836b06e20dd457a8af315ee044c69d804d0db21bb42e183fa809b0c84686833b15ae150c678400f9426005c007804d025e04cc554818315f101360078117009a01445648a130052012406f80170026022457c8379031a01a46a080b30192035422089d715ee33dc3888a4501de116453d8af500de0d5461b8d10831b037c09d8147148a2bac13c80fd0d061af415e4089801e013450980df01fe1a0436a818d07220224579835d0661071e09b814317d50636509804d022e003c670804901be02cc06a8d0f15ed022606f80ff0d0a1b7c08b8049002e0ea41d18afb15ee343c1b080bb0a1202cc06289d708e62ec45548441026e2914222844715fa0c9457a402388b23502007ca13129a003c09381330262071c522400f9332013450980df002e004c07f800f016602f406080b515522bdc4eb8377012a01a457c81370112008c57a408996e62912011c019079a02aa007c999009a037c50980ff0d0219b433d8687022e014456480290092006400b8013003e00844a5894d19de0d44160802308e2343c1ae835715ee2bd420d8439094a063465785e3148a03d41378a7b1a8a01b456b8089032a0844007837d072e1b8c1918415021d06364a685dd0aa20d341a5845f07720f3452289d700d631fa011ca1300a2) (ReplayFast.packedGroup 6 0x2e01480390002012406f800f04461c445d5868906c619f457f81e703da002a025c00100be00644a6816501220eac57d403784f2318c106809080172bac56482790201002601c8049004204a40048a7b01ee03d40748a130052002c57b80c500062eac007c68d0e21002e0048a7b01d2284c09480df00320af407e4009825200e406f8cdd0d121a34343867d0d9a1a6400789d7001200dc57b806d0096022c1dc83d1079a023457e8af515e60ce4026800b18ea2bea045c0bd133204a40458188811b0f4468f8afc811713d4000805f00ce101c1d2850f15f501b601b8af7007204a406f8cdd0d1a002400789d70d1219f4334800100922f6c27a806d15e600b45d5835315ea0f34647406d89ea000402f8067009a2bec27d8afd07a2101c1c883a31a622662026c4351946284a01bc0390252037c66e868d001201240628bdb0a26143457c8afb1a4e004e016835b17550026000805f00920064010815902b6057c509899915f603ac076800901262bcc1d2802d15ee0314009400f81be337434681290072000402f80490032008405b800f02b2056c0af8a1313322bec07580ed0012024c57983a5005a2bdc009c0031755003e05b8c6b0772037c66e868d0cee1a243678669025200e4000805f00ce01240108bdb001e13d457e800715ea0d242288af90a2633d42858af715e62bec1d08406800f13d4037805f00ce001c57b84070722022c4cc83a315e60c841a9832c801f01bc05b812918d603942698bda8013057c1558afa8003000418d400780de3442001c35106c60d5457f8af5129a0d840d08af88003000407680eb002e00844a6813d000e2bdc0018d19005e2664004836306c20d5457f8af903422bd2004c0e914f6039c52280cb13ae01b401380b3007201240078af5077a3444004867515f61984096843115f1003e0748a7b01ce291401380390092037c010800f15f204b432986710d0e319408783b908820d22007c0e914f6084457e83bf001210c457d4009872a1a52001c00315f20de41b88001003e0414002c67f0a7d000e1a88061000e2bdc000813d01ce291401c8049004204b40018af506da0d9c57f8af3005a0014220844515fa062c5d586fd0c06064c27a8478800b00b40738a45025a00e402480df021e1a341118baa800700040738a45025a001c57b80df000a000c15380e7148a04b41a88008800b00040038af7001e2bcc1b98aff01ce2914223812d06a2018401c80490032001437b854d13320aac57d85090571003e0738a45088e0d4403080190642003c36c81130671003e01680e7148a04b4004c039009225341914007800204f40738a45002e004c04a80d917922be40348af3025a0d441bb836915fe2bd42238321000a1b4419740058002039c52280df003e1b64343833d02220a5405040018092037c00c80170026284c014800f15fe01340008af906ca02340778a7b0146001c09b800515ee03645e4806915e60da457a803d181e33bc1c8816109f1001600380a3011a03bc53d800f15fe000457c8365009a284c014804900322534002832702c20594030899915f634dc36982ab0722275c5798037047900160468007026e028c0078aff00022be41b2804d1426012406f8019002e004c67780ff007a00dc00280090d022bd44eb866d0daa032c034836715e634cc69e4007814602340778a7b001e2bfc0008af906ca01345098049155205640678af70a26001a067ca13011a03bc53d8aa902b2028c0078aff00022be41b2804d0092037c0d5836f19de005c0098021007a00dc57a89d7079a033c1a4811900d106ae04680f3000210ea09dc0c5016e02f457b89d719b22662051c0a315ea02cc046800f15fe000457c8365009a284c06f8017002604ec0348327027204dc5758aa90c12031405b80bd031a2bdc4eb89990886336457e413b929a04ec0d58af6827701940518af5011a03bc53d800f15fe000457c8365009a284c0248019003e0dbc57983210276266468386d904560cf42a280a115ae0a541528aeb0c121bfa115c019142601340008af9001e2bfc1b2808d01de29ec0518af5064204ec4cc80b308862bf466c89d7016e2aa42918192827702cc05a8c7913ae19ec05586d907720f4419c844315f9028e059808d003204ec08c8d1906d20d0457b80ab014504ee04680ef14f6013450980df129a08ac07f8c79064e26643698369027508ae059808d001e2bfc0008af906ca013400b801300421a1436f822b15e60d9c0348139026e2bac55486090a0211e2115c08d01de29ec0008af9142600841158aa904fe02dc57b89d706d20f341a4422b8d021b5404680b3001e2bfc0008af906ca006409b8d1906d22bdc06089991a760cc20e3c461031502360078aff00022be41b2804d1426012406f8021148a00e40468cef038e1104222844715fa2bd40c5c18b06d22bdc06080bb1332275c1eb8c72838f0d94301818d81fe2f6423a40a18a86151426f408d948a00e40078aff00022be41b2804d142600a402480df003e023457a8447038e2aa41158af3031a02cc06880cb01b23234329899913ae2bdc33a86d90d0e0ef4050833f022208b42a282951a7d08ae0008af9088e003c57f8365009a0c8419786cf0df233420c6ca130032063457b836f1a4226640bd822b15f506e61d0840e831b003c57f800115f2)) (q (ReplayFast.packedGroup 6 0xde465040df84c2037a08ac4a918d9044e32686408223051468e4103820a040a086c5ad0e5102ee05d8c668203031c4e740ff824e1c42064c60f0e0102b606480ac81fb01c423740f783b632da072c36716e1037e0fa8309059d0226134808881b71b2416940cf83d20552066c0d5013102b60388c730b7a02a2051c039025a1982050c5bd07c1027e069800c812b05140c9408d8aee160c113408b81b2103a044c2670049021606d840880db185c61040538ae615bc37587190786170c2a3404f819a1cda026c37b072d012e5fb825d0ccd01260308c9a808f091c2c1823e807b138c27288648077190c49f403784d61c92015c4250935008e1618b6e80270344006c0730121002e1008080800f279459d83bd1671000e0938c7a8003001c220800100ce018c015800306ae008c57a4003800e002c0018a4501ce284c00080630092037c0068af508862bf400980ff0d061af461f8295058a2bac15f8cad0c0609e457f81e71591004e0018a4501ce284c0778a7b000205640b28aa915f61474618400d80420004033800708820d240018a45069a150c2da800b01ce284c02480df001a2bfc00981e500962bac07f86090d021b742b14013800629140068aff0002002c0738a130092037c564801303be2bac3048279034e0402009c00100ce00840038441069a000c5228063002617f4090400d8042000c522800100ce001c220834d129a154465740078016000c52280e71426000406f800715ea008c01b8aff03ce07b40068ac915d62be413c81010d0a1b7c3038474806f00f45798047006e2be40038af50046002c0018a4501ce284c014800100be019c02480df004203fc0c686810d0a182436f8aeb08e6077c27a8ad700762eac0e38afd09fa13dc57b81b915f5011e0018a4501ce284c0778a7b0002017c00c816502c22bec1558998807b00dc0018a4501ce0cac079843a806f001c0068af48047000c522800100c6019c01b8aff06ca008c57c40378006291400580e71426000406f81e103ce07b456b8ac915d609e408086810d4233ea006c003148a000403180670045001e0018a450002018c033894d000e0d5c57c8d4108b632ba003c00b000629140738a1301de29ec000805f0032001c56b81db001a05640b2816115522bec4cc83e5010a2bcc0568af6801b000c52280e7142600040038ad703be2bac0ed8ac904f2002c0778a7b0092340c33d86810db21a8401b8afd001a000402f801907720f0469c4037800629140738a130052012401e800b0002001c56b81db1592077c57580ef14f6340c3408bab00be006409d8aa9006e044c0268af6806f000c52280e71426012434086a10cf61b64000800715ae077c57581db159209e4006c339001a0692003c03715d6002c0018a4501ce284c00080df008e079c56482790202000402381e71592065401b8aeb000e275c02f8019015208b4024867b0d4a06cc14b8af0808f00dc00389d70002017c00c80ab015216f41dc81af15fe07bc2a2833f0db619f4023804b800629140738a1301de29ec0b0804b1331011e0058003148a039c50980df01fd00de00389d70032000402f80a9045a02ac1dc804903ca07b45648aff032a06d2003c003148a039c50980ef14f6000402f8019006e0ee408983c115ee2bf40038159008e2aa2003c003148a03bc53d803d0016039c5098029000201240268aa9016e2eac33080530d3e19ac33a86cb000e061a026c0010a4630c201bc003148a00f400580e7142600a402480df006e003419c86db0db219f432980b701762aa457b80ff008f000c52280e7142603bc53d800100c6017c0b281930a522bea01bc03d0016000c52280e7142600a40778a7b0002017c0248019009a0cfc19c854506422bfc57981e703da2b2457580471756197c34086a31a0600dc0b08998808f000402f8019017602d4023404d800629140778a7b00de00f400580e7142600a4000805f0092037c00c86db0db219443298321017602d4579804795ee34844cc400b800629140738a1301de29ec000806300be019c0248019009e011c099813115f22bac0ef811703ca07b456b8af515922bfc2a281951a82110422a8afd0016275c03783c1013e19e419f400b815602a41dc822d0369000e000806300ce000c220800b025a00aa005c003088200040338063001600ae6a08af880270d242ad834c8017000c22080390002019c02480df0042111c2228af515fa0d240c583cb15ee0d840058a7b01d2284c0148bab0d1a043400981df0111004e5758003088a2bf42238af500420004033844106920f2c57b8361009200e40c5800b14f603a4509802917561a3406f82a90219002e001844515fa111c57a80210002019c220834907962bdc1b08cfd13ae0ee40c580390216012406f8c650cea1a2c330810d00562b240f281db17d500262cd8b4a80070c5c0048aa916b200040ef8ad703ca2b240ca81ed15fe000c033804900420a74005868f0d4e06dc35486b70a862bd466f89d68017037c08a400380122aa400080df15ee000c0278127025604b45098aeb15f2077c56b800b16b20a7408a400b8002017c00c86890d9e10cc579870f0661000e01c800100be012406f80190042002c50980eb01da000c111810f0d1a1a4434380130dbe1534579899905562bec2198af90a1211ca007c00d0345) (q (ReplayFast.packedGroup 6 0x198e1fb83ed11f5196e3ed84b112290eee0f982e90426196c1dd44dd8bee1372019c76d00661de432487728cc3193432fc649110d19763268c388ca317e45ee464182da05644b9423783ee08da31dc1b1093906ce30681b28943106425d84a08c5f281c4c6816114d918b62f0843c8c3f176c21e433194120cc4537460992be28040ad89f08b6f010c01f85870b02092215cc6430ee9003e00782b88b63171c1b18bf88b571cfc60c834e8b3707741564595979e06122b9c42b0bc515c62fc89c88adf193c3e6456b85b2054a2b1c14500a1156e0f68bb08ab307b45b4455581a202522a8c511110d04de09b81928a9f180c44944d98772136419e454d8a9a243c258890c8a9b12bc25c89268a5714ac06c80948a97147429084388a9303440c944a786ea121a08ac115094e12ac257891a894f04543fc84a70fb9151609e81928a870e9406644b38fea12cc3ea453d896a12dc48b40b581a20df2035c0b500d5093e06385c9049d14e601f8043049114de3248896859f0b3c3d045138a260bcc172890a8a27201c17387d28a1f2ffc2628ce08a17077418e4509900a192440343658c7a18fc44941138a1600ee08983650a1200ea089c113110d142e28588870c8e224a285c6450075142632789468227044c4a4427d84fa187a1c4c2df169d068e0a9814f0832006c0d1429f87120a7a1c1c5b907060f9a193c5b30bea0c9a1eec36b06ea0f72280c4e517e113f625d877e84db17fc13685e281cf039c49e447584ca11d227cc745093913de09c8c4c846f16bc11b44df8b2a0bd430f44dd89c618da25fc381080e2f141e2429f8b720f9a0aac30704c22e2c1dd829f04960b840aa42a988260aa224ec5f109390dce2f9837289532f0c0de449381b2064a11bc307077606c4358823683f707ec24944a383da0b2a24ec5ad170d125e25c859317ed124e2dd8bbe891716b419b85350cca2d1c5c686e719820432240c4e10c6d11e6251851d094111de45e83091181042e085844c865f07dc197447585ee0b6a239c827049a206a237c5b907b911861ee845f86d60d3222cc38909d6126a214c5ff08d504c60f9813086ef0ddc696412b895e165c043812a884b12c4203406b80d602720abc5e30566125c0ab4423843a027a210c13d16c5105600c805d0211101e20984db0e99100e26d8944865b0dfc36b42b986be0cb210cc16d057108261048218809717a4025440185ca0ba4453437384c20dcc1dd43ff897e188c27085770af60fee31d85db09350fce2c0849a87cb2d142bb862487b307dc3d142d38e0e1c3439a8bc10ae20b4a1ebc4e116b50f3603283cc87a30c1c41140338b3200ca1e6c05d08110f26448855f11290eee1308bde876b15ec31443ad87e60f0a1d5c58107690ea61fb88d083fb0dc421e40df81be07f2153c2a711460b943d942a785c60ba43de40df81be15b2072c0e508d5037e06f81fd8c7a190c44a418d8abe043206fc64505c20c0417f80df0b9a179c60684c3098e063206fc3010c861914170839703fa2f4c2e8892d115e1fdc06f8b830d8e246432b84af029607d4307837f0b2e0ea20c6c2610f76228446f8b83029607d406f88d30d8e12bc1bf85970cae0a9c0c643a983660a9e316848e83fb190c32283090bde09845e9892d0fee2e0c0a5891903fa12bc1534397898630321cac05f00ba0b2a18fc14b10f50a1e143831e8727017412d438d868a0ca201dc3650076250a1bec143032509f613e874686e706c436186b9053d0da600f814e8193157c0648bcd0d7d0d9e02381e118050d96324874086c3190c3fd435d80e634da1acc2ff0ad90d5e2c3824486ab098c16182ae865f0e0419742298bf2084631a86370b7213ba0d2c5830451068e0d181a5093506d60d681b50421065629a819486a7246c49483ed127d0d2e1a588d285bf09b416f43038b420c0c312434b91c60fb446b42818bee178a0d3c2810bc504d609a81a686930d1c2fd85b50ab10d0629a85af03621ab219fc1db03790cf6445887b09ba21a219dc6130b762e9219cc17912e100d62cc8540806700d40198540823714d42d683810dad03e608d842101f1042e08581af05690cc60b0898e865f16c436b4327808601142ae4325836216aa191c19703790c862d3855f0bd61522026c3ed00990b7e137802485ab077c02342cf8296220a0cfc267033d07f630787070e1a1cd45e0857105a9067e0fe819e8583138466542bf877e2bb2109c0870b2e084a15eca27135605b455a42b982f205ec55a42a98702124a153c37f09210a9668a809284d3034c04c42478aee16041d6423f847e091c0b8826884ff00745cb4269848e0594531424793da057c4fe423f955a285c0ac8a7e847b287c5438161134508ae0ef81bc844f0354006422384822ddc124421984e2062416f42118ace14f20e3cac50ace14ea0dac1b500ce0dcc0e341ef80c2017c2b381c7835a14f20dcc7210a7a2d242a041b78b3a086429e854106e61d0a0dac541158a06b20d9c37f0aea1b5c5e087090ba906ae0398096835304e408f41a781ce047a0d2c38f0049068e211838d0935067e0d4819e8343100c200419583ee16bc0c6c60f0d89062e5d98c4a8313006c00f815082ab0adc18b413b91fa0702099c5350a9504c61bf870a825b163c391412b86fe1ce2094c06f091504660f68c2c822f) (ReplayFast.packedGroup 6 0xd6e1d383e2805b1b6428283ed10d1009e016802706b507560cb84a883a71e5c326879e839307240ea8ac703a62bba283c71f13f2056c4b343398d92141c304833913d51c5e32089ec8e2725d40b689ee8e23019c64f470f82b2056c4b4457382ea057c4bb4283850615ca2cec59d038d1c3630985f516ba0a0e14186f68e171cec30f470182e625fa37fc98f02ce29ba237c5b9196211ba334c6690ccd1bf63c783f70f2d13ee00a814e857b13ec3cb42198f32157c3ce41a58aee06920b7c16f0dfa08644ac817f141105be15e817302de05dc4b342bd857a05c40ba895e843305f410c898e8dfb261c10c8a008df71bec553815914691bee0b8815f13f5154e2a9836b941626440b08a72869f0dac1a746f982c2262a37bc14117f5154e38f8a3502e205d44b441b98372154c0ce85e280f7006c03d8cd48ddb16ec601446594962c4c14e8adc830b11940c2450d86f22ea2150cc0906f200d205fc2a10bc502f605e80be8a0b1b6442c43a986960fc41d441c983aa07221adc35b133502f606180bc817f02f406380bf131513ee2828b3f09f62cf2282c5050a1a2d021a6c3df06d60d322aec36b174d11460a381190da211442ae466b8cd62c6452c829b15cd19ae3358a4d052e2902335c299053a2b7a1fcc299053a2b821fac5f90cd50d8e1fc83f510b10d7e34c8393090d00d62b381e700690d362dc83e307be0e1c1a641d78186031458640bb818602ea05cc0bb018e02e20eac1d7039e07540e28ad086b726cc2e389b083b328142188abc83a307641af41c983a207160e28cd3039107661ad8363160d07460e881d91599010e02181dd00d11b7633086dc809f1a5c31b86350aee013a374c04300d10d7e586835f16051b8e4b185c312d11b7e4c585c313211a4634888be8dbb226432788888db7170c524429383c607a414940c1933e170c4ce40bd818202f4062899c8183260c0608aaa8db30fdc1f88854820329cc2e18a6a817702ec08089d88daf2aac2e18aae8dab28642e18a148da30de4243424384861e1c321878a84870d943248788814b029406e4207840e01f412140b9817227420c2c12f03091616117823313850ef62e489bc807700ec36883bc898317245184003890e110407f8c59000509ee16484c0839b18542c285790c22133421783b0839726340b38a6c8393072c0e681d703922b8a0e6c1cb15aa073457741cb839607640ea8ada84ef09dc13d8ace8da313d4323803a8d9b191c44346cb8f3a021c40c46c98a0e05cc38946c78bf611aa304c16302ce2562283cbe30c11140e28185068d8b265c508816114f11b0e51c89e902c225b22b7c56f0f9d1afe3f6864f0fd51af632787f28d73104c60084068b0f13945dd4377828603641bb44598b3a16221fdc4190986116210ac5870b0613841fd41ad842a06660cc81ac8ab3178421b436d808a0db42ac4683826a1a0c07346b7995e330a358c8410576224a1c9c063072504ae1f6812a891727cc534816d12f1014e029848a8d5b2adc51581591529141e5388517153d140e281850714d51aa643e86a782962132167c2cf10a51a96033840e8d43130c5bf857b1a551a7e0b0815b14050c7e3cb831f10951a7602181e100d11a6e12a831c871b13d41c643e78af615dc01f804507cd0eee12683ba8d330184033825a8cc7198c47c88fe8cc7198c47b83f111e91a5634a85c90b8a2a8234aca7d0b862a02349c5c51615036e13081f505d2036a0d9c2e9036514e62be85770a711a46184882889ab0c2c1838846871b0e3426a8866836707d42cb81b284f32b4c589827914451a2e45a864f11711a160328c2a83fb07f421c422583d2079411242678cf60a2c13381ba8d0719e4671467f894a045448883910cfe12e41c443fd8b92031c1fe412d8a6a0cdc096467b84c60a2a2d8c1d70b610b5606782d489830c5c0f1828a8647076c19140db8982052c06d432d8c1a0cb2338c109003e06b232dc0d50811185e039814e8b670dbc204458f96f2101a205c4e1081514f62f883370b5a136c1c084130dd20f0a1c4c11507b624ba019c0330711068e01981a285bf00cc16f41a180660682044c0330111033e01980ce841700cc10544d980662e6a12ac03304a90966019825889a700cc5e5441b8066106a25fc03316bd0096019802480d300cc03444778c2e18540a9430d88ee0c3418588ea8503184c14044a98b7616cc0de4463988a12a222ec1450cb5003e0e9800e883f136c25f432f8c1a0cba1edc4ab0a790e3631584d886e70c1c1b9408187160202011c5f900450a7e20f838c84df13ac14f40f984de03e2025c60b00950eb62d483ac809b163c02641a985ea0bc43e040f3856a0abc07981a887ab2db42b943bd8c86221a0c3c5770af60f82003c447000d053652e83bd14bd02de1ed83d50b1101be03780b70cf619f433886930d3631940a684d3030d04e622a8c34823b04e422e82a3023a04842318cae809f1cf41ed804e8cf3098c33c46818772136419e84d311050dde01983768cff045469587ee8cf317fc662465b973e121a256c4ad100624dc2578920895b196c25c84ad0fe519ce0668093043e3452337c06100be159a336c5ed0b520cdc2af85478a8e1c5c1e1466b855a31041584669846608c4574466793b6275411789e0814f222c41f83091095020610380a70101))))) (q (q (q (ReplayFast.packedGroup 6 0x11c40a382270dfe30640ec8b430c11051e1b8806d0c6e322c5a2831b063a176c2bb8581028e07f4311849b090e14bc204839505ee054c0ab860886e301b45f884710222316c22e852709060dc460c8c0d0ace07845f88637168a176c2c0849b03a5108e25c84af11e1074e0ec81d307b62094324882686e3130406085c702f6306431b8b450bb6160424d81d8810b0dd4042432997e21cf216fc52f09060212148c3750cd106160c286948253170c2e48b11025227720c5c18b0c6d089e1ba85250cd106fe476864911dd062e5a285dd1891055e11f85c50aa504062928404819f1c4c0ad815912b9022604489f50a0a29aa044c0890a0a056c4b140898df22812036c06d09c204040448141086203a40848cbd0db901b603685f5019e0de43a187230a79033e03685dd0112040407480cf00fe15aa067c08908660404074814102120a2429f406d8202022421580cf00da054a067c089199a0402044c1010ae601cc04484950a3213bc0248c7713ce02442dc8b928113022438b80ce811304042b980730c2606fc24a851900921c4439d86d50556109c63b800d073e0a445e1834f0652089c211821b01121b446a4818b0bf20b7c0ab4227844e0c6a148c5b9071d02260448290844f184c64284b30c62178a0dfc227020215cc0398993019e2e0c0df851f0a42117c2e384c102e21822113c1bf0a421384080857300e6054c0a880f5044e108c611422785f20c6a067c1010ae601cc04b81bf0906148427081010ae6089c67380ce844f32143928152837f15cc08081bf0a0e0dc41ba8c990b7213ac113838f8b462d940a94371837e15cc080838f06e21c8c24381470da106fe080804918ee15ca0dec1bf188a06f22b9c5730e1a1c5e5e180088e1b2fbc2b946ff8dfe117a1fac3f5148d1b8e40c8649103515ce2b98101146e1b742b986e302011bfe060816d09811b8e4f38c0c8dab148422e45738dc614842728bc305f6146427086d508e215ca376cbc306f21d0c29e457383b206dc25681d307da15ca371c2fb0db91b7e2e185c915fd1b46368831884e309c401246d188460c72326c7690c9a1dea16bc07305ae053a080c1011786079e5f7800986f2159c0f380088cff20dc32488388c832f0c62286ec8a9b19243ce4507870a30ca259c5a3042e16221d9cacd0b862b2a1d8c64117c905d622f869509660564283415f8e3e0cc40af817512ad05f60bd817d12ed0eae5c186dc871f091c1c741798d920eac4fd817913010eae0b181670dc502ee2bb83aa817302ec05c42698b0215dc06c80d107660ec2067c31b0632034c06741158eea19243bd41018202146439c8269020214640248431022a0ce4254c09908b32d4436e42698a9a040608a86270c12040424184850a42138408a86270cfe08040e986da8403339c12c826883a71c5c25c8717095e2202080c6d5022a189c3098049040234ac22e857b0b020a940e9816f020205043684201822a189c0e981150c4e117425480490c261b6c0498099040201dc27785b908b119fe08a831a87c70f8c33f46db82ee1bfc55a43bd8b921b6a141c4a90b8d06de438864910dd04563a08483022a10ac219828302821c343a181b70a7e0a240f1867082030ef42e181010e6a26040ba8aa682031b7c080816915811d0608a84310e511cd60ad815f137d0ef61de8735153a05d44bd473582b6057c4dc43bd957a1b7c0b481008507045436a828309c213942908519077a0de429e44ad8e6a217a1dec45f0d2a171c0af842b08e21c340ec428385060452060c0c10b8a0ef2141c7110282184c141845d0bf20c7414282ca89530e2425443f58b8a2982150cc4507e9045608a84ad085e2f0c150473b80b6015c24347398f2e1c86327879c8a9b14645cf8722895b045428c86dc822b303436a811506261c8439484e109ca1824198854d07c612b41f687358c922182394cc0d0db904566068114871f187c31a41158daa11c408a85db0bea07f4391872909c2139429e838e8e5304542ed81fd0e46121c0a3831c8e47148464846d586ea147c334c685090d14f65e18c0506390456238811509c21394290851f090614f2333cca309831b542e284c08c131e74324879e8a7b2f0c18e8c05071f1a542e3845f02be07663c886090f2a1e4c29e8798822b012438081151a5611741c7809303b2074a08ac0490e0218d45e18581022e04542e3c6670b8d0f8e33483e314091c8610e82688ccf1724333470186ea103a334c6690cfd1b5e4ec85c513c5199e2e18b0e8b8f2c242e28b3c83b308fc0ec85c90b8d07662e481d88b8f19a43338a048a0f1b542e384c08663141c198467f953a28bc0ac8abc8cd305c40af89f489671a5422f84b302b2171451846678e3e0f8a1edc6690cce0f6c58044b394fa28540ac8aaa88df28bc4dc81611539117e55f86d6822b0e2408a84b30cfd0f762dc8613069a1cdc054857b003a0f7422f846e8ae72af4517816d137105de0bb85731356056c548417f82d605fc4b8417782ba05dc380471790c212c442b407b80f602aa387c70f0e4227ea320c7170c82056c4ad472182da2602364ca93145205844d646098f220fb43c741d983b214144b1815b13e914160ac816d12f50766535898b02c207621d9c42f076512a608a84b30fdd0f6e11a8ad887130f6c1c484b9096224421f1c16514d5) (ReplayFast.packedGroup 6 0x8c44e240bd85760dca059c03f008a0f7a037c84d0616208a035c01b06d100ae42e83eb10d9000e39480030dba10bc604842f082e01ac015403b868a0092001c729085e105c01d8003012a19bc2fd8bc300dd00ee394842f082e000c376831d00760464035c5fb00d501be01d806b8c22188418082ff0bc62b140cd854080071ca40018bef080a10bc20b8375181214ec29f806f099a15dc2bc857b034e139c035406f880a311c380805f082e0dd429d853f0b3a15dc2bc857b03362dac2f1806b88ae32c2013c64f001f191c44d40038e5210c420b83ab0006116c22a8101001e348c2aa81d50982117c097869502ea045c071806f0dfa1b5a007c7290006116c2178417001e025461881cd195e2e0433c826d0009003e39484310982000c20b80bd0dfe003c23b8cff05460c72007c18508bd000e3948431082e0eac0018d230aaa117c0078477038a05c45b5828108ae04041ef81d309861b72001c7290756043c218842f08fe11f422080c1004e00e426081270006025405980cb062203fc344868d0d0e19f433b81c704e6051c32981d106c61b5c03582330b8a2cc205cc1610d29000e26086ff000501c61e48898801f1ca4220810f02ea130407f868f0d121a8c36780e10166030c06281d7017a02e469180fd00e20aac1108391041a2c0c00783b281c3043c22080e0821f0ef41fa40e181c204bc2ca810e83b3190c44541d588ee05c20e9c681067a0e3443940f38bc203ca0e6c5270399046e306811a83930b142cd41c7824e0eda0e2c0f505ad06fe09e85488357076c0ea41a3870e0a7a0bec5ad0a8d031e06385b082f317a413e41718bc60acc16b415f8c8e1e820abcb83060202620a3c1c50391051614c8297148504a61188994822f199c34a41118f42190c3ce40918bb212cc048410196221a4c59f40bb8176171a050c5bd06ae028205dc4c102f60302054c30d0152242418388f281530c34464406d8aee15f41204051982a066c15740498662057c024897102f627aa024c16902ca2562016c16502f900765aa8c1d05b90026004806d17750026036801d001230640158bee801301b4004801d005a10c416f8050805b00b400484310866007403681410222012424180a9040101260a08548805b01240048431086601b400e80bb005a0b7a05dc009086201b400e805180a22fc41af405199ae1b72024c009086610c408883af003a01b460c834f028211c4194845d0626120c68581be803b051c03680090862007405d83e5028230640498c770132014400c877f02120c0c02483750cb502ee00e8009086210cc0368c19028204442a484830152167462f40a9848e2d1200ec009086210cc036801d005b02ec5a2401d80da002421884331832050400e837502221024028805f1832167429f802d050e19c2016c59d0a7e0a24338401d80da00242198c19005a18e400e402d80da0024218814108e2306401680e916c6304c042c4fb034500b606085c70efe00b2028c379022e19bc1b840498a5e0a0a016c69502d2076200ec379038d002600481e7003900ae1bc874280130144004817901a6339c04c84850906096200ec0510012034c0368c1900561cfc02480510012034c309806d005616e400e802d0ce614ba016cc1905222fc4054402b805a014400e806d00560e8c30f8636805b002402880d318ee00740368009010a14bc0168c1908e20f8c3bf81d8809301241d1861e80931c2c675402b80da14bc1d5400980a201b460c8613001200ac369834d074a089a015c00903ce0024028806d009200ac0d583c10976054a015c051003a0024024810100da3064238802b013210bc0948175084d012602484a882531434612402b80a20024080801d00da3064238866f097605d40ec400980da30640a2837500121c2c2d54009828a0dd40368051003a0f9460c8bf119da00242dc8128801305141ba806d00a200741f28409073a002401583c1001900260a2806d00a200741f28375081230640048bf119da2e0c0db8609047e171437d8156828b00740368c190a5e045c22f84c10b8e05c410c82bc82530e0c398809282030e94080402b80e6054c015814e803b00740368b450b020444028845d0a4e2e8c0a28483040100760e9805100da1174293801d00e6004c1e08153029e0e14015401d80da30640e980090222117429385c717e200741a7805119da18ac34a83dd02521e643c9879104320cdc59b41d380da30645f8801d00a233b4068814508e231dc049845d18be01dc2938cd7093e108c1bc869d03a5108e02880d118ee01b4049807708ba149c24f8c1917e20074088847107ba07621f2c04901aa14ba1eec4c10b8e059434a43c185f215fa0f3cb83098a1b72028c051028f01b460c81e680a301b40288c8b186901460368bbb00a102a602483dc803b16e4088834d019602a400e838b08c101460a3805102f20214036832918320d3c23884c7090612140dfc115084e06dc256825907da1b8c04389bb12aa0f044da417980da2fc422c835e80a301440a3808500da2fc4297835f19ae14bc36e4051828e051406b805100da051c5a285810c6e176c24d8315062630645f88c8b16a60f942bf808508e207f4648874302a6109c0bc85c30cd611bc21181be884f07641ff860886e3102429741579586274c1e08aba828f0dc4376837100da)) (q (ReplayFast.packedGroup 6 0x89c1594033805204fc18d8c310596315c2ff80330c2204f2019cbff003e04fc16580eb19c60ad42318112805300ac0a981bf0052017c01c8317060a00cc18e80d9019619045e1866f017201742fc8051171d01765e182e1012900ee1d0839b067a1502019c1bf005600a401c8317060a184402a815309e613c418e80d9019600ec33785b517320d1c2cc8c1501420f841c3838b082e00cc0dc8348807702e401d889305ba181451689af02c22a5a01dc0b9010601bc0948081048a028410180f9007500e6014805d00be06fc015815319c6042420e80eb062e0b841828b8300722d74337831d01b2032c32082a1012a1a54060831f0c9e1b2c42f409590820c34047c823111a0dcc4264039805201740df8317060a042420e805f0ce2338c27984f1045e0cbc3378b8e805306fc0158153011e0314309831d18622e7c09b809503260494066840f01d20c145e182a10ace02e4420809700520c3416e817b0d8a1b0c3108039053a03942dc80c30e6e02dc116823b018e19aa061c2dd0d860a7401c86c517860a8432081c10cd6030c063c0c715c5039627785f7082e03945f440e98ada03560a98330819b06fc1718316818b023c0df802b09e613c418e8c31173e04dc04a80c5081e0cd40a9856701720aca062cb830225025e05c80cc806b00d42a08ac500ca19c2047c5450639020e2de83cf017201ba015c153099e020c04b808f037e03f40748305042e0c445e1822b00be0e5406a8641045217e43378bb70c6a05d42d28b83018a21744428823102e21f42cb802b026108ae07481bf02af055c1824217837e03a41828309063908460a5887e837f2d4404840e9862e02d418d40918dba30ea047c1bf011e0a5c5de408f96a2338c04b82ab042e0af45ff8bc3003e006420e80eb1a6a08ac074808f01260e542fc82b4811f33b4047809107b61b744114091873e0a0427782110b72024215ec1bf06390aae0df831a819b224c16b86070555025e04b83090225025e18d82bd060a0a5c1718ce70132025c066801b003201d4606815309e6184431084d90cde05d4159c8930566221215ec31b0602044a08cc11905790cf60cc8b9081e3047c090801f01e232fa19ac417065d0cc62668389020205fa197c3470d8d0ca60198116861b1ac441a40e981d212ac25b888086171b7c59585c515ed0c265c18b5118bd0bc62d0808d1a290bae66b811285c72e0c18242df8c2200cc16581e906350b7650d89a102c22a0a16bca1d0c0628820b2ca231516059458f42d38c861b32168c64f0c86240449888b1123a10040d9429185221194528829b15c90af619a843a83a3074449a415982b218ba159c645116a24d448281d18302247a0adc5170a2a26dc0ad81d0845f184411742af8e1e0daa155c60514650a5e5c1823e8523119414c8297147d08f620b843c845f114c37b414587f2051452741cd827e128a0bfc9ab05222a420bdc23d02f605a40b2895c82f725d40bd89ee82ef1b6c0bb817f039905b65348165140505660ac896502b627da0acc16d02b225f2109c08d06b50406117821302010a9e55982a7151d0aa654789a902c22892153c15b135109de4d38a8d02b62ac213ac277141a09d450d416782ce262a14fc07302dd080614f834a818b031410042a5883210e2151cb2d088e295a14fc4f507522352148c161144d06762fc82ad05620674231413d827a2fea147ca131332058453d410b8bc2104419b85f10de22e34085418185d207d4043859703010406176810084fb13d40898be1120a193c484422f842608bc466421385de0b9417988ac8353084c0d482f3114d0966221844914a908fe04b84150131014e19b8052846b25bc4d2409b89b618342d6809a842723a417788ba836707d410986ab0e062d5c2ea410d86fe06cc17485cd021908be17282e9114907e62ed843a81370cdc29a84130e9a107c13e8709013607c438c822f0491046e11a86ee821b17442e785d304b21242051c4b1080e06c427c409d866e16b42f885350826136c1c0823f0e121c1c37587190de20f141e183ad021a112c22685c107de1584051832f023619d40fc809c85132c9c592844514a508fe26d823e850f12c4141c4130bda136c19b874d0d721c2438c86030219042e085849c835706ac147427d87022e14203404b882614d4025427384560ad20bec33702f9096630782d2847f052c154422f835e1272067c0cf045d08c6245869f131205644b0422f93fe26140b08a64844f1a5422f815b018108865a18112838b130c0e242198d42044a05cc4c101720302100c92d095e24620f3c6150af616041c282a483b7019402e840c80571b6401541d38a2a074a0eac51503a9075e2c68c3c83ab13fc53841d38a2229aa0e8c517153503a644484b110f502160748084839b261c0b48a66838f176c21b41c5876a34aa0d3c7d10f7e0b8c3db419b82be1e6a0c2c627022505c615388a905de232a094c129112d051e28988cf05da23a2097c8e70f7a1ffc17387cc82532104184884c80df01bc44b41278d22207208bc685072a1a94165410f8d323272080c2f5113d03fe17582f10f71037e44c885101be2112071c5e505a103865e182a10a160ab2062c4ab096a244a061c0c3018a08bc1198950818b04a44a940c381860584062822f0466272a062c9cd046229da061c585141e) (ReplayFast.packedGroup 6 0x1ff201cc037097621f401b88930bca12ec05f885d007214c426784e3128a21d201cc2f305da20d4065884c806f182425d8531007200dc49b80c509c60352062c4bb006e24dc48b85311256031406ac6431275031626784e5124e0fb41bd866d178624ca01bc531006e138c05f40378a6202fc27284a5017e2f0c44c81b710f20a0c4484011806e09ac0088c54817f031405b4039817e12ec0694011807203bc00840d38c9221fa05fc63f0a6202fc27180b6819f17a420140bf8a62133c25d80b709ca033c0a980bf1786033205fc4ad0c9221dc0db884f017e104c09582ed02962a3417e8818819f133c5e180cb019b192442f864906fe03345bd8876819b19242c6860b0e12195c3a5849711b6239446e80538be2014a065c10305ee01fc23a40c790ba125c41a40c586ca2254321889881870dec1f6817c817f217c1f6886e813f027c44988010c7a1ffa04fc09f0a1102e63ce879f0c921e6a05bc89b0a6e2272053c87107da2182050c067014102962ed80f28143016416a409f86ca190c401409985d206ca04bc05b00aa103a04acb6f0cf60ab42fe833e80ff054c03f8b60811f0ba417a885081070b0c33d406b9172248c4848181127100ce129803280bb003417f8090807721041e8884c80570bbc41c400d801a024417d802797c2044a012c2730561006e17982f51015004627b8123023e0c746228392801f17142a7400d801e01ac350802700d60044007803b003600340158177086203ec080811309d62ebc0128177094a101402e827706a6020c100866303ae097c0bc408180ca181c58b406b8022009c0188421063101963028603162901760128b2902b6074c2888166804f009c01a800c8077003c04c84c30121009e0138011001e07140484027801a003c0088027013e087c24a8629012100e601d80e0804f0ce424a816e8023003c01383050d42003c24a8027012d00360088039016a0032028c08f1081008603280670595003600680270635003600680a5001d0036008861701de03d4035800f092a00e404a803b072a02640064011807200840088ce317fe04fc00f80eb00a230c401d82ca80a3003c01084eb007200440188baf080a2ffc075801f0d42338c5e1831b05c20c1401d81cd044e014201dc2c50bf20172008c00f00221a840484011801e00842748039092a01ac5e1801118622e7c1be8c91037a0e542fc80a0802300e400784950932008427584e90102004401d843880232f0c16282c70bf231143978bfd029e03740fe8010810301ac04081db094e323c2fc846301432e84395402181420082052c6a11779028601c800f092a02541888184812b003c24a831b05d6025a01cc00f012a06fc01c83168133335c0484095801e0254274831d0842126424a8b9f192210e204ac021001e12540c2800f012a125404bcc0d0609025624a82ea81130bcc176882a8107181c2a8402d805a257c0b489f080731a8418240218432003a00dcbaf047d003e0a9801b001e0c5418781e901060ce40bb8bff027e00e42168021002e006427882df0225020e00d800f061e034c041809917720242041c01b001e0c3c10f8625012100e66718bff027e007c07580830595003e00d800f006b0c4c2b68090806706f412440298422213a007c0290036054c18c8033019e003c0488301006a00e40ac845518ae04e201cc1530c0e221c288808917061014087868509da311409040358632003c0148153006608c406780e1061a00d40ac8003001100d60a98607110e14544b582991085003e18c801b02260c04089824b170600d4168800f110d00ce18c801b01a608740ab4029803600a4015c0d70a8900a618c8029060a30340198bc3063200a40158304806b2214426887d102e060442e4033863200a41828c0d09e213cc20b8ce3063200a4182822f065e00ae3108435006a3022014c319004f0c040484025854e072c0b9815d12f9006e0a9802b005200cc01c8311076200945e18027058a315c2ff8c45176e18d404a8301171215dc5e181530112025c058801b0369025e2e48231104622141198517129d02560a98049099a105c08c8bee804f0094015803302a600a401c831107620b84048802701122e0c08b4081991e076c1654027856e1724420802700760564288888480771c446a4402797862f9c0474025805600cc0a9802900720c44024823109e613c408986110602188408e8027058a0b1c2ff802500760f1c1e583cf0b12066420b808108d602fc228403b8762029404485c900dd00960898611009200941e383cf0b120664040803b194d02065c78112804b08c401380f9022618441d8804901121724449806f010200940ac86030a220abc3c0855b17d100962ae844f085e028413681a3007e0092013c129004e029a01cc033005200ac0a9833906fa03641ca8c570bfe00e45e186350cde15dc0d280b9112605c43648603055209a431280d4807315b40894033805200ac6718bff0042007c00b8019083a03ac01983110072017c1ca8c570bfe020c15a84f3022618445c185570652029201cc02917fe03ac00f813f19c600e404181cd059607945c7809081070b1462b85ff00bb118c15a4051856e333c42081fb011d00e6014803306222ffc20e8019002e0084671802b09e2044c3088301170608bc1948039039a0db4214403982a6))) (q (q (ReplayFast.packedGroup 6 0x16c0018096802f0ae43b740038006138c07b400381ea0114020801700ba031c00183d30f02224c2fb86450f09005e2b68116802b005400b805500b610345db805700b21dbc169877c802b2f4c00a401780ae015402c805b002e025e3b782b90ef9005e04b80170ecd025e00a8055008a00fc02d83ff04de103200bc015002e03fc5be805500b603a4206401781ea1d9400a8017012e01745dc4017899e0c9c3b5876f07d213943b183810cda1dd200ac0f5022e1dbc3a7877b0232005400b8765021a0c9c27284e10ed61d8c0518767013a03e43af401789c6090a00ac1190ef61dbc08b805700aa016402d801509c6043a00ac77b002a03d400b811b02a204043b381170232147c28d8765021a040c07e814b0ebd046e08c811709c2043208cc10d180e0c9c3bd811700aa016c5dd8bf10c6e322c20485db07ae028a08bc64d0edd044e323877c821f18fc3be410d84861e141b282430f05040e022804115462a642238a3a820303d425c84b10ec22ebc3b340a381ea1d743b587650ec61d6c051876681ff015402d83e70b3e102207cc5f901f103f62db8539067502ce27280b281f7136c209844a81f309ac4e04007800e2cd207ac0f50eae02543aa87590c861d4a07bc47b018d03d63a986490ea903ce07a8271029d03be239889481d300fc02280b30706025a061c1f70185012e28e804a80d7193c323806a815730342658be10d4203740558b5101d22174327885e81d30394327887d109a060440b40e590fe213c0c088188157037404a819a80fb01f410380aa81c72d0c07087f7110e038404a836081c3017460540dd81c2222406e8be110950376070888901ba22143cb800d00ba2e0c1818c0b10b2204c04c887a81bb037444480e18cbe221206ec885110e0764442879716a20bec0588b831026212c41f8bf110b20eec41040d981de30a206ac193097a05440a980f51845034e0a689c680d306440c78068816f040405b40cf88f60022066c09f0a5903160ee80c48023147428c80108197179425c84de818f010423440c38be2030a011c0230bf2312c1aa8263058604d40d540b186b20034645407d983e01f4058409597861e6404a879a81870cdc29a860f08260e0439981330bae1b9c08d8568812b1e7404a84dd0c9e1e5a04ac79d018602540638c4b0b723034263864f0fc1031e3e2864f0b0e1f2204ac0c70b22169c3ce809503ea030c29a860f01961f1c0c68715168e0dec5c187c281970ee46458c4b0aee2df45bf84ee818f032c061809516a2183c3d38c8b1896311426785b907b21eb406387af09ba1c843d840c7825a2e0c3d540c38be6031c066878d17e22f9c2678b510f661ed43d7855f17061eac06780c30f59033e2c3864f0f6103360638095019a2d443da40cd836216bc2f980cb06421c5438e86c10cb21aec0aa40cb96a21eca063c5f30a6a025430781f5018e1e342d781b1060e2e0c0668597019e032c069857506fe0dec3f883fb0fc5034e32c86bb17820552065c1b10195033e449824d046e0b842b640cd83621f643ed80cb86421abc19240c7818e032c264878e81972e0c3ec87db0c9e1f5a063cbe717e202540fa860f018e032c06686bf012a1e6c3078bf117ce032c06684cf025a033c27586bc819f193c3f240cd899e1fdc3f487ef025a13ac3f040cb97e2133c5f383ff0a021f9c3f8812d0fbd031e2cb8bf1099e2f9c0fa80c7019a032c2098792819b16b42d387e30b0e1fda065c535065a1c2424684a51819031e1bf8be70a6a183c06388930fda169c60840c78c9e1e6a04ac2fb012a2f4c3e5409585f615ba042c4e109fa12ec04282a481030b0c04a402b80560202062c0f704cd02662578098816f032c0d3403d807a0314645804b8a32027a01ec0b7013e146425284bb098a03146098009007a161c025879a818b186405f40b7813e146425284bb098a0d9430c80b700122fc401e80b910ba224c426882300761a9c2c980e2814f049c26a8852813f131c04f409981aa16fc04c409f802202e201bc28904b20a8a008c4bb006e027c00880bf0a36306405388810eee2254428889110e2027426e8878814f146c26280a6806f027c00880bf098a146c60c84a509ba00dc053cb450aee18dc2ed83cd1832304c1e0818b04122d8c21d81ef0b65027e008851b177602fa026c14b10a1012e063886d0b1e21d2008c4c500960044298879f0976153444980c50fe1012e04f8011817e0044271853080230044298403d81a621f2008c0bf0022139426784bb178622044488895014e21e44388899070219b2008c0bf0022139425d84a5178600de0678649036e213c3b8887f10ee02744474011817e12ec1048011006d00ce01986b2806f02fc01b8bc309ca133c25d832b094a012c0268841007a2172026c649019a249448a88e1009a2e5424b404b899e129460d81f10096033e43e889310ea21b4141888c8097182c32484ad036e21dc096888e807b133c2c9803d0096013443e883510ea0bcc067404b8dc21b943818749092e20cc5bd8830807b139401e886710d620bc2f8804a81ab052c086402b85da0bd4455401b803600ac40d40a7814e2252065c0ff0f520b9c3d24081920e0ba445b406580ca0204597403997fe03ac16d4037806e225401b8893097600e43f8809f0a62031625284e509c61f8c3f582831786) (ReplayFast.packedGroup 6 0x190403b800f064611e405282ca800b06b40058019032e001200cc047015a0902005c0d10622007405a801b0616002a009c311003e02d4000803901a2007400380130032006c1858043009e002e037800b1515013e003801f00020c4405a80390032034400e80130036010c1c8802f06a213d4116804f0017002c0f384a0809f2a3453a8a7b039e03cc1fe404381a20c4400e80b50c260b043698641001d006e09780510a1e03d2007c3110616006c3548c8b14f62a4c0078521151d006600f80d1016a004c1888001007200bc00e800718be348c049808d003201d4122810900860086625802080870144021851d0426013a028c12f0982058c34a404f861601bc4ef8b1d16420efc436404387ba239c0378164807300bc06880c700aa0dbc04980190212020200fc001003e0b2a009c311000e18440508b4d18be0bc4049400180260b1461883110072342c0004039862230c40278d0b017e2d142bb8cf8802707b46188311000e00e4009830b0a56013c0218be10e4e054a021c05102a6021405f4013862230c40f2805f000e010c009835d1a3601cc06a83a7011a0e3c5a68215017d010e003831103be0b1406c80391082010c0f28a3d044a08d4107881680a315fc05f404395e2291414e8ad6807310840f68c3103ca017c1888007007208940218be1185e03e42bf8d01009e02ea021c08902a500e6003801306ba346c03980d5074e02341c78b4d03fe0854021400183da30c40f2805f0622001c000801d011e00e405b812f011a03d40218011168900e601c81e708f2176c24080be8073006c00a8694803700ec3548a8a80030b2c0f6839506220adc0038225003602745ff80390002023c05f8bc300a21b7c2e28b2a8143007c18882cb1a1630c200fc01f005b0c442b6401f81420c4405f8c450bf22f0c645800d002200b45ff8ce301d6007c01240a186222e7400380a1034a15b4625804281430c445ce856d016d0276016828f0ac60aa400786c8811f001c02f8c3103be011c036808f0c262fc42dd84e500f9023e5be80be8113302c05b4039806200e2041c0e510bd020621f85210c3e18dc05f843f17a608f422e407f813e14ca027c523001901365f080d28083138c055400580ce001201fc14107a900de02f80a0805700ac18b40358bb6042a015c319000f001c01a4029828a0382003c02b000e03fc0c7831301ae0c54014805d090601046718109003e03b40dd804d007e12fc07e84dd009e0a4421b804b006e20f2027c00700821084189818f021203ac16d8d0b025e025c044867f05ca2142026c0070082063c0848029003e0174002c33300090106014805d066600a402e8483087e012c0fc863701f900a61898d0b0056001c07f818f062a095c0f181dd03d60134014804f0bc2010416c404d8842338c08480eb05b602dc1488841017e1374026404f86260c5407f80070056342c12b81e303ba07ac014804f017d019668580be809f152c2bf4029816e00a426e8c5d05222104026c00900c900a6014804d16262c8c302883680570c4c685802b017d013613a8278805703fc0c783150c2613742fc802b0d6e0722015c5f9005500b6016817e808704bc0a383650c8620dc1728906805713745e180f10339001e0038315062600ac04780ff031e035c041809d03c61ba41918197090617f40408683026a177c60b83430096119a014c0a9014e18f406f4007862600ac07f80d7000e177413d8c2704b5005602686490051001e18980070096342c021400b859e03a40264007802a0c54189802b011e03fc06281051a162fcc2ac8437038e01fc145827b0bbe017434c819f0436001c05f804f0c6a16040054015862a0c4c68584830a42005465a8042811f0a342f0862d0a4e10ea021c637017d00ae06b818f007e192c06b818f007e0c4c18a81010866040c02e804304f6027413280e7012e00ac148806580ca210a015c3131a1603dc0158649011d040e07f869882030c4c149833300b903fe07e818f002e120c34b8bf10bb6012c199843681fb03f405f408f811e206a07ec3131a1503e661781a90c8618fc41b82ef116d03de07b82ed05d222ca07bc8a905ea240a07ac69502d6171a079c6b5049d03a631f86a881c32ba40a28a5b05362c6a069c80f02962042026c04d1101031e2948492802b078c00a403f83d600fa05cc09502bd02ce0708b42815713a40a980aa81471ab45da816c813b0b0c1aa82ad0bfe04d2011c4dd0045025e3cd811100d3025405c4003800603ca02ec00300d1016e001869a80b3000c1bb40578006156a02ac003034100be001802e808b000c0c140418006082a01fc0031761005e0018254802b000c26940078836000e01f8045002a005c1ef876300aa0c9c020800301ea001c06e83ff0ede1d3c3b2876b0ece027417d875e800f0154001805709ae1dbc004800680af000c3b2405580ae015402c805b012d010608a876e800f005c00a8045007e01041f8800701a5005e02b8055002e1dbc06e805900b6044c02b8055002e064c00187650ede037400a8045064e00243b5805d0ec60fc419b8ab90a2a2cca02ec0f5002e00540518045007e061c02e862481471dbc32680178006005407a805700aa016402d80170ede1d3c3b2877d064e1384059876b0ece1d8c04e875f01fa03e405182fb0ef5000e02b805900aa)) (q (ReplayFast.packedGroup 6 0x4a000c007001a000c34b8c4517e2012c64a800b012e004418d805d05920002008c13f050a0b2c00a81df03f50016004889302a6025c3548aa50c0e0012003c00d00061a5c5f8804b192a176c21b800b000e005c1288107027e0054015400786de001c03f400d8b0e000c6228bf10a4216ec34b800b009613843098483090a0034639801700b6004402f81df002701b403e401186363524142815300350036242848300062fc4290805b006e005c320400380120064001800d0026322c27085f9178608241358011004900360018013146e322a001c58709ba2f0c00480131896322c2fc84e10096003462a80030b4a184c00e887d10460f6c0d7888d10ea21b427c8406803b133c30d887d109a182c411888d10da21d40fb85350702007c3328835006a32ea006c0130bf2322c02585870c2631cc5fe8c5b001a00fc00dc049012d004e00e858709ba2f0c00480030036224c009809710fa0064258802307b6070c104818900761aa454a4023918e230c14188c4803700645fe80af18b600f418e831b072a0bdc14280970076028a001c0070012000c2c38bc309ba006c4208c4b1916169426784e1109a208c00c887d111a21b443a801f004620d200fc2e70bd2097c061401b8012000c5e184dd0b0e006401e801304960064305829500762134411887d111a21b40fb8237070218741a04003801618dc02584e11786137400d884100322d4c04b8003061e0be41c98121005212c443e4003801618d42c18c1b18a60b64015827f00620a7c001401189ba13dc2fc8bc300221942009c4e10c6e2d142ed83f2801b003462d809e801717e4004800b0b0e007c2fa85dd0e4a01a401388931082223400c886d102e18ec143871510fa19540658012804f009c0048822804f002c2c385f50bba16ec1028c5108da1384013807909a2088c02f82090379009e005846d09c2082410285bb0bea00ca010c0dd0cba006200fc5f7001221d200ec00f00962eec0048893001e012c60c84bb094a301c436888d10ea0a0c43e400b8016024200cc00b112900560058304801f002c05f400d97a2316c299400b97a60032004c00b002a00642c68661003a1104004801f104a008443f84e119163064421888f0b0e06c4034886f093a1c5432a800f17ee20dc6098084801f005400c86610016008443f8069001e12e420584ac8043002c00c8015003a008443780271786223a013c4db0702163430580530e12109404b4021803219842c38014803f00545e180190cc22fc427085010b7600742c6800b10de21fc44780690962026a00ec0190cc2005400584dd10ed0066005800f11310056005800f017d002e32186490016227400c801509c6008200ac0190c86002c324801d059a007c067884518322fc44488827019201a4042801480431924321800b10f2006400e801f108a09842f7860f099e1384272888110e2104c0108bc3112100862d485350abe0cdc0c686f30e2a1804399401f803a183c00c8643001619246458bc309ba008c2b884e1112221e433f8871110214d42f5818d0bce097c2098c82803b0064321800b0c92137400e8851108a322c62284e10035007632486430016006426e85ef10a221e42c38bc310e2224429a8337031a1c5438d87050dea007426784e1110218341c080fb0826332430087330292097423a867e803b190c00586490032137400488510b0e21c443c8bc3112206345c6872d0e3a19642d4807117e203341e0857f1826209c0038311103603bc33f81b10b2207cc2e582bb057e08e200dc5f9178609ac62a82090e56004401240198c86002c36e401388162172008cc4d00c604ea006c0dd00161914007400b812e2f4c005800d1282002c00680e312622f84480801116a20264458400b801a002c00d8b511169002e60684c317c2003410680110722002a006cbe1001a310c2bb80130b162f4c04a80dd0022303400c8b51003a003c00f864f102d007e04384af06fe009c00f84cf091e1c24372839907ee210442680db10e9007e013837f18322fc43278841109a2234411826105d20652006cbd3012a03740088c0d00322d4400e848907222f84007800d02a630645f8801f010e0084013c64f0d4d00860068c190042140c0ea84050d0a150c4be8bb7094d00860038001173e30c462f89750116159c060830c803f1224007804d102e203c40a88090192203200ecc0d098e0e5c06e800f0c9e21f200dc64f001d00465f080111706025442483590ada0b840078c0d17a600640068c1917e220ec416885b017a207a00cc0b10096322a008cb8310c5003e5c1801117a6003c443401197a602cc5f0801080270104319401197a62d440418886801f02e4449400b8d1609f403581d08003050c0004005950a180c54440018002001418882cb0016003c5f08bb3189602fa007c00d02a61384032400b8002002c1658c8b000a0c4400781530e4e02fa007c0010596322c5f080be801700041658c8b000a009c1108152800b007c068800500ae000402c802f062202d4003800b001e00840468c5f098a091a007c02d017d002e00f8005000200b4017800b032e15940de80be801700b405f801f016a1374068800500ae0004022802d0596322c0528011086d0016016801f000200bc0688311003a02d400380390026006c00286131786137402186d30126) (q (ReplayFast.packedGroup 1 0x3c0038001000631142dd8bc30b0e0184033807b0c810006003800d00061a5c6228bf1001613842dd8bc30b0e184c000831d000a01740c8836703c2) (ReplayFast.packedGroup 0 0x90042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19156 : (runProg 6 (evenMask 217) (s19156,get4 s19156 0) p19156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h106 h114 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s19156 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4900 u78 78) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1059 117),Z7072,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2067,(R u64 Z3064 64)⟩,⟨⟨Z225,(R (R Z5034 u15 15) u79 79),Z225,Z225⟩,⟨Z1319,Z7341,Z1319,Z1319⟩,Z2275,Z3417⟩,⟨⟨(R Z464 u42 42),Z5571,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1541 96),(R Z7656 u95 95),(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2461,Z3732⟩,⟨⟨Z676,Z6777,Z676,Z676⟩,(R u53 Z1885 53),(R u117 Z2744 117),(R Z4660 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4930 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,Z7126,Z1119,Z1119⟩,(R u121 Z2125 121),Z3204⟩,⟨⟨Z304,Z5081,Z304,Z304⟩,⟨Z1369,Z7386,Z1369,Z1369⟩,Z2346,Z3493⟩,⟨⟨(R Z544 u79 79),(R Z5705 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u1 Z1663 1),(R Z7738 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2487,Z3801⟩,⟨⟨Z885,(R Z6830 u95 95),Z885,Z885⟩,Z1961,(R u117 Z2788 117),(R (R (R Z4750 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4962 u15 15) u79 79) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1177 u95 95),Z7221,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2189,(R u64 Z3267 64)⟩,⟨⟨(R u4 Z347 4),(R Z5232 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1420 u32 32),Z7484,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u106 Z2379 106),Z3591⟩,⟨⟨(R u68 Z587 68),(R Z5849 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1796,Z7849,Z1796,Z1796⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3873⟩,⟨⟨Z968,Z6886,Z968,Z968⟩,Z1995,Z2871,(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5000 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1248 57),Z7281,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2233,Z3353⟩,⟨⟨(R u1 Z389 1),(R Z5394 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1500,Z7584,Z1500,Z1500⟩,Z2430,Z3671⟩,⟨⟨Z657,(R Z6739 u95 95),Z657,Z657⟩,(R u4 Z1836 4),Z2673,(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),(R Z7005 u95 95),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2026,(R u121 Z2944 121),(R Z4852 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4904 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),Z7078,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2079 u120 120),Z3072⟩,⟨⟨Z249,(R (R Z5040 u15 15) u79 79),Z249,Z249⟩,⟨Z1331,Z7351,Z1331,Z1331⟩,Z2295,Z3424⟩,⟨⟨(R Z487 u78 78),(R Z5585 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1566,Z7674,Z1566,Z1566⟩,Z2465,Z3738⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z6784 u95 95),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,(R u117 Z1911 117),(R u117 (R Z2752 u113 113) 117),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4936 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1126,Z7135,Z1126,Z1126⟩,(R u106 Z2164 106),(R Z3208 u128 128)⟩,⟨⟨(R Z328 u79 79),(R Z5111 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1377,Z7424,Z1377,Z1377⟩,Z2351,Z3506⟩,⟨⟨(R u4 Z551 4),Z5736,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1706 u113 113),Z7754,(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2495,Z3809⟩,⟨⟨Z895,Z6843,Z895,Z895⟩,Z1968,(R u53 Z2809 53),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4967 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1181 u95 95),Z7236,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2207,(R u64 Z3275 64)⟩,⟨⟨(R u68 Z361 68),(R Z5311 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1431 96),Z7502,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2388,Z3596⟩,⟨⟨Z599,(R Z5872 u124 124),Z599,Z599⟩,Z1813,Z2635,Z3877⟩,⟨⟨(R u4 Z976 4),Z6917,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2007,(R u64 Z2879 64),(R Z4806 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5005 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R Z7298 u95 95),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2237,Z3373⟩,⟨⟨(R u65 Z418 65),Z5417,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1508,(R Z7601 u95 95),Z1508,Z1508⟩,Z2439,Z3683⟩,⟨⟨Z661,Z6746,Z661,Z661⟩,(R u68 Z1851 68),(R u53 Z2722 53),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),Z7042,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2030,(R u57 Z2953 57),(R Z4869 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4913 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z7107,Z1095,Z1095⟩,Z2083,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z5049 u15 15) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1339 u122 122),Z7358,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2320,Z3430⟩,⟨⟨Z517,Z5680,Z517,Z517⟩,⟨(R u96 Z1644 96),Z7685,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u64 Z2471 64),Z3756⟩,⟨⟨(R u96 Z804 96),Z6791,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1924,(R u53 Z2757 53),(R (R (R Z4740 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4943 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,Z7161,Z1135,Z1135⟩,(R u106 Z2175 106),Z3254⟩,⟨⟨(R Z333 u79 79),Z5177,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1390 u95 95),Z7447,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2358,Z3540⟩,⟨⟨(R u4 Z560 4),Z5822,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z7785 u95 95),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,(R Z2505 u128 128),Z3833⟩,⟨⟨Z935,Z6857,Z935,Z935⟩,Z1973,(R u53 Z2822 53),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4977 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1210 96),(R Z7248 u95 95),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2220,Z3319⟩,⟨⟨(R u68 Z371 68),Z5352,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1471,Z7520,Z1471,Z1471⟩,Z2402,Z3632⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6718,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z1818,Z2647,(R (R (R Z3975 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z984 4),Z6940,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2012,(R u57 Z2926 57),(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5010 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),Z7304,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2242,Z3382⟩,⟨⟨(R u65 Z427 65),Z5486,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1518,(R Z7643 u95 95),Z1518,Z1518⟩,(R Z2450 u79 79),Z3719⟩,⟨⟨Z665,Z6764,Z665,Z665⟩,(R u68 Z1859 68),(R u53 Z2732 53),(R (R (R Z4109 u15 15) u79 79) u124 124)⟩,⟨⟨Z1023,Z7058,Z1023,Z1023⟩,Z2038,(R u57 Z3013 57),(R (R Z4879 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,Z7116,Z1113,Z1113⟩,(R u121 (R u106 Z2115 106) 121),Z3158⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5054 u15 15) u79 79) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1347,Z7379,Z1347,Z1347⟩,Z2334,Z3469⟩,⟨⟨Z523,(R Z5689 u120 120),Z523,Z523⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z7699 u95 95),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2481,Z3789⟩,⟨⟨(R u65 Z843 65),Z6819,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1948,(R u117 (R u114 Z2784 114) 117),(R (R (R Z4746 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4950 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,Z7177,Z1152,Z1152⟩,(R (R u106 Z2185 106) u122 122),(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u4 Z340 4),(R Z5191 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1396,Z7468,Z1396,Z1396⟩,Z2368,Z3575⟩,⟨⟨(R u68 Z580 68),(R Z5836 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1787,Z7824,Z1787,Z1787⟩,(R u114 Z2602 114),Z3854⟩,⟨⟨Z942,Z6870,Z942,Z942⟩,Z1977,(R u117 Z2846 117),(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4995 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1222 96),(R Z7259 u95 95),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2224,Z3339⟩,⟨⟨(R u68 Z378 68),(R Z5369 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1495 u95 95),Z7574,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2409,Z3642⟩,⟨⟨Z653,Z6733,Z653,Z653⟩,(R u4 Z1828 4),(R Z2660 u113 113),(R Z4048 u78 78)⟩,⟨⟨(R u4 Z990 4),Z6976,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2022,(R u121 Z2935 121),(R (R Z4845 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5027 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z7332,Z1302,Z1302⟩,(R Z2268 u42 42),Z3390⟩,⟨⟨Z436,(R Z5528 u120 120),Z436,Z436⟩,⟨(R u96 Z1528 96),Z7647,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2456,Z3726⟩,⟨⟨Z669,(R Z6770 u95 95),Z669,Z669⟩,(R u68 Z1864 68),(R u117 Z2739 117),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R u53 Z1043 53),Z7064,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2047,(R u121 Z3038 121),(R Z4887 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4901 u78 78) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),(R Z7073 u95 95),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2071,(R u64 Z3069 64)⟩,⟨⟨Z228,(R (R Z5035 u15 15) u79 79),Z228,Z228⟩,⟨Z1320,(R Z7344 u95 95),Z1320,Z1320⟩,(R u106 Z2279 106),Z3418⟩,⟨⟨Z469,(R Z5582 u120 120),Z469,Z469⟩,⟨Z1544,Z7661,Z1544,Z1544⟩,(R u64 Z2462 64),Z3733⟩,⟨⟨Z773,Z6781,Z773,Z773⟩,(R u117 Z1900 117),(R u117 Z2745 117),(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R Z7128 u95 95),Z1121,Z1121⟩,(R u121 Z2126 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z306 u15 15),(R Z5084 u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1370,Z7388,Z1370,Z1370⟩,Z2347,Z3495⟩,⟨⟨(R Z545 u79 79),(R Z5706 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1680,(R Z7739 u95 95),Z1680,Z1680⟩,Z2489,Z3803⟩,⟨⟨(R Z887 u50 50),Z6835,(R Z887 u50 50),(R Z887 u50 50)⟩,Z1963,(R u117 Z2789 117),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z7223,Z1178,Z1178⟩,Z2194,(R u64 Z3269 64)⟩,⟨⟨(R u4 Z351 4),(R Z5264 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1421 96),Z7486,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u106 Z2380 106),Z3593⟩,⟨⟨(R u68 Z589 68),Z5852,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1799,Z2613,Z3874⟩,⟨⟨Z969,Z6888,Z969,Z969⟩,Z1998,(R u64 Z2876 64),(R Z4801 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5001 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1265 121),Z7295,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2234,Z3355⟩,⟨⟨(R u1 Z392 1),(R Z5399 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1505,Z7586,Z1505,Z1505⟩,Z2433,Z3674⟩,⟨⟨Z658,Z6742,Z658,Z658⟩,(R u4 Z1837 4),(R Z2690 u50 50),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z7025,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2027,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z4855 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4905 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),Z7080,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2080 u120 120),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z250,(R (R Z5041 u15 15) u79 79),Z250,Z250⟩,⟨(R Z1336 u122 122),(R Z7353 u95 95),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2299,Z3425⟩,⟨⟨Z493,Z5586,Z493,Z493⟩,⟨Z1568,Z7675,Z1568,Z1568⟩,Z2467,Z3739⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6787,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u117 Z1913 117),Z2753,Z4732⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4938 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,(R Z7141 u95 95),Z1128,Z1128⟩,(R u106 Z2166 106),Z3211⟩,⟨⟨(R Z329 u79 79),(R Z5112 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1387,Z7428,Z1387,Z1387⟩,Z2352,Z3527⟩,⟨⟨(R u4 Z554 4),Z5794,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z7757,Z1712,Z1712⟩,Z2498,Z3823⟩,⟨⟨(R u114 Z908 114),Z6844,(R u114 Z908 114),(R u114 Z908 114)⟩,Z1970,(R u53 Z2810 53),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4972 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,Z7238,Z1182,Z1182⟩,Z2210,(R u64 Z3276 64)⟩,⟨⟨(R u68 Z365 68),(R Z5336 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1444 u124 124),Z7506,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u106 Z2391 106),Z3613⟩,⟨⟨Z609,Z6453,Z609,Z609⟩,Z1814,Z2639,Z3878⟩,⟨⟨(R u4 Z978 4),Z6919,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2008,Z2882,(R Z4819 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5007 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),Z7301,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2239,Z3375⟩,⟨⟨(R u65 Z421 65),(R Z5428 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1509,Z7633,Z1509,Z1509⟩,Z2441,Z3684⟩,⟨⟨Z662,Z6749,Z662,Z662⟩,(R u68 Z1853 68),(R u53 Z2723 53),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),Z7053,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2032,(R u57 Z3001 57),(R (R Z4872 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4914 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z7108,Z1100,Z1100⟩,(R u57 Z2095 57),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z276 u78 78),(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1340 u122 122),Z7360,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2321,Z3441⟩,⟨⟨(R Z518 u15 15),(R Z5683 u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1646 96),(R Z7688 u95 95),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2472,Z3763⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6808,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z1937,(R u53 Z2761 53),(R (R (R Z4742 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4944 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,Z7165,Z1137,Z1137⟩,(R u106 Z2177 106),(R Z3258 u128 128)⟩,⟨⟨Z334,(R Z5188 u120 120),Z334,Z334⟩,⟨(R Z1392 u95 95),Z7448,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2362,Z3543⟩,⟨⟨(R u4 Z561 4),Z5830,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z7818,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,(R Z2506 u128 128),Z3835⟩,⟨⟨Z938,Z6861,Z938,Z938⟩,Z1974,(R u117 Z2843 117),(R (R Z4764 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4978 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1213 96),Z7250,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2221,Z3323⟩,⟨⟨(R u68 Z372 68),Z5356,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1472,(R Z7522 u95 95),Z1472,Z1472⟩,Z2403,Z3633⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z6722 u95 95),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,(R u4 Z1822 4),Z2648,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R u4 Z986 4),Z6944,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2013,(R u57 Z2927 57),(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5011 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,Z7305,Z1288,Z1288⟩,(R Z2264 u42 42),Z3384⟩,⟨⟨(R u65 Z428 65),(R Z5507 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1519,Z7644,Z1519,Z1519⟩,(R Z2451 u79 79),Z3721⟩,⟨⟨Z666,Z6767,Z666,Z666⟩,(R u68 Z1860 68),(R u53 Z2735 53),(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z7059 u95 95),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2040,(R u57 Z3014 57),(R (R Z4880 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4919 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z7119 u95 95),Z1114,Z1114⟩,(R u121 (R u106 Z2117 106) 121),(R u64 Z3172 64)⟩,⟨⟨Z281,(R (R (R Z5055 u15 15) u79 79) u124 124),Z281,Z281⟩,⟨Z1349,Z7383,Z1349,Z1349⟩,Z2342,Z3470⟩,⟨⟨Z535,Z5691,Z535,Z535⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z7701 u95 95),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2482,Z3791⟩,⟨⟨(R u65 Z845 65),Z6821,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1952,(R u117 (R u114 Z2785 114) 117),(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4954 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,Z7184,Z1167,Z1167⟩,(R (R u106 Z2186 106) u122 122),(R Z3263 u95 95)⟩,⟨⟨(R u4 Z341 4),Z5192,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1398,Z7472,Z1398,Z1398⟩,(R u106 Z2375 106),Z3579⟩,⟨⟨(R u68 Z581 68),Z5837,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1788,Z7834,Z1788,Z1788⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3861⟩,⟨⟨Z964,Z6871,Z964,Z964⟩,Z1982,(R u117 Z2847 117),(R Z4792 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4997 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1231 u120 120),(R Z7261 u95 95),(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2225,Z3341⟩,⟨⟨(R u68 Z379 68),(R Z5370 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u95 95),Z7576,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2412,Z3644⟩,⟨⟨Z654,Z6736,Z654,Z654⟩,(R u4 Z1831 4),(R Z2661 u113 113),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),Z6978,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2023,(R u121 Z2937 121),(R (R Z4846 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5029 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z7333,Z1305,Z1305⟩,(R u106 Z2269 106),Z3412⟩,⟨⟨Z440,Z5535,Z440,Z440⟩,⟨(R u96 Z1530 96),Z7648,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2458,Z3727⟩,⟨⟨Z670,Z6773,Z670,Z670⟩,(R u53 Z1874 53),(R u117 Z2740 117),(R (R Z4116 u15 15) u79 79)⟩,⟨⟨(R u117 Z1053 117),Z7066,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2053,(R u121 Z3039 121),(R Z4888 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4902 u78 78) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1064 117),Z7076,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2077 u120 120),(R u64 Z3070 64)⟩,⟨⟨Z242,(R (R (R Z5038 u15 15) u79 79) u120 120),Z242,Z242⟩,⟨Z1326,Z7348,Z1326,Z1326⟩,(R u106 Z2281 106),Z3420⟩,⟨⟨(R u106 Z476 106),(R Z5583 u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1551 u78 78),Z7662,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2463,Z3735⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6782,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,(R u117 Z1905 117),(R u117 Z2749 117),(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,Z7132,Z1123,Z1123⟩,(R u121 Z2128 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z317,Z5086,Z317,Z317⟩,⟨Z1375,Z7390,Z1375,Z1375⟩,Z2348,Z3498⟩,⟨⟨Z546,(R Z5729 u124 124),Z546,Z546⟩,⟨(R u65 Z1689 65),Z7749,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2491,Z3805⟩,⟨⟨(R Z888 u50 50),(R Z6839 u95 95),(R Z888 u50 50),(R Z888 u50 50)⟩,Z1965,Z2806,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4964 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1179 u95 95),Z7228,(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2196,(R u64 Z3270 64)⟩,⟨⟨(R u4 Z352 4),(R Z5281 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1425 96),Z7491,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u106 Z2385 106),Z3594⟩,⟨⟨(R u68 Z590 68),(R (R Z5870 u120 120) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1802,Z2623,Z3875⟩,⟨⟨Z970,(R Z6892 u95 95),Z970,Z970⟩,Z2003,(R u64 Z2877 64),(R Z4802 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5003 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),Z7296,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2235,Z3357⟩,⟨⟨(R u1 Z398 1),(R Z5409 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1506,(R Z7588 u95 95),Z1506,Z1506⟩,Z2435,Z3675⟩,⟨⟨Z659,Z6743,Z659,Z659⟩,(R u4 Z1838 4),(R u114 Z2695 114),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),Z7028,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2028,(R u57 Z2947 57),(R (R Z4856 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4906 u15 15) u79 79),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R Z7086 u95 95),Z1076,Z1076⟩,(R Z2081 u120 120),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z251,(R (R (R Z5047 u15 15) u79 79) u120 120),Z251,Z251⟩,⟨(R Z1337 u122 122),Z7356,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2316,Z3427⟩,⟨⟨(R Z514 u15 15),Z5655,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1571,Z7676,Z1571,Z1571⟩,Z2469,Z3741⟩,⟨⟨(R Z784 u32 32),Z6788,(R Z784 u32 32),(R Z784 u32 32)⟩,(R u117 Z1914 117),(R u53 Z2755 53),(R (R (R Z4734 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4940 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R Z7143 u95 95),Z1129,Z1129⟩,(R u106 Z2169 106),(R u64 Z3219 64)⟩,⟨⟨Z330,Z5113,Z330,Z330⟩,⟨(R Z1388 u95 95),Z7430,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2356,Z3538⟩,⟨⟨(R u4 Z555 4),(R Z5819 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1734 u42 42),Z7760,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2503 u128 128),Z3828⟩,⟨⟨Z911,Z6846,Z911,Z911⟩,Z1971,(R u53 Z2818 53),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1186,Z7242,Z1186,Z1186⟩,Z2215,(R u64 Z3278 64)⟩,⟨⟨(R u68 Z366 68),Z5338,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,Z7510,Z1447,Z1447⟩,(R Z2398 u78 78),Z3620⟩,⟨⟨(R Z621 u15 15),Z6456,(R Z621 u15 15),(R Z621 u15 15)⟩,Z1815,Z2645,Z3881⟩,⟨⟨(R u4 Z980 4),(R Z6923 u95 95),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2010,(R u57 Z2916 57),(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),Z7302,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2240,Z3376⟩,⟨⟨(R u65 Z422 65),(R Z5451 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1510,Z7640,Z1510,Z1510⟩,Z2444,Z3689⟩,⟨⟨Z663,Z6753,Z663,Z663⟩,(R u68 Z1854 68),(R u53 Z2725 53),(R (R (R Z4106 u15 15) u79 79) u120 120)⟩,⟨⟨(R u68 Z1016 68),Z7056,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2033,(R u57 Z3002 57),(R (R Z4873 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4916 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,Z7112,Z1108,Z1108⟩,(R u57 Z2097 57),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z277,(R (R (R Z5052 u15 15) u79 79) u120 120),Z277,Z277⟩,⟨Z1341,(R Z7366 u95 95),Z1341,Z1341⟩,Z2325,Z3445⟩,⟨⟨(R Z519 u15 15),(R Z5684 u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u96 Z1649 96),Z7692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u64 Z2473 64),Z3786⟩,⟨⟨(R u1 Z814 1),(R Z6809 u95 95),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1939,(R u53 Z2762 53),(R (R (R Z4743 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4948 u15 15) u79 79) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,Z7168,Z1146,Z1146⟩,(R u106 Z2180 106),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u4 Z335 4),(R Z5189 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1393 u95 95),Z7449,(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2363,Z3550⟩,⟨⟨(R u68 Z574 68),(R Z5834 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z7820,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,(R u57 (R u53 Z2518 53) 57),Z3837⟩,⟨⟨Z940,Z6863,Z940,Z940⟩,Z1975,(R u117 Z2844 117),(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4991 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1216 96),Z7252,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2222,Z3331⟩,⟨⟨(R u68 Z373 68),(R Z5359 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1473,Z7567,Z1473,Z1473⟩,Z2404,Z3637⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6725,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,(R u4 Z1825 4),Z2649,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u4 Z987 4),Z6967,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2018,(R u57 Z2928 57),(R Z4841 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,Z7310,Z1299,Z1299⟩,(R Z2266 u42 42),Z3385⟩,⟨⟨(R u65 Z430 65),Z5521,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1520,Z7645,Z1520,Z1520⟩,Z2454,Z3722⟩,⟨⟨Z667,Z6768,Z667,Z667⟩,(R u68 Z1862 68),(R u53 Z2736 53),(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨(R u53 Z1032 53),Z7062,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2042,(R u121 Z3036 121),(R Z4881 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4923 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z7123,Z1116,Z1116⟩,(R u121 (R u106 Z2119 106) 121),(R u64 Z3173 64)⟩,⟨⟨(R Z302 u15 15),(R (R Z5056 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1358,Z7384,Z1358,Z1358⟩,Z2344,Z3471⟩,⟨⟨(R Z540 u79 79),Z5692,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z7735 u95 95),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2484,Z3792⟩,⟨⟨(R u65 Z851 65),Z6823,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1954,(R u117 (R u114 Z2786 114) 117),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4957 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1174,Z7205,Z1174,Z1174⟩,(R (R u106 Z2187 106) u122 122),(R u64 Z3265 64)⟩,⟨⟨(R u4 Z345 4),(R Z5219 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1415 u32 32),Z7475,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2376,Z3586⟩,⟨⟨(R u68 Z583 68),(R (R Z5847 u120 120) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1789,Z7838,Z1789,Z1789⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3866⟩,⟨⟨Z966,Z6872,Z966,Z966⟩,Z1984,(R u117 Z2848 117),(R (R Z4795 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4998 u15 15) u79 79) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),Z7275,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2228,Z3351⟩,⟨⟨Z384,(R Z5387 u124 124),Z384,Z384⟩,⟨(R Z1497 u95 95),Z7578,(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2415,Z3647⟩,⟨⟨Z655,Z6737,Z655,Z655⟩,(R u4 Z1833 4),(R Z2665 u113 113),(R (R Z4064 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),Z6980,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2024,(R u121 Z2938 121),(R Z4847 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1311,Z7337,Z1311,Z1311⟩,(R u106 Z2270 106),Z3413⟩,⟨⟨Z461,(R Z5538 u120 120),Z461,Z461⟩,⟨(R u96 Z1537 96),Z7649,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2459,Z3729⟩,⟨⟨Z671,Z6774,Z671,Z671⟩,(R u53 Z1877 53),(R u117 Z2741 117),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u117 Z1056 117),Z7070,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2056,(R u121 Z3040 121),(R (R Z4894 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4903 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1065 117),Z7077,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2078,(R u64 Z3071 64)⟩,⟨⟨Z248,(R (R (R Z5039 u15 15) u79 79) u124 124),Z248,Z248⟩,⟨Z1328,Z7349,Z1328,Z1328⟩,(R Z2293 u124 124),Z3422⟩,⟨⟨(R u106 Z482 106),(R Z5584 u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1564,Z7665,Z1564,Z1564⟩,(R u64 Z2464 64),Z3737⟩,⟨⟨(R Z780 u15 15),Z6783,(R Z780 u15 15),(R Z780 u15 15)⟩,(R u117 Z1909 117),(R u117 Z2751 117),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4935 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1124,Z7133,Z1124,Z1124⟩,(R u106 Z2163 106),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z323,Z5087,Z323,Z323⟩,⟨Z1376,Z7393,Z1376,Z1376⟩,Z2350,Z3505⟩,⟨⟨(R u4 Z548 4),Z5730,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),Z7751,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2493,Z3806⟩,⟨⟨(R Z890 u50 50),Z6842,(R Z890 u50 50),(R Z890 u50 50)⟩,Z1966,(R u53 Z2807 53),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4965 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1180 u95 95),Z7232,(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2198,(R u64 Z3272 64)⟩,⟨⟨(R u4 Z353 4),(R Z5303 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1426 96),Z7501,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u106 Z2386 106),Z3595⟩,⟨⟨(R u68 Z592 68),(R Z5871 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1808,Z2634,Z3876⟩,⟨⟨(R u4 Z973 4),Z6914,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2005,Z2878,(R Z4804 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5004 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),Z7297,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2236,Z3359⟩,⟨⟨(R u65 Z415 65),(R Z5413 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,(R Z7599 u95 95),Z1507,Z1507⟩,Z2438,Z3682⟩,⟨⟨Z660,Z6744,Z660,Z660⟩,(R u68 Z1848 68),(R (R Z2717 u120 120) u124 124),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),Z7038,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2029,(R u57 Z2950 57),(R Z4868 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4907 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z7098 u95 95),Z1088,Z1088⟩,(R Z2082 u120 120),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z270,(R (R (R Z5048 u15 15) u79 79) u124 124),Z270,Z270⟩,⟨(R Z1338 u122 122),Z7357,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2319,Z3428⟩,⟨⟨(R Z515 u15 15),Z5661,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1643 96),Z7683,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u64 Z2470 64),Z3754⟩,⟨⟨(R u96 Z803 96),Z6789,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u117 Z1917 117),(R u53 Z2756 53),(R (R (R Z4739 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4941 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,Z7159,Z1134,Z1134⟩,(R u106 Z2173 106),(R u64 Z3221 64)⟩,⟨⟨(R Z332 u79 79),(R Z5174 u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1389 u95 95),Z7432,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2357,Z3539⟩,⟨⟨(R u4 Z557 4),Z5821,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1736 u42 42) u50 50),Z7761,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R Z2504 u128 128),Z3830⟩,⟨⟨Z917,(R Z6854 u95 95),Z917,Z917⟩,Z1972,(R u53 Z2819 53),(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),Z7244,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2216,(R u64 Z3281 64)⟩,⟨⟨(R u68 Z367 68),Z5339,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1469,(R Z7513 u95 95),Z1469,Z1469⟩,Z2401,Z3625⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6716,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1816,Z2646,(R (R Z3898 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),Z6934,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2011,(R u57 Z2920 57),(R (R Z4823 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),Z7303,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2241,Z3380⟩,⟨⟨(R u65 Z424 65),Z5452,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1517,Z7641,Z1517,Z1517⟩,(R Z2449 u79 79),Z3694⟩,⟨⟨Z664,Z6754,Z664,Z664⟩,(R u68 Z1857 68),(R u53 Z2729 53),(R (R (R Z4108 u15 15) u79 79) u120 120)⟩,⟨⟨Z1018,Z7057,Z1018,Z1018⟩,Z2036,(R u57 Z3003 57),(R Z4876 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z7114,Z1110,Z1110⟩,(R u121 (R u106 Z2112 106) 121),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5053 u15 15) u79 79) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1346,(R Z7368 u95 95),Z1346,Z1346⟩,Z2328,Z3451⟩,⟨⟨Z522,Z5685,Z522,Z522⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z7695,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,(R u64 Z2474 64),Z3787⟩,⟨⟨(R u65 Z840 65),Z6818,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1945,(R u53 Z2763 53),(R (R (R Z4744 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,Z7173,Z1151,Z1151⟩,(R (R u106 Z2183 106) u122 122),(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u4 Z339 4),(R Z5190 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1394,(R Z7457 u95 95),Z1394,Z1394⟩,Z2364,Z3566⟩,⟨⟨(R u68 Z577 68),(R Z5835 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1782,Z7821,Z1782,Z1782⟩,(R u114 Z2599 114),Z3839⟩,⟨⟨Z941,Z6869,Z941,Z941⟩,Z1976,(R u117 Z2845 117),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4994 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1219 96),Z7254,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2223,Z3337⟩,⟨⟨(R u68 Z377 68),Z5366,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1479,Z7568,Z1479,Z1479⟩,Z2406,Z3641⟩,⟨⟨(R Z650 u78 78),Z6732,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u4 Z1827 4),Z2659,(R Z4044 u78 78)⟩,⟨⟨(R u4 Z989 4),Z6972,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2021,(R u57 Z2929 57),(R Z4842 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,(R Z7323 u95 95),Z1300,Z1300⟩,Z2267,Z3386⟩,⟨⟨(R u65 Z431 65),Z5525,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1527 96),Z7646,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2455,Z3725⟩,⟨⟨Z668,Z6769,Z668,Z668⟩,(R u68 Z1863 68),(R u117 Z2737 117),(R (R Z4113 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),Z7063,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2044,(R u121 Z3037 121),(R (R Z4885 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4925 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,Z7124,Z1118,Z1118⟩,(R u121 Z2123 121),Z3183⟩,⟨⟨(R Z303 u15 15),Z5074,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1363,Z7385,Z1363,Z1363⟩,Z2345,Z3472⟩,⟨⟨(R Z541 u79 79),(R Z5704 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7737 u95 95),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2485,Z3797⟩,⟨⟨(R Z859 u113 113),Z6827,(R Z859 u113 113),(R Z859 u113 113)⟩,Z1959,(R u117 Z2787 117),(R (R (R Z4749 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4959 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1176 u95 95),Z7217,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R (R u106 Z2188 106) u122 122),(R u64 Z3266 64)⟩,⟨⟨(R u4 Z346 4),Z5221,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1419 u32 32),Z7477,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2377,Z3589⟩,⟨⟨(R u68 Z586 68),(R Z5848 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1790,Z7840,Z1790,Z1790⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3868⟩,⟨⟨Z967,Z6879,Z967,Z967⟩,Z1986,(R u64 Z2868 64),(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),Z7280,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2230,Z3352⟩,⟨⟨Z387,Z5390,Z387,Z387⟩,⟨(R Z1499 u95 95),Z7582,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2425 u15 15),Z3651⟩,⟨⟨Z656,Z6738,Z656,Z656⟩,(R u4 Z1834 4),Z2671,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R Z6992 u95 95),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2025,(R u121 Z2940 121),(R Z4851 u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1316,Z7339,Z1316,Z1316⟩,(R u106 Z2272 106),Z3415⟩,⟨⟨(R Z462 u42 42),(R Z5568 u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1539 96),Z7650,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u64 Z2460 64),Z3730⟩,⟨⟨Z672,Z6775,Z672,Z672⟩,(R u53 Z1879 53),(R u117 Z2743 117),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),Z7071,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2065,(R u121 Z3041 121),(R (R Z4899 u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19156 ok19156)
