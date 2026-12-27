import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s28931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359023) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1144039658134208540) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1022424877619511318) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 7969714098252183502870) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3457383) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1144046255204073502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 1044959919931719728) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 7674728328156437577760) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253523) (lf 1080958476085460999) (lf 1253523) (lf 1253523)) (node (lf 1107989974287171734) (lf 131955220676686) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136903762043081) (lf 140752723886174) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 1153040264211398712) (lf 8121147495) (lf 8121147495))) (node (node (lf 52231030431767) (lf 11677319196) (lf 52231030431767) (lf 52231030431767)) (node (lf 97926681079912863791333380) (lf 9372062999808240975958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153042465383121056) (lf 6124994650483552600078) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 140204310257855))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1116988373152940062) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1022421579755667488) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 7231970436092025864214) (lf 1859755) (lf 1859755))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 797232803100295312) (lf 810743596478529582) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443449541) (lf 1022431477239513148) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107210014928) (lf 8117540257918819696672) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893719) (lf 16107233392) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 6493974566855176880140) (lf 68725718491165) (lf 68725718491165)) (node (lf 66527500640313) (lf 8117540273311982485564) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 1080966172666970140) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1022395190134030348) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229124) (lf 6936696425724523053070) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1157564759124410608))) (node (node (node (lf 1630343) (lf 3408207) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 16107044894) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439695047) (lf 1022413883442593828) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177957) (lf 8560289131788860375062) (lf 16175177957) (lf 16175177957))) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1022435875822960708) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 6936768496512700645414) (lf 2007251) (lf 2007251))) (node (node (lf 6107160605) (lf 1026938371845161046) (lf 6107160605) (lf 6107160605)) (node (lf 68723570810909) (lf 1026932871938129996) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357382577569822) (lf 6936768482219049484300) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 9445854497302006923448) (lf 1153042464039993412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1026919682631073957) (lf 112156226453532) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047094345) (lf 1130524462145044492) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 7674638246268285353998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326221))) (node (node (node (lf 1384583) (lf 3293529) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 117653784674334) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226540220488) (lf 1022425978204897318) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523735119) (lf 7969822190140798730272) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 102263641554974) (lf 14026940559) (lf 14026940559)) (node (lf 12416606359) (lf 138550948364346) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061571222) (lf 1022439175163199568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 8191201142220318539824) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128799) (lf 245788) (lf 4228128799) (lf 4228128799)) (node (lf 12819325103) (lf 9371909873022863589454) (lf 12819325103) (lf 12819325103)) (node (lf 17248805025) (lf 7305793435686459179020) (lf 17248805025) (lf 17248805025)) (lf 141304224653501)) (node (node (lf 3288670245) (lf 1026938369496236060) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 1022431474152505358) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 8191327224318187470862) (lf 136904835915977) (lf 136904835915977)) (lf 3178785)))) (node (node (node (node (lf 548871) (lf 3309873) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 1117024657037197340) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1022438071759241238) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 1153009475603660822) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3359083) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365801) (lf 783720899202629676) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761491) (lf 1022425979412856888) (lf 1761491) (lf 1761491)) (node (lf 141303419363537) (lf 8560172043696106668064) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 963865986829303854) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 136353804124246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777817) (lf 5903597691702104670220) (lf 1777817) (lf 1777817)) (node (lf 7986798679) (lf 7674728343549600366652) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625473221738958618640) (lf 1080959575597105180) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15369543875) (lf 1135043453861691482) (lf 15369543875) (lf 15369543875)) (node (lf 1892579) (lf 7010438366023221690382) (lf 1892579) (lf 1892579)) (lf 9445881521099733975230))) (node (node (node (lf 873787397950750854) (lf 3293509) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 90673421238059478307651596) (lf 927843783054671902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 1130512368859136032) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 8191210135125922136086) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 1080961229026295952) (lf 117659421818926) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 2007261) (lf 1130525564877914172) (lf 2007261) (lf 2007261)) (node (lf 9445818464106941382832) (lf 8191345248612301635616) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1253527) (lf 17046757502) (lf 1253527) (lf 1253527)) (node (lf 1126004373065261234) (lf 138553901154406) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353229) (lf 7305631306099873546252) (lf 16980353229) (lf 16980353229)) (node (lf 141303956299961) (lf 8560280145480326545468) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88255274378863047984037892) (lf 13690830876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1022407284762116108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 7674566188674247294990) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 598023) (lf 3178833) (lf 598023) (lf 598023)) (node (lf 130304812884109) (lf 927853678659469342) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 1022431475628900388) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 7305649331493499338784) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 2013495301) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 136351522422836) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 140752723673156) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 1153042462026727462) (lf 2023635) (lf 2023635))) (node (node (lf 2214830093) (lf 1135024762902249558) (lf 2214830093) (lf 2214830093)) (node (lf 139100906021037) (lf 8486529206778466173004) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587343) (lf 1153018271025725452) (lf 17114587343) (lf 17114587343)) (node (lf 1040507) (lf 8560262142076933308496) (lf 1040507) (lf 1040507))) (node (node (lf 10847144904496058220550) (lf 1117004865827602460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 140754333827084) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 1153022669206519822) (lf 66527500755045) (lf 66527500755045)) (lf 3260687))) (node (node (node (lf 1646737) (lf 3473755) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 1135024762163740702) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 1022439172344627238) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114734831) (lf 1153022670414479392) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 117656804573214) (lf 11879587985) (lf 11879587985)) (node (lf 12416508055) (lf 963872580879171642) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 1022438076188426328) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 1153029268558086192) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165847) (lf 6040043548) (lf 52229017165847) (lf 52229017165847)) (node (lf 139650796044462) (lf 1135020364117262414) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248788689) (lf 8117504218126684389388) (lf 17248788689) (lf 17248788689)) (lf 9445872513900345000124)) (node (node (lf 7046832169) (lf 1135024762163740700) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1022439170734014478) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388457) (lf 8560289127390813863950) (lf 132506789388457) (lf 132506789388457)) (lf 3326241)))) (node (node (node (node (lf 286739) (lf 3326265) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 1144052852273938460) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 140752723296278) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 7010555464011580047382) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11216124826914795094032) (lf 11543461932) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 1022439173552586808) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 8191246169420499304480) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777031044749778950) (lf 12483354682) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416622745) (lf 15435874394) (lf 12416622745) (lf 12416622745)) (node (lf 6376104027) (lf 1152999579327774732) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 1153029269363392572) (lf 2040055) (lf 2040055))) (node (node (lf 1297054836503805968) (lf 1026919677798285340) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1026932878649893058) (lf 9298194966416557129828) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 57731139018789) (lf 7969669057857863204878) (lf 57731139018789) (lf 57731139018789)) (lf 17249067261))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 1135009369000722462) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 1022438072430329888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 1153029266813255702) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1482931) (lf 131953073193006) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 140754334220348) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 1153043561135718432) (lf 974947) (lf 974947))) (node (node (lf 1319065) (lf 1026932874287022156) (lf 1319065) (lf 1319065)) (node (lf 33539064504365) (lf 927853679464792140) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 8191075021639542636556) (lf 52232909938719) (lf 52232909938719)) (node (lf 141303956185305) (lf 1153049060572987452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 125906229436579) (lf 15301640220) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 1022420478901846028) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 8560009904213916385294) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227913))) (node (node (node (lf 335889) (lf 3293521) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 1117004865827602462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 1130525563267301412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484269) (lf 6936768493214165762080) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 113258757996572) (lf 3288473613) (lf 3288473613)) (node (lf 12685090997) (lf 9372062981116543303732) (lf 12685090997) (lf 12685090997)) (node (lf 122609976631447) (lf 1022438074980466758) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 8191183127821809025072) (lf 2056371) (lf 2056371))) (node (node (lf 6241361933) (lf 139647037456474) (lf 6241361933) (lf 6241361933)) (node (lf 138551150198964) (lf 9371972922318135263308) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967087313) (lf 1153022669072302092) (lf 14967087313) (lf 14967087313)) (node (lf 2089211) (lf 1153042464845299792) (lf 2089211) (lf 2089211))) (node (node (lf 15503515811) (lf 113255738097692) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1130491476929937422) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227497) (lf 8191210130727875624974) (lf 62129454227497) (lf 62129454227497)) (lf 3227927))) (node (node (node (lf 900812294652559494) (lf 3342687) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 105015240155279) (lf 138546787336222) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948559) (lf 1022418282294476848) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 8191201133424225517600) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 136348502523934) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 13690945612) (lf 12819161239) (lf 12819161239)) (node (lf 12691900403601495359512) (lf 140752723837016) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549861) (lf 8191345257408394657840) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563215) (lf 136347495153692) (lf 2080563215) (lf 2080563215)) (node (lf 5570617411) (lf 9150611994532729618510) (lf 5570617411) (lf 5570617411)) (node (lf 14564335777) (lf 8191327223218675843084) (lf 14564335777) (lf 14564335777)) (lf 14093884496544902529086)) (node (node (lf 12416524455) (lf 131948912263196) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 140754333843470) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803241) (lf 6125039690877872898070) (lf 136905372803241) (lf 136905372803241)) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 11677319198) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 1022413883174158368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056431) (lf 8117396137233185439766) (lf 2056431) (lf 2056431))) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849705) (lf 9150503889449974857772) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810643) (lf 140754334187576) (lf 1810643) (lf 1810643)) (node (lf 141303419314385) (lf 8117504229121800667168) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 963853893275631750) (lf 1106010) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280873) (lf 17046683738) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 8191029985643268849676) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 8117504244514963456060) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 918836583665713180) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9298240003512342544486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 1153003977508569102) (lf 130307766132933) (lf 130307766132933)) (lf 141304224751857))) (node (node (node (lf 581639) (lf 3391821) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 14362001438) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 1044959918857977888) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 8191327228716233981974) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198697611) (lf 3506557) (lf 113811198697611) (lf 113811198697611)) (node (lf 1532083) (lf 918829987535618094) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 1022439173955239998) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 6936768495413189017636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 963883579015348302) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 9150512914241415659596) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 8117306059743079727116) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445854497302812360920) (lf 7969930296323065118788) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 810742502202319010) (lf 16912449564) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 7969741115451901263886) (lf 128108608413863) (lf 128108608413863)) (lf 3178765))) (node (node (node (lf 598057) (lf 3178841) (lf 598057) (lf 598057)) (node (lf 26941189349415) (lf 113255738097694) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1022418281623388198) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 8191147090228696973344) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 126452897726492) (lf 5436219409) (lf 5436219409)) (node (lf 12685058213) (lf 12482986042) (lf 12685058213) (lf 12685058213)) (node (lf 135804653068439) (lf 140754334302278) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 7305757426680649449520) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384602653) (lf 1117018059967332359) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576082975) (lf 9372081008709192351820) (lf 34638576082975) (lf 34638576082975)) (node (lf 17248805081) (lf 8191201122429109239820) (lf 17248805081) (lf 17248805081)) (node (lf 14020088513050675347516) (lf 1153043564893814872) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2751782949) (lf 1117005965339246620) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 1022418280012775438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835916005) (lf 1153030365788028942) (lf 136904835916005) (lf 136904835916005)) (lf 3162395))) (node (node (node (lf 122891) (lf 3424613) (lf 122891) (lf 122891)) (node (lf 105015105872015) (lf 1117018059967332382) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 1022431476434206768) (lf 16174948557) (lf 16174948557)) (node (lf 16040714415) (lf 8191210140623480274976) (lf 16040714415) (lf 16040714415))) (node (node (lf 1728659) (lf 11543830572) (lf 1728659) (lf 1728659)) (node (lf 855785096216887446) (lf 139651667968076) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711885015) (lf 1044959922884509788) (lf 16711885015) (lf 16711885015)) (node (lf 16443547829) (lf 1153024871048380472) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375596047) (lf 918828887084204060) (lf 6375596047) (lf 6375596047)) (node (lf 14161600707) (lf 1144031961552732246) (lf 14161600707) (lf 14161600707)) (node (lf 999920078052524192) (lf 1153042460281896972) (lf 999920078052524192) (lf 999920078052524192)) (lf 141304358953183)) (node (node (lf 15637749925) (lf 1035953265466703900) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 1022408384944848918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 7010483406417541988374) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 3154485291) (lf 1080990361923141660) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 1022425977131155478) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 8117288050842128351254) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3506535) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1144050653250650142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 140752723509296) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225344864161882050265136) (lf 7969876233336327274528) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1482899) (lf 1144008871808172039) (lf 1482899) (lf 1482899)) (node (lf 1107989973884518550) (lf 138552290541646) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136903762043033) (lf 140754334498910) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 8191345261806441168952) (lf 8121147479) (lf 8121147479))) (node (node (lf 86441664369572614550765582) (lf 927837185984806940) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11953940559313576148996) (lf 9372081014206750490710) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827491) (lf 6493929531958414721038) (lf 827491) (lf 827491)) (lf 140203773386943))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 12080021534) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1130507970812559392) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 8191201127926667378710) (lf 2056395) (lf 2056395))) (node (node (lf 112161729912970) (lf 3375481) (lf 112161729912970) (lf 112161729912970)) (node (lf 1080961229026328744) (lf 102266258800686) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777861) (lf 1022435875286089788) (lf 1777861) (lf 1777861)) (node (lf 9445818464107210014896) (lf 8191327234213792120864) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825475609) (lf 16643981317) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559987) (lf 139653278580836) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810637) (lf 6789122472035066576908) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164312) (lf 8191327249606954909756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528357437477) (lf 1116994970222805020) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 1022399588180606988) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 7010483402019495477262) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195139))) (node (node (node (lf 139271) (lf 3440975) (lf 139271) (lf 139271)) (node (lf 103915460010125) (lf 16643981342) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 1022418281489170468) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517101) (lf 1153043560464629782) (lf 16980517101) (lf 16980517101))) (node (node (lf 927837190347636870) (lf 3473791) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1022438074846249028) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 1153018272770555942) (lf 2007219) (lf 2007219))) (node (node (lf 6107389981) (lf 1035945571099918422) (lf 6107389981) (lf 6107389981)) (node (lf 68723570745373) (lf 1080976068271882316) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913288357382309134366) (lf 7674638245168773726220) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9445854496202495295672) (lf 8117504250012521594950) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368103) (lf 1026932871938015260) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1022439170599796748) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 8191147080333092323342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383))) (node (node (node (lf 1646727) (lf 3342681) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 1026938369496236062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396576851988690042896) (lf 1022431475763118118) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735087) (lf 8117396142730743578656) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 245765) (lf 10805715085) (lf 10805715085)) (node (lf 12819308711) (lf 139650460008506) (lf 12819308711) (lf 12819308711)) (node (lf 9076770979996205891734) (lf 1044959922079203408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 8560136023695180660784) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375612447) (lf 112155286552604) (lf 6375612447) (lf 6375612447)) (node (lf 17114325179) (lf 1026933971449757774) (lf 17114325179) (lf 17114325179)) (node (lf 14832836817) (lf 1153029266142167052) (lf 14832836817) (lf 14832836817)) (lf 141304224522429)) (node (node (lf 3825541157) (lf 1035945568885194780) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 1022435872199081998) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 1153040261392826382) (lf 136904835915945) (lf 136904835915945)) (lf 3211553)))) (node (node (node (node (lf 155659) (lf 3227961) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 1135039055815114780) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1022439171270885398) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 8191093041535610290198) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 1022431476971077688) (lf 1728707) (lf 1728707)) (node (lf 141303419363505) (lf 7674737335355692335136) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256524826167014998022) (lf 95666572050478) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1405189058262794264) (lf 138552827412566) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711885001) (lf 6936615359831718608908) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 7969876248729490063420) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297054836638056472) (lf 1135002771930857500) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 13758963909) (lf 1144050653250650202) (lf 13758963909) (lf 13758963909)) (node (lf 1859779) (lf 7231799294908138962958) (lf 1859779) (lf 1859779)) (lf 9445881521099197104318))) (node (node (node (lf 106501) (lf 3342661) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 963872580610506782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 1022431475360464928) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 8560145016600784257046) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961228892078224) (lf 11677679662) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 2007237) (lf 1044959920737026108) (lf 2007237) (lf 2007237)) (node (lf 9445818463007429755056) (lf 8560280130087163756576) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805780631) (lf 927853682484691020) (lf 10805780631) (lf 10805780631)) (node (lf 1126003273486450858) (lf 136355548954736) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1826911) (lf 7674566187574735667212) (lf 1826911) (lf 1826911)) (node (lf 136905775456441) (lf 1153042463503122492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88255274414894044227608580) (lf 13825064988) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093574) (lf 1022408384273760268) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 7969714093854136991758) (lf 57731273252903) (lf 57731273252903)) (lf 3383707))) (node (node (node (lf 139269) (lf 3211601) (lf 139269) (lf 139269)) (node (lf 6936768500368374268044) (lf 963882476215304222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491791) (lf 1022435873675477028) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 8117306070738196004896) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 95666571690012) (lf 3288473615) (lf 3288473615)) (node (lf 12416622771) (lf 138550545711156) (lf 12416622771) (lf 12416622771)) (node (lf 135804250415303) (lf 140754334285892) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 6936804530807277813808) (lf 2023603) (lf 2023603))) (node (node (lf 4093911069) (lf 125353386082394) (lf 4093911069) (lf 4093911069)) (node (lf 139100905971885) (lf 8855464088253328293964) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699579599) (lf 6936804511016068513804) (lf 140202699579599) (lf 140202699579599)) (node (lf 1007707) (lf 1153040265822011472) (lf 1007707) (lf 1007707))) (node (node (lf 10847144907794660253702) (lf 1135019264605519900) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 1022399588314824718) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 8117414147233648443406) (lf 66528037642343) (lf 66528037642343)) (lf 3326223))) (node (node (node (lf 1384601) (lf 3490139) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 1144031961552699422) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 1044959919260631078) (lf 14027448525) (lf 14027448525)) (node (lf 16175194319) (lf 7010609512704666730528) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 9060433950) (lf 14027071633) (lf 14027071633)) (node (lf 16577405095) (lf 1026922976333479994) (lf 16577405095) (lf 16577405095)) (node (lf 1549304248486510664) (lf 1022439175700070488) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16712114405) (lf 1153030368069730352) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121423) (lf 125351036698652) (lf 34636831121423) (lf 34636831121423)) (node (lf 1597507) (lf 1144027563506221134) (lf 1597507) (lf 1597507)) (node (lf 14832771233) (lf 8191291194421656813580) (lf 14832771233) (lf 14832771233)) (lf 9335178535360133824700)) (node (node (lf 7046897705) (lf 1144031961552699420) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 1130525561790906382) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 1153043559927758862) (lf 136904835899593) (lf 136904835899593)) (lf 3195173)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 11543085086) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 140754333909014) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 8191147084731138834454) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017453136398098436) (lf 3375473) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11216124826914660876304) (lf 125355869110316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832836819) (lf 1130525564609478712) (lf 14832836819) (lf 14832836819)) (node (lf 141303419347153) (lf 8560181050895361425440) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118207768879251) (lf 13691314252) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 16107044954) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905995) (lf 5903633720499123699724) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114783975) (lf 8117459208518689669180) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805772432) (lf 1035926877187244060) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 9298240002412830916708) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 8117243010447808053262) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304358969585))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 103915460059301) (lf 1144016568389681182) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 1130524463487221792) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 8191246163922941165590) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723245044590043142) (lf 3416479) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550840499) (lf 136351119769646) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 936853182742134846) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 1153049058693939232) (lf 974931) (lf 974931))) (node (node (lf 1515673) (lf 1035940073541779532) (lf 1515673) (lf 1515673)) (node (lf 33539064504349) (lf 8412643151291691417676) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451407) (lf 8560009903114404757516) (lf 69825364451407) (lf 69825364451407)) (node (lf 141303956185273) (lf 1153035866567475262) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99517413531813) (lf 15435874332) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 1130506869958737932) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 1153009475066789902) (lf 131407277777095) (lf 131407277777095)) (lf 3260681))) (node (node (node (lf 598033) (lf 3342673) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 1135019264605519902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 1044959919126413348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 7010555469509138186272) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 117656804573212) (lf 5435957261) (lf 5435957261)) (node (lf 12416622757) (lf 112162668904506) (lf 12416622757) (lf 12416622757)) (node (lf 118211661586583) (lf 1022439174492110918) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 1153022671488221232) (lf 1859795) (lf 1859795))) (node (node (lf 6241624093) (lf 1035953267681312868) (lf 6241624093) (lf 6241624093)) (node (lf 138551150198956) (lf 8855473095452583051340) (lf 138551150198956) (lf 138551150198956)) (node (lf 17248805085) (lf 7231970430594467725324) (lf 17248805085) (lf 17248805085)) (node (lf 2056379) (lf 1153043564356943952) (lf 2056379) (lf 2056379))) (node (node (lf 15503581351) (lf 1026933971449659420) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 1022407284896333838) (lf 14564335817) (lf 14564335817)) (node (lf 108807751456828358694338600) (lf 1153025967741452302) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277079))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 139646433181726) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 1022420481317765168) (lf 14027448465) (lf 14027448465)) (node (lf 16040911023) (lf 8560136014899087638560) (lf 16040911023) (lf 16040911023))) (node (node (lf 188435) (lf 138547525812254) (lf 188435) (lf 188435)) (node (lf 16577454247) (lf 125358016593996) (lf 16577454247) (lf 16577454247)) (node (lf 12691900403601495359512) (lf 140754334449752) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 1153042462697816112) (lf 2072821) (lf 2072821))) (node (node (lf 4228112407) (lf 138546786844700) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9372062995410194464846) (lf 13356277955) (lf 13356277955)) (node (lf 17248755873) (lf 1153040261258608652) (lf 17248755873) (lf 17248755873)) (lf 14093884496544902398014)) (node (node (lf 15637749927) (lf 136347495645212) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1022405086409916438) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 6493974572352735019030) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 963865983540641822) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1022418281220735008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 8191183113528157863958) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 9371864818334892130348) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728709) (lf 1022421581634715708) (lf 1728709) (lf 1728709)) (node (lf 141303419314353) (lf 8191291205416773091360) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1253401) (lf 15435874311) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 126459138850916) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605901) (lf 1153003977374351372) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023655) (lf 8191291220809935880252) (lf 2023655) (lf 2023655))) (node (node (lf 11476967587) (lf 927843783054671900) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9298276032309361573990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 6125039686479826386958) (lf 130307766132901) (lf 130307766132901)) (lf 17249050873))) (node (node (node (lf 1171591) (lf 3457357) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 737310) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 140752723378208) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 1153040261929697302) (lf 8389501005) (lf 8389501005))) (node (node (lf 783705509597364358) (lf 3359103) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466531) (lf 1026916379263713326) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 140754334236734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 8560081973902582349860) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 113258758094926) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860061) (lf 9298086866831360507980) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232641437727) (lf 8191093036038052151308) (lf 52232641437727) (lf 52232641437727)) (node (lf 9445854497302812360888) (lf 8560226106682844512324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1026915284316102818) (lf 17046683676) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973286981) (lf 1022431474018287628) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1153012773601722382) (lf 131407143297191) (lf 131407143297191)) (lf 3195149))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 1117005965339246622) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 1022420480646676518) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 8560081971703559094304) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 131948911755271) (lf 9731956877) (lf 9731956877)) (node (lf 16443154597) (lf 125356808634426) (lf 16443154597) (lf 16443154597)) (node (lf 135804116066455) (lf 1022435876628267088) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 7674692308155511570480) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569869) (lf 1080990363466727526) (lf 51131384569869) (lf 51131384569869)) (node (lf 69823216705583) (lf 8412679181188222074958) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967054497) (lf 8560136003903971360780) (lf 14967054497) (lf 14967054497)) (node (lf 14020088513050675216444) (lf 1153049062720471132) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3288670247) (lf 1135020364117164060) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022421578547707918) (lf 1663051) (lf 1663051)) (node (lf 128108608659625) (lf 8117504219226196017166) (lf 128108608659625) (lf 128108608659625)) (lf 3195163))) (node (node (node (lf 9597722763) (lf 3457381) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1135032458745249822) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 1022435874480783408) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 8560145022098342395936) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 918828887084204039) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270054) (lf 117661569302606) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564384921) (lf 140752723869788) (lf 14564384921) (lf 14564384921)) (node (lf 2007221) (lf 8117504242315940200504) (lf 2007221) (lf 2007221))) (node (node (lf 6375858207) (lf 1035922479140667420) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153043565163249824) (lf 1153049057351761932) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 141304358953151)) (node (node (lf 12416589993) (lf 1080989262411497500) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 1022413882503069718) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 7231844335302459260950) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 3959791659) (lf 1117019159478976540) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 1022431474689376278) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 8191075027137100775446) (lf 909387) (lf 909387))) (node (node (lf 909820592747806859) (lf 3211625) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8781505959233624260750) (lf 1144052852273938462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 140754334122032) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 8117450185926272122912) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1482905) (lf 11677319173) (lf 1482905) (lf 1482905)) (node (lf 1515577) (lf 14362034262) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 140753059471464) (lf 1777865) (lf 1777865)) (node (lf 8523800679) (lf 1153042463234687032) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 1026916379263352860) (lf 1318945) (lf 1318945)) (node (lf 11953940561512800755716) (lf 1035953265466703962) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843875) (lf 6789077437138304417806) (lf 843875) (lf 843875)) (lf 9445881521099734106334))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1080962874132037662) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 1022424878290599968) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 1153024868766679062) (lf 2056363) (lf 2056363))) (node (node (lf 112161729937549) (lf 3408249) (lf 112161729937549) (lf 112161729937549)) (node (lf 8855234388183685070992) (lf 112161863598126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2007257) (lf 1022438074309378108) (lf 2007257) (lf 2007257)) (node (lf 8892402629997261095088) (lf 8560262115688654241824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972959257) (lf 16643981319) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559979) (lf 131956831289446) (lf 105016045559979) (lf 105016045559979)) (node (lf 2072797) (lf 6936696424625011425292) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164280) (lf 1153040264479834172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894341157) (lf 1135009369000722460) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1022405085738827788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 7231844330904412749838) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326211))) (node (node (node (lf 204807) (lf 3457359) (lf 204807) (lf 204807)) (node (lf 130304812884133) (lf 16912449566) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 1022420480512458788) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177933) (lf 1153049058022850582) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 12080332852) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881991) (lf 1022439174357893188) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 1153024869840420902) (lf 2056439) (lf 2056439))) (node (node (lf 6107389983) (lf 1080981567373705302) (lf 6107389983) (lf 6107389983)) (node (lf 103916399665325) (lf 1117004865827717196) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967038159) (lf 8117360102938608271372) (lf 14967038159) (lf 14967038159)) (node (lf 2056315) (lf 1153035867104346182) (lf 2056315) (lf 2056315))) (node (node (lf 10846892702916925472774) (lf 1035940071326973980) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 1044959917515800588) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1153018271159943182) (lf 1908841) (lf 1908841)) (lf 3211535))) (node (node (node (lf 1253521) (lf 3359067) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 1080981565829988382) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226540220432) (lf 1022435873809694758) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7449731119) (lf 8191183119025716002848) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 1105950) (lf 11879456909) (lf 11879456909)) (node (lf 12819308695) (lf 7600977394952135344186) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061472918) (lf 140752723771472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 1153024870511509552) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 113254932398108) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866543) (lf 1035941170838716494) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248788697) (lf 8117459182130410602508) (lf 17248788697) (lf 17248788697)) (lf 9445872513900345131228)) (node (node (lf 7046766629) (lf 1080981565829988380) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1022438071222370318) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803301) (lf 8191345238716696985614) (lf 136905372803301) (lf 136905372803301)) (lf 3244321)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 1135043453861691420) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 1130525562327777302) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 8191102048734865047574) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 102266124582956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 1022435875017654328) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 7969885240535582031904) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84023517438318590189256710) (lf 12080701492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511308765289616048152) (lf 139652339056726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711884953) (lf 7674485122781442850828) (lf 16711884953) (lf 16711884953)) (node (lf 16712130791) (lf 8117450201319434911804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297054836638056464) (lf 12080021532) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15369576645) (lf 1144052852273938522) (lf 15369576645) (lf 15369576645)) (node (lf 1859747) (lf 7305586271203111387150) (lf 1859747) (lf 1859747)) (lf 9408965512754617893054))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 1026922976333217822) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 1130517866417356832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 1153025968278323222) (lf 7584194661) (lf 7584194661))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 125356003328046) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691524) (lf 1130531062436134972) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974965) (lf 1153042461624074272) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 963882479503720524) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078634) (lf 139654620758136) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909938767) (lf 7969714092754625363980) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956283577) (lf 8560289152679581302844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99517413499043) (lf 14362001436) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1022413881831981068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 8117288046444081840142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178761))) (node (node (node (lf 598021) (lf 3244369) (lf 598021) (lf 598021)) (node (lf 8707709976289488486564) (lf 112156226453534) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 1022438072698765348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 8117315077937450762272) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 1105948) (lf 5435957263) (lf 5435957263)) (node (lf 12685058227) (lf 139650057355316) (lf 12685058227) (lf 12685058227)) (node (lf 119311441649815) (lf 1022431477910601798) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 7674674293757002055728) (lf 2056419) (lf 2056419))) (node (node (lf 6241394717) (lf 126452897726554) (lf 6241394717) (lf 6241394717)) (node (lf 103916332548268) (lf 9150611993433217990732) (lf 103916332548268) (lf 103916332548268)) (node (lf 139652943757518) (lf 8117396131735627300876) (lf 139652943757518) (lf 139652943757518)) (node (lf 1007675) (lf 8191345275000580702288) (lf 1007675) (lf 1007675))) (node (node (lf 11745435815) (lf 1144026463994478620) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 1130485979371716622) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 8560136005003482988558) (lf 66527500754985) (lf 66527500754985)) (lf 3162391))) (node (node (node (lf 1646745) (lf 3277151) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 125351037190174) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595533) (lf 140752723427366) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194287) (lf 7305757417884556427296) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 125353386082334) (lf 14027202705) (lf 14027202705)) (node (lf 16577405079) (lf 1135009369000984634) (lf 16577405079) (lf 16577405079)) (node (lf 1549287205854838808) (lf 1130525566756962392) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2040053) (lf 1153035865627951152) (lf 2040053) (lf 2040053))) (node (node (lf 52229017165839) (lf 126450682544156) (lf 52229017165839) (lf 52229017165839)) (node (lf 4765294659) (lf 8486529207877977800782) (lf 4765294659) (lf 4765294659)) (node (lf 17248788641) (lf 1153035863212032012) (lf 17248788641) (lf 17248788641)) (lf 2089087)) (node (node (lf 11342766245) (lf 125351037190172) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 1044959917650018318) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835899561) (lf 1153049057485979662) (lf 136904835899561) (lf 136904835899561)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1080958476085461022) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 1022407286104293408) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 1153018271696814102) (lf 1941675) (lf 1941675))) (node (node (lf 95117487743115) (lf 3408241) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524526761) (lf 138550008840236) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564352197) (lf 1044959920468590648) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347121) (lf 1153030366995988512) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429659287) (lf 14362402902) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 16643981402) (lf 16711622825) (lf 16711622825)) (node (lf 6376087627) (lf 7010438364923710062604) (lf 6376087627) (lf 6376087627)) (node (lf 17114783959) (lf 8191246184813662093372) (lf 17114783959) (lf 17114783959))) (node (node (lf 1335331) (lf 1080962874132037660) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 9298276031209849946212) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 8191029986742780477454) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17249067257))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 13690830878) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 1022439171941974048) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 8191291199919214952470) (lf 8389501029) (lf 8389501029))) (node (node (lf 96216999387275) (lf 3441021) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170915) (lf 138550143057966) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1022435875420307518) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 8560036937906308562980) (lf 974899) (lf 974899))) (node (node (lf 1777817) (lf 1080976068271767559) (lf 1777817) (lf 1777817)) (node (lf 68723570860085) (lf 8486430127586663841868) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 1153009474932572172) (lf 52232909873183) (lf 52232909873183)) (node (lf 141303956054201) (lf 7674737355146901635140) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 125905692598437) (lf 16107044892) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 1022421578413490188) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 7969732108252646506510) (lf 135805324288199) (lf 135805324288199)) (lf 3293449))) (node (node (node (lf 335897) (lf 3424599) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 1144026463994478622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 140752723410980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 7674638256163890004000) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 125351036682247) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 113262180548666) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1044959921408114758) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 7010609521500759752752) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477261) (lf 1080989262411497479) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150149804) (lf 9150621000632472748108) (lf 138551150149804) (lf 138551150149804)) (node (lf 14967087265) (lf 7674692288364302270476) (lf 14967087265) (lf 14967087265)) (node (lf 2072701) (lf 1153049061915164752) (lf 2072701) (lf 2072701))) (node (node (lf 8486285992611741450374) (lf 1035941170838618140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1022408384407977998) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205353373736) (lf 1153029266276384782) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293463))) (node (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1035953265466703902) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 1130506872374657072) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 1153024869437767712) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237139) (lf 139646432690181) (lf 1237139) (lf 1237139)) (node (lf 16577454231) (lf 126457528238156) (lf 16577454231) (lf 16577454231)) (node (lf 1549304248486395928) (lf 1022439175968505948) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549813) (lf 1153043562209460272) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375596055) (lf 139646432690204) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1117010363385856086) (lf 13624713411) (lf 13624713411)) (node (lf 17248690337) (lf 8191345237617185357836) (lf 17248690337) (lf 17248690337)) (lf 14093884496544365527102)) (node (node (lf 11879653541) (lf 138546787336220) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 1130491477466808342) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579048063144) (lf 6789122477532624715798) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 95663551791134) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 1022420480244023328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 1153022669743390742) (lf 1958059) (lf 1958059))) (node (node (lf 94567664820362) (lf 3506545) (lf 94567664820362) (lf 94567664820362)) (node (lf 132503030833321) (lf 1035922479141044268) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832836805) (lf 1022424880169648188) (lf 14832836805) (lf 14832836805)) (node (lf 132506789224625) (lf 8560226086891635212320) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 15436144742) (lf 2214797335) (lf 2214797335)) (node (lf 1116994424494424216) (lf 131956697071716) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 51133398229021) (lf 6051252709085342334988) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023639) (lf 8560226102284798001212) (lf 2023639) (lf 2023639))) (node (node (lf 11476983971) (lf 102260621656092) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 9298276037806919712880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644005) (lf 6493974567954688507918) (lf 134705812644005) (lf 134705812644005)) (lf 17249050865))) (node (node (node (lf 1237127) (lf 3490125) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 15301640222) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945487) (lf 140754333990944) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389500973) (lf 8191345243114743496726) (lf 8389500973) (lf 8389500973))) (node (node (lf 927820697673220230) (lf 3383707) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466515) (lf 1116988373153300526) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 1022425980218163268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 1153018272636338212) (lf 2056437) (lf 2056437))) (node (node (lf 2080612371) (lf 1135020364855738446) (lf 2080612371) (lf 2080612371)) (node (lf 33538661785629) (lf 8486466156383682871372) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 1153011673955860492) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812229816) (lf 1153035866970128452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1026919682362613922) (lf 927853678659469340) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7047028805) (lf 1022435872064864268) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 6789194530728616263694) (lf 135805189808295) (lf 135805189808295)) (lf 3244301))) (node (node (node (lf 1187975) (lf 3227993) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1135020364117164062) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1130506871703568422) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 1153018272367902752) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 136347495137287) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 126456320278586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1022438075651555408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 7969840213335401267248) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214846487) (lf 1135033558995271782) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705567) (lf 9150548944137946316878) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248805073) (lf 1153024868095590412) (lf 17248805073) (lf 17248805073)) (node (lf 14020088513050138345532) (lf 1153049062854688862) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825541159) (lf 1144027563506122780) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1022424877082640398) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 8191291195521168441358) (lf 136905372803303) (lf 136905372803303)) (lf 3244315))) (node (node (node (lf 11476770955) (lf 3359079) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 1117019159478976542) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579089) (lf 1022438073504071728) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 1153025968949411872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 1026915279751708679) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270038) (lf 13825163342) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16711885015) (lf 140754334482524) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 1153035866164822072) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 1080958476085461020) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 8855473100950141190230) (lf 1613893) (lf 1613893)) (node (lf 1153043565163184288) (lf 5903633721598635327502) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 141304358887615)) (node (node (lf 15637815465) (lf 1117018059967332380) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1022418280549646358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 7305631311597431685142) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440941))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 1135033558256893980) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1022435872735952918) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 8560009908611962896406) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 95669054717996) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1022424879901212728) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 8191237162221244547104) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12080840850) (lf 11678048302) (lf 12080840850) (lf 12080840850)) (node (lf 1405154423310975000) (lf 126458199326806) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2040025) (lf 140754334580840) (lf 2040025) (lf 2040025)) (node (lf 8523800663) (lf 1153043562746331192) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625473221738958618640) (lf 1035923578652311580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13758931139) (lf 1135032458745249882) (lf 13758931139) (lf 13758931139)) (node (lf 1876195) (lf 6936651389728249266190) (lf 1876195) (lf 1876195)) (lf 9445881521099734106302))) (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 12482723870) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1022425977802244128) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 8117423158830949711894) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328720) (lf 113261375242286) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1810629) (lf 1022439173821022268) (lf 1810629) (lf 1810629)) (node (lf 9445818464107209818288) (lf 1153040262600785952) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5973155865) (lf 16912539772) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 136354877866086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 7010483400919983849484) (lf 16980353229) (lf 16980353229)) (node (lf 141303956299993) (lf 8191345264005464424508) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88253503491431971867082756) (lf 1144016568389681180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1130491476795719692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 7305631307199385174030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3416479))) (node (node (node (lf 335879) (lf 3490127) (lf 335879) (lf 335879)) (node (lf 130303739076749) (lf 17046683678) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439662223) (lf 1022425978070679588) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177901) (lf 7231862355198526914592) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 1044959921273897028) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1153035864956862502) (lf 2023651) (lf 2023651))) (node (node (lf 10404368998033204068362) (lf 1117010364392734806) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 139100906021045) (lf 1144026463994593356) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587351) (lf 8191147079233580695564) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 1153043563685855302) (lf 1024123) (lf 1024123))) (node (node (lf 88859811084653856798556166) (lf 1080976068271767580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 140752723214348) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 8191183109130111352846) (lf 62129454243941) (lf 62129454243941)) (lf 3244303))) (node (node (node (lf 1384593) (lf 3391835) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 1117010363385823262) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540187664) (lf 1022438072832983078) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194343) (lf 8560118000500578123808) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 113258757996574) (lf 14026940557) (lf 14026940557)) (node (lf 16577454265) (lf 927843783860142138) (lf 16577454265) (lf 16577454265)) (node (lf 9076798001593970114710) (lf 140754334384208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8191237171017337569328) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121431) (lf 117653515780124) (lf 34636831121431) (lf 34636831121431)) (node (lf 17114325167) (lf 1117005965339344974) (lf 17114325167) (lf 17114325167)) (node (lf 14832836769) (lf 8191246158425383026700) (lf 14832836769) (lf 14832836769)) (lf 9445872513900345131196)) (node (node (lf 3825606697) (lf 1117010363385823260) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1130524462279262222) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1153042460416114702) (lf 132506789388489) (lf 132506789388489)) (lf 3277089)))) (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 1144050653250650140) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1044959918186889238) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 6936768487716607623190) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3506539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 117659287601196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1022438074040942648) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 8117459193125526880288) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777027746147745798) (lf 98965106933812) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 15301640282) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 8190993956846249820172) (lf 16711884953) (lf 16711884953)) (node (lf 16712130775) (lf 8191237177614407335996) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297054836638023696) (lf 918833285130780700) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369609413) (lf 9150621013826612281444) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 7674521152677973508110) (lf 1876069) (lf 1876069)) (lf 141304359002361))) (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 1080966172666970142) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465358) (lf 1022435873407041568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 8191237156723686408214) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370651179753903570950) (lf 3375485) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 126455514972206) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 140752723607612) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 8560289137286418513952) (lf 958547) (lf 958547))) (node (node (lf 14563877015) (lf 1026932871938015239) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 8117288045344570212364) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238713) (lf 1153043563014766652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125905692565667) (lf 737308) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1022418279878557708) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 8191075022739054264334) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529))) (node (node (node (lf 204817) (lf 3260753) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 1080976068271767582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 1022439172210409508) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 6789194540624220913696) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 112159246352412) (lf 2214731789) (lf 2214731789)) (node (lf 12148170917) (lf 1116991671688183860) (lf 12148170917) (lf 12148170917)) (node (lf 122609976631495) (lf 1022435875957178438) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 8117396151526836600880) (lf 2056403) (lf 2056403))) (node (node (lf 4093878285) (lf 138547525812314) (lf 4093878285) (lf 4093878285)) (node (lf 1135011022429913260) (lf 9298185946023162839116) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14967087321) (lf 8191183108030599725068) (lf 14967087321) (lf 14967087321)) (node (lf 2072827) (lf 8560280156475442823248) (lf 2072827) (lf 2072827))) (node (node (lf 11745419427) (lf 963883575726948380) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 1022405085873045518) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 1153024868229808142) (lf 66528037642341) (lf 66528037642341)) (lf 3211543))) (node (node (node (lf 1646761) (lf 3318163) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 131948912263198) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 140754334040102) (lf 14027448521) (lf 14027448521)) (node (lf 17114718439) (lf 8117414157129253093408) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 126452897726494) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12013854871) (lf 117661435084876) (lf 12013854871) (lf 12013854871)) (node (lf 1549304248486510616) (lf 1044959922616074328) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16712114357) (lf 1153040263674527792) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030448159) (lf 131948911771676) (lf 52231030448159) (lf 52231030448159)) (node (lf 5033746499) (lf 8855464089352839921742) (lf 5033746499) (lf 5033746499)) (node (lf 17248755921) (lf 8117540246923703418892) (lf 17248755921) (lf 17248755921)) (lf 14093884496544902529118)) (node (node (lf 11879653543) (lf 126450683035676) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 140752723230734) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 6051252714582900473878) (lf 136905372803273) (lf 136905372803273)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 1135001672419213342) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 1022408385615937568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958115) (lf 7969822184643240591382) (lf 1958115) (lf 1958115))) (node (node (lf 112709673787531) (lf 3441009) (lf 112709673787531) (lf 112709673787531)) (node (lf 132503030849709) (lf 139649520484396) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777875) (lf 140752723574840) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 7969930276531855818784) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 737285) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 16912449626) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 8117243009348296425484) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089207) (lf 1153030368875036732) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 12482723868) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 9372063007504822370404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 8559964868217642598414) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 17249067249))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 13825064990) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945543) (lf 1130525562998865952) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 1153035863883120662) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198713999) (lf 3473789) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 999903577525436478) (lf 65426915254295) (lf 65426915254295)) (node (lf 811059) (lf 1153012775078117412) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 1117004866834595916) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 8855365009061525962828) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 7231862344203410636812) (lf 69825364451359) (lf 69825364451359)) (node (lf 136904835801273) (lf 8117459212916736180292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125906229502117) (lf 16643981340) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1022424876948422668) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 1153011674090078222) (lf 135805324288167) (lf 135805324288167)) (lf 3326217))) (node (node (node (lf 598041) (lf 3490135) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 963883575726948382) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1022413883576811558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523751535) (lf 8117360113933724549152) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 126450682527751) (lf 5436088337) (lf 5436088337)) (node (lf 16443187381) (lf 117660227125306) (lf 16443187381) (lf 16443187381)) (node (lf 122609976533143) (lf 140752723689542) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 7231970450385677025328) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521677) (lf 1080989263955099748) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 9298276018015710412876) (lf 1564735) (lf 1564735)) (node (lf 14967054545) (lf 8117414146134136815628) (lf 14967054545) (lf 14967054545)) (node (lf 14020088513050675347548) (lf 8191345279398627213400) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1384489) (lf 1080977167783411740) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022413881966198798) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 8117459183229922230286) (lf 132506789404901) (lf 132506789404901)) (lf 3326231))) (node (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 105015105904783) (lf 1080989262411497502) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 1022425978875985968) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 8117423164328507850784) (lf 17114718383) (lf 17114718383))) (node (node (lf 1466515) (lf 139647037456414) (lf 1466515) (lf 1466515)) (node (lf 16577257623) (lf 138552156323916) (lf 16577257623) (lf 16577257623)) (node (lf 1777879) (lf 1130525567025397852) (lf 1777879) (lf 1777879)) (node (lf 2007269) (lf 1153049059767681072) (lf 2007269) (lf 2007269))) (node (node (lf 4228112399) (lf 11543085084) (lf 4228112399) (lf 4228112399)) (node (lf 13624729795) (lf 1135024762163773526) (lf 13624729795) (lf 13624729795)) (node (lf 1153043565163249872) (lf 8560280119092047478796) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 115457101795695841518534718)) (node (node (lf 12416524453) (lf 139646433181724) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 1022407285433204758) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855486620552901755048) (lf 6936696430122569564182) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227943)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 1035923578652311582) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1130506871300915232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 7010609507207108591638) (lf 1859787) (lf 1859787))) (node (node (lf 112159850864778) (lf 3424627) (lf 112159850864778) (lf 112159850864778)) (node (lf 132503030833297) (lf 98967723868206) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810649) (lf 1130512370738184252) (lf 1810649) (lf 1810649)) (node (lf 141303419117745) (lf 1153035864554209312) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410071) (lf 16107044871) (lf 3825410071) (lf 3825410071)) (node (lf 4228358203) (lf 136354743648356) (lf 4228358203) (lf 4228358203)) (node (lf 68725718605853) (lf 6125039685380314759180) (lf 68725718605853) (lf 68725718605853)) (node (lf 2039929) (lf 1153035866433257532) (lf 2039929) (lf 2039929))) (node (node (lf 8338730055520019054755) (lf 1026922976333217820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 9372081032898448162936) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 6789122473134578204686) (lf 128108474179749) (lf 128108474179749)) (lf 17249018097))) (node (node (node (lf 1368199) (lf 3359055) (lf 1368199) (lf 1368199)) (node (lf 130304812916909) (lf 15435874334) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 1022408385884373028) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 1153042460952985622) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 8855473078959908634670) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 1022431477776384068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 1153024869706203172) (lf 2007267) (lf 2007267))) (node (node (lf 3959676957) (lf 117656804606038) (lf 3959676957) (lf 3959676957)) (node (lf 68723570810925) (lf 8855401037858544992332) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364353055) (lf 8117315066942334484492) (lf 69825364353055) (lf 69825364353055)) (node (lf 9187586568371679461560) (lf 8560262135479863541828) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026919682631049378) (lf 963882476215304220) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5973352521) (lf 1022438071088152588) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 6936768483318561112078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293453))) (node (node (node (lf 1253511) (lf 3277145) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 1144027563506122782) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 1022424878693253158) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 6936804522011184791584) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 94567060045854) (lf 11879456911) (lf 11879456911)) (node (lf 12819308723) (lf 136351925076026) (lf 12819308723) (lf 12819308723)) (node (lf 8191327264458147414166) (lf 1130524466708447312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 8117414165925346115632) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214846479) (lf 102258473943068) (lf 2214846479) (lf 2214846479)) (node (lf 69823216607263) (lf 9298122896727891165262) (lf 69823216607263) (lf 69823216607263)) (node (lf 14966988961) (lf 8117423153333391573004) (lf 14966988961) (lf 14966988961)) (lf 114852565098911132447113276)) (node (node (lf 7046766631) (lf 117653784674332) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022425976594284558) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404841) (lf 1153035863346249742) (lf 132506789404841) (lf 132506789404841)) (lf 3490079))) (node (node (node (lf 13624254603) (lf 3424615) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1144040757645852702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 1022439173015715888) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 7305793446681575456800) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957907) (lf 1035922479140667399) (lf 12147957907) (lf 12147957907)) (node (lf 1107986675349635222) (lf 126457662455886) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384921) (lf 1044959923018727518) (lf 14564384921) (lf 14564384921)) (node (lf 8523817079) (lf 8117540271112959230008) (lf 8523817079) (lf 8523817079))) (node (node (lf 52228882882575) (lf 1135001672419213340) (lf 52228882882575) (lf 52228882882575)) (node (lf 11953832472922519257092) (lf 9150621006130030886998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153043564894748832) (lf 6051207674188580175886) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 141304358756543)) (node (node (lf 15637881001) (lf 1135032458745249820) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1022420479572934678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909421) (lf 7674566193072293806102) (lf 909421) (lf 909421)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p28931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6e3a287ae923b1f940c8450d89021cdc2f8850c923312e421589388a1b14340388911807e00f436286d105fd201e40588068f773ed43dd489f807a00fc18146b98dce22a444f86b8921b120403849079142217247cc7e1118f22ac3e1488d90ba207e45087e49037206c5af8b76903714bc29c8b68902f1c1432e845308a214ac1c987771fca16b23a2c8ad0f75144e09c834f81d201c218dc03d007e0bfa157c31b20ae1b3436286190d7a1a8c350873b20a207ec07682af00e23e6c02085c1069e2572157c6e30c6a03b435e86c50e7641442c182ae869f341c63785ab19b10abe30c86cd0d8a3e6c2e081fb00e201043a98911123a0abc14b88f906723174189834e855f1d4449487050cba24643a989110e8a241c1ad82070626243419a82af0642206440b881b113622a440f888d113e231c30586b90a261dda18dd0570d9a1b1430c87530d7a412c18d8adb0bca1a8c350873b0b4607ec07680711f3601042e089271222247462e8339066a23e40db890c98bb32b462e85ab193d415e36286190d7a17bc350905587a61ce2829c0eb00e12b6e8258cb120a61d4c56d505396420cec4d8431ba0961b143a986bd20a232c482785e51642179418d50518d8a1af439c813b0e750c6e18d833515b5412e82586c50d7a141c39e504f8a1a1cf24a5c94b00e12d6e297853316b541363f587aea0971d4c8244fbf80b63efc42f504985a20d42823c5230839410682087b0a08b0efc09284f508d2410e42e90419142213281fc29f00e11ece02d87b3112240f642f84f48fdb22843f6503b81c201c281cc13b00e140de27c84e096bf14cc5af4ff18ea219dc7f84fdb8ea21c4c33787869f8f1d3c7e3485591522152444c60b0cfe3f6c444488b8cb21174305888b0859211e4398846a06b03b403850138c221834809488191362202819c6130c1a11342b784de8ee30e8c2df46b58e921dc435a8320a063204c457483f917a20fa7e6c5851f9940be382865d0edd40b60e98280a057037c05e5029872a16b2813c6c3057e12b41c38028a04b07ec18e502388da1142810c3e3082d407e1e880708fb322ac3ec501d9f7e016a80dc7e510172284405501983f217ea445c88b11662102407c86f101d405e24384bca02b13dc80150138e2e1e12808c5b90bf1403e32286a0a01b18243b7500b8cae1dba45dc88d0c1522c6334878490cf1c543c247a78f4e22c23d5c45d0d09182628f874b117622fc3d587a7115e219c30486010eb93f5e3a583df0c763f5a804c2130c51401e3a9821306ca19dc3c686cb065940161c78416a00712242704865917a21923bac7490ee9400633087748f1719a43c54f6b8ea63daa153c48b091a00a2151c2a700ce0a8a7ffc75306c617d2272c75306c61e3226fc4e50d92137a7fec66b0c513fee1f583e900513fe63a487571fef3f0c7fac7490e0a19743b845b18b0a16c27f9c5890ce20e8c38c85c29fb30f8c7ec4ff186ca1e1a7f7c3670f0d3fb62c4858d03a93a2e3d588890c1521ae3238e8b049a0a5c0ea47a98f5221aa7f5c63b0a363df629987490d5e1d5c45787ab10ca22ec7bb46af8a660f8433087490d5a1abc3b78f7d0a2d3fa645988669fcf0f9c1f280289efb3df44334fe59f9e23027f1c58b0b1a00a27f0c7070a721dba41dc89b10753f7e45888b311293f767b288929fb722f44494fd98ca63e7a7ebc8bf0f4e219c45d87ab115e146c3ab86af0a2d3f563a487709fa7161c37886490b453f462c3864d1f3d3f0e7e188ba9f9f22a443f4f679ece182a7e6c3950b613f2e07282a89f93182c434889b111918263a5851f0a2e1abc3ad425b8c061824342825b085d1dbe3a4876e9f8f149437987649c2305747084fc590ca3f0e45e88ae9007226c4014fc19f66041a7dfc8910f653ef615e86d901fa0bf27ddc373074d3ee60f6819903793ede11e809c9f6b22b43f14fb381f203dc36c432785660c9a7d8c71d02313ebe33680a5013a191403f82150c513eb615882fc9f570ac415e81069ec31c6c7b04439878e10e42414e5b9f56393c0f58e5a9f57079c0f48e669f5304cc03845bb8b1216ec3144fa7833206ea7d2c04106ee0f8c1d24e8b83de07b41264e899f4a3a241dc8e9c9cff39fc1d983b11d0139fe74583b91cfd3e961e083bd1d013e867d08fa307560ea421b8373082d3e8e1e283c7082d3e862208f5e9f3f1d4c10686289f3b19c41f186289f3700fc0f880709f33079c1834f978266041a7cac4d5099e1b627c9c13703253e4602083cb00e13e3e759867d1d3d3e3611e82aa9f1716243a887130db13e2604e809f0ca609327c3c0e303252b1e1ea87330d3217ea3f5c8ad0fd50c6e18d85e5158d20b6455882c88ef11dc0384f85841a0caa7c1c0e5013d3e061ea80709eff141c2bd45018e1e140426e4813917a204a7bec7a7117d08ae31f822a8b2f160c37386390b2d3dee2c385a09ef31c7436c4f778e9219841f0876f0d66145a7bac2b90db106ce0d980709ee7161c1c785a69ee31b9431e833f0eb13dbe3a982b9064d205645f88b3102908ae044822a9edb0abc1904f6b8572084c1934597834a165a2ffc74910ca219c3d587a7115e22fc3ab85ff0edd3da63e188ab10913d9e459888a9ecb22f445d4f638de61daa7b0c5890ce6074c2e14f5f86ee0eb22fac7170f1917ce2f9806f0be9) (q (ReplayFast.packedGroup 6 0x1d5a841c0e1018141ae33a8866a08b193c2948764a067121c28d83df0a2d40a633a90278a921e127f7c1fd0bed3e861f085169f1b18d43af4f8583fa17ea7bbc6750f0912ee421885509753db606f80c0889f186c2274bf586e60ea240bc749102d2f361609026917b00e484240938056024a445c3dd1115096e332825a91771d4c7c248b38076420a456c58720d522ae5e68bf490d700fc43548a982623f02453c0d720892286384902891371514819489980823e82448c5331eed223e3a88fee910f1d347b647b18b0a1ec2135c03f04d50d3e0fd834e90fb03947c645938b06164a2d6c5850b5906a601681a8834f00b40d34381805e0e021bfc02f06fd0e0e0178382811f00ac047409180560242045c02b01150236015808c821f00d4087410d806a0432088c0350221042e01a810a815b00cc05640b1806602c2057c033015d02ce01980b2838f00dc0e341c9806e07220e2c03703890e160178384835700b40d541cb806e072a1ccc03907310e6e01c839a872f00e41cb439d80720e723b9c7490ee516be2c285ae907322cc41c4877916621da439c8bd10f9209e44888268ff322443fc47c991221f22427c891109d20c64488830904b228441247f791421fda3e8c8a10fa120be450882e90af21cc42b483d90e620f23efc8730fbd21e644d88ba90e3226c44c486f9152229a431c8a910f1207640e8870905720744154853903a218a41ac81d10a5208e40e8834901321bc44347fb90de20223f9c86f0ff51fbe43787ee8f4722b43d147db915a208a3dbc8ad0fb51ed645587f28c17223c305405b8f6e016a3d7c7b500b51eb63d7805a8f4b1eb402d40158f4a00523d1c7a3002940063a4900086431d3419047578e8e1d5a3afc7470ebd1d763a3875c8eef1d243bb45178e96145a2cac5830b2941e60209078a0eb00ec83a44758c8e11d2815c03b205541062c490409bf711b46fd50638c8a418a157c74f055d1e2e3a8878a91631d4445848678ea2219a7d8c03d1f613ede0728fb69ec71d3c7b14fbb80823eea7f0c6611fc10c9e3a983269f4f07b47d34ac783fe2b1a0eac03f03a90ea602083a8875b01041d643a780820e9a1d2c04107490eae02083aa9ebf01047af47898ea21e223c3c7510f0d1e163a887848f1b1d443c645f58ea217d2196c75306591da63a78768833f16340cf437b8b160dea05fc03b017d030e01d80c28b8716242e14119807a0462060c03b018102ee01d80ba817b00ec05e45a38b0e168a2d2c5870b4917062c485c08b7f16242df43298ea60ca2195c75306553dc63a38f708b4f161c2d3476b8e9e1daa3b3c74f0ecd1d963a78764a0f700ec83d506f8e8e41ba2d0c6410b413fb601f8fec9a7b088c10f8d3ca10b0ecc286508381760204840c0830c5141fe1d4858b06f21b62247c48f092200a283ec6210c3e02147f1507b81c210d483a507986ee0e9a83bc6bf0d8e1ce283ac083017941ce01d803f050141c631c81a5044d41be3a5874917191dc6387866b0b1217743b8506d8082137a835c58d0c4206f412750698b0616145c8504f8dda413a23ac29f08e90c5618b83148e871c3c37684f90e791d063a086bb0e85419e097812d0e7937ee33583e308a50c5618a807096532ca41ca8b0a9b4b36940b88dfaa0cb380c0b88daca0c719ac23686a6a0c31bb4285873888eb19ac23a86a690eb3d9443a505f8dc618d43acc7470eb11ffe44d87fea0bb19ac23884548eb71d1c3ad4f6d840e3db2117c22f0c51416e0e1828704c1416633584710d4d415e33386a2908b226c42250518a5e1dba7fbc7471fee1d62260c4c10db11ff643c88a90ff9413630e86a6900322f4400504b83b231aa56dcadb00b5024e02d8adb0125410633385c09f6b19ac23886a09a0f1c3c64fc4fd0e71242628387388b43161c2d0487f90fe22a442145a18dd617942d0487b89f2137242ec89b10f51f0e01988ab0f8602ba3f4c7510ea609c41b447b18cba16b2367c467031e213c44887e68d8b22843d8805a8d7b214c0c4881d0fd11436233904100b5140e50c835b144d0abe28186bd0d8a415c15785f10c3214343538909195a19ec61e86cf0e6e217409a80709933016c82681a696bf3ee417f491190f222a445a485d9932048c67380d701ca037c14d8bc917e201d4019885d015e1f0c45587e1031d21763a8875302d60da465d46cf99ce1af43628cad187a035c38f8cf3077e0494233884d1142217427a45038d7a1b1482b82af0be2186428686a7121232b42ee867b0e3e108c6738c3d01ae140c39e8cf3024a1b3c1d58c9f01be2d7a367cce719e60efc21186cf0d8a12bc279885d114221342348911193e138c06f8beb825a01c2488c3ef074e3eec0108ccb07e63e0c5e4450399ce2444281807101be2fc464f8429098a340a488c4230756327c06f891084d709ac0ea4bcd82be2fac26b815d179932b6289834f0e792fd661b8bd109ae05c45fa4c5d90b21f3645587cc9223143c038434f826e0d3a484c6190c4600ec020845112221cdc4848c5d193f339c66c8c6f884e2fc262ec6cf007a010436284e3127233cc25a8cd8921300f4609450d855e415c24086c50d7a143439e869d0be224245afc31700e1207e0c4881f0fa124266798c850d9e1b143128619007a00ec01f804118262fc4637828119b2138c12e84b51211) (ReplayFast.packedGroup 6 0x3ee07e80fb0db1465e03d80db013a027c40a80bb07c619e487f40138026002c21380af072e208c3e551958252041c37d8fb11f561b628c9c0dd032510868c587a48833183430d841a882b10843098418880b105420286288d7b035c35e8462a3230afc10b832aa31f19342d1518d81ae213423184231029462e3da81c504ae02ea8c4c02b01a61e928c3c5b509960ea28c2c6150c4e10720bec6410bf1044602c8055084e05f41cb81112307208c3eb445586da0dfa227c44f08a938ce01c80351c654606337878c851f1ebc3fd828ea2ff0dfc41587c0a23f01ac88f4011821600440e2517d911e0a8a8bdc3cb075545e6306861b08393dde38b8f76a1ff194c87f51778cfa3d728bac59f049d45ce39b85fa8f8701e43e15171876e1b128b7c71b0ce6074c2e0516d8c26189c126516b8ca21bd43b5440f8802103c314430183c600b401a811f20390be618086cb05f145a602780510e420c228b3c2b10db10b3e167810685b707e40118fb305b616740de42ed8b3e17f2170c2ed05c21b628b2c2ef0db1458e3e4886ca2c31f34087515f80ea02bc04687450f89457615e8028a2b701d4058481d903a1f1a3eec0f3028e04343e887dca2b31f548abc7f303951f660a387d90f71205603d80db01791ad636a86c705fd1ac63a686b110f2206446186b48d631ac435b8fd5102a0c828a0c07d01ce027a869c1f50379429e7fd912ca08f407402d87d31046043c009839691330efc06b850c88cb01ec04e43a18cd611b41f183a108a6191422684650d4a07fc82380db1f2204dc44c90a6a00714bc8694899882215e2232c66b08da0f8c1d084530c8a400c40443a1a0061914236866b07421a94404846d0cd60f8c22886450742226417382e320810e861f1864508da19ac8a08451113211b41f1866b2282114434d9003074216d42dc8464a29f032c0648e54a29b04cc168831ca29701e40574faf81ae03346ce481d8fa2042a232c46d07c619ac22880410efe191423283690ea60b7c3148219042e4534153862589561b62232c46d07c619ac228804105020854108862500520af4232848d0db11196236864507c619ac14082090c4a154c20e86fb103a3eba230c46100a611928a4c71b0b85450601d81ff0efe400c236864507c619ac8a5500387c61914236866b0b12161c801873303fe17e41e5914f0899400e23686450cd61a942c483e32292400c8a05155877e338a8a9c1970391400e363858907c6111c06f9002a2930f8c228844d01be09c405d807b229145466678c650b5633ba8a7c73303fe17e41e8914d8aa6105a8a5d14b0ea60da42a980b7082e0f447d4514b8c52020413b80bb01b645262a9841c9013037c13887e9116517563d788090ba9451e13880ba903b019c03280e5063a1ccc35245438a8620743eb5145891e13828a1c7051fea3f943d851419132114a801c27120062fd420d807b01752fd61e28bf4a00707ec020839f00e204b48014847908e44fe43788c09133154c2a28898834f065c0d3513d847606ea198d13d06620ccc4bb513d951a0cf44cb513b84e2037c1505139868225da89ac711226944de31e875ca26b1d4c15986ef0656188436c51338ea60ae47bc511d85724472898c0e3014944be06e80c0a25b19c4314512b81b60292894c1711b45449e15c82fca24b079480e5123a21e2c4a890c6dd0eb5444615c836322221e1a88fc065055144761b0911b84260cb21ffc3df07fd445e80e9116a2331bfc3b9511790be13c288ac6e90e71444e31d875c8f0f1c5c1b18786a2231874196510f828226d2881c6fb0e22440a886c6ff21ed442e37d86d88dcf06943738594a2130d7c3b9510786be4412443c335110d44163318774911f1c5c33b888ea2070c4c39e51018412094287fc2090c5124263858908a1fb19dc1b2878ca1f70e4c271443187c2199421850f99ff618a287bc7571f861dca302c6710c0943d637c8f7a8f131c2c3c450f380f600a255fc663157d42be37290aea13f18ec84f50f1836e168a877c2b3065143b62e285c0a1d706dc2d350e986821b943ad426583860992873c6c50f8d43967e29032a1c7189c12850e18b8a168a1c3c3870959437e71c81651bc143761228628a1b706dc86cc64d0b4d435e1a3876aa1ab0acc36c50d38dfe1b742ff50d18c6a1b8c3ab50cf8102030a866c20d064d432e10b90c984320a9a863c07d013918161d1844c8c031c4c33787848bff17fc28b86010c0a1d5c7e1876ea18b20bc42650c38b8a0e4c2df50c189d21c8a85fcfc30eb142f60708282a1770dcc1d244bd82ba12f285cc66f0e26170c2df81f30bf942de24484ac9c5b057471640b5842a02d414150b5872212b2859cfb30596041a858cfe90a2d42be1a0875ea15b0dfc415805aa15719243788764a1530f241e58738a14f148c20b50a591421c8c451c87311453a567538e95096a382284cc6492131142e376850b0e79428e3d388a491071164216485783fe17da423c6df0b921c9225fc3e1090e220c4238857086205c425f50a18a46160284fcfc50ebd42763e687a4a1371bdc7bd50998de23dea84bc523071e122427b86f70959401623583e30c96148c80250958c964012849c46b07c61132848c677211f1c2c3c2508d8c761d5a845c64b0dee0e3c7bd50898c923f1a843c6dd210b18ec28d90331f8a))) (q (q (ReplayFast.packedGroup 6 0x415290ec5cb1635486e8fe8cff19aa12c44d649fb8b0e16246178ce913f633ba90bc11d0092301a907c5750ad61d92556caad0b7b0d2c32885bca3db144460445bd8b7a47ae098819298bb0434579cc5d09d92ab63288aad15e6306c8f58c96964f171c59351eb8b0e16243b1879b191e17cc64a89fb829a47b44fd89f98b96173c4fc4af3a41e194490b8c3b0ec61e6c3ce91eb0e4230bc2b784a315e54866063901ca42f0d2c90781eb024648343b1879b0f3a47f4024814d029230245df803502ba090c11e8c4d18fa00b406a91eb031e481c3f284a30d8a0ef466151fda3fa47b290ac1492429483e9078d05241e30e41a5876323c60124607815d12c101260948048a42b033c03b815d0116484e3dd8188a4231f843e6810aa41f161c2c4920d0f361e742f9520d8ca23f1a905c5870b1207fc2fc806d063948262c3858d1b75481e647872119d1321e6458c8707e62eba902c6d30d7e12b2901c4a3020e105c900c01d013d47fe2c88c24a3fb16244fd85cb136547ee08e810ca3f300e401a8c02a3ef027c8fac01d020d47ce36386d30b12162c27184e1086e0e9a501cd0519e21c8464b49fb8b0e162450185c913f52bce6158c310c3e161c2c48417184a0fc457985c915e947c62c3858d03f206f214fc29f0d4d13162c4858b098a0ea2203c40723df0f341c8431b8d8e1b5418d51ed8b0e1624504c9fd1412171c50251eb8b12161c2f98b27136e2c7c59585c723c547a602d882b070926562c3858912da171c4b549938b0e16244ca89930b8e26428f3c5870b12018c03085f6a3c733e40a68c38a1e343c4618916582922efa878c151029a2e92854c14d19f1415636291e2a02304ec03881fb03ee093a7dfc1d505fd3ef62f786a09bab1b1c35f83d520a9372636386bf215136ee0fb81bc9b6f334c67584b518152fc62c385890e7701b403585f68b7b019c07480e31159142e378876a89b7195c37f8fd489a71be4878437987964042022c035008a366217bcfbf09d90bbe418885e808b011401b8dbb17de2fc401c8dd905de16f417b80fb0252041a17bc0391bb200dc6dd82ef0b7237b402286f705d23ee46e4873b1b6d0bbe02280371b7600e46ec803d17e22fbc17b82ef05d2372428584cd09a61d0c6f186f71f72136c6db83791bd9142e6e480371b7600e46ec850b0dda1bdc7dc8db709b637b439dc379094a378a26dc1f309b5142e01c8dd917ea372401b8dbb17e241fc03783c90796142c6f1873b1f7247844acc64d1ef51cee6f68dd51b6e16944ac44db879617e21bcc6f70dda25642558dd4809303d40834045806e36ec01c8dd917e22fbc37d91650df600dc6dd80391bb22fc45f78045009204b409783791b92378c2dc87211bd9012637d80371b762fc45f782f105ee0ba47de8118808b249402280371b7600e46ec8bf117de1bec39d86fb09a60b2c3a14045806e36ec26d80391bb20f2c6f683c91bc60b0c0228049008e1c84408c3091022214c27a501183e640424acc7210b2225628f2c009008a01242768383104f209c42f473b807a0bdc17782e90e7616e483f44db85d23722269c4d309b61b628b2c4d309b645928f1c7e5031d0de603683a906f20bdc8b251e1833206e28efc6f320894776072809ca3b70ae438d82fca3b3169c0fc8f7aa3af194c12948a58dbe2292394c7290e5a1b628eac64508fa474e071841ca3a31bb48dd41c183ee07028e7c2b30ea6442e244910aa39b1c4417e509fa066146c84f46aba17e1dba354c6ab0c1a1aa28e5c64508f21a82450c585114147263348786a38f04ac08c4fc58eae3f147d051b58e2646d2851c75721461c8a272c6750a921392813c6750f2a409a7bac7171ee947162d68723072613a426e50a58cb216142e590a4a38719d42fa51c190e622ba8dfc8b710e219fa8dec3a30e321372828c70720a12476362891ca3771c447ba51b98db23ecc1598f96a36f173c39151b586c646028d9c6ed236312248994f9d8b123e728d7c37d0b253dd63a98f74a35b230443787229ee71bdc7b951ab8df60b722f6c5ed0b2946a638e82fca34f0344146808b0e8a2012451c723114616b28d2c5250ed5468e3218fc6a1d7175c33386a0a19319a443350218a92180255ec4ad0d9212347cb873c95771b24245873915730f441c84aad8f3a3f1a550c5d90e7d2a7e1ca8fe10a72230c422842c913b1d4438b9166907b20f444e4a898b8a422a543c71b0db11b6e36b919121920caa2f5c46b20410c9e31783270dc617ac3ab4327864e1b6c19d8aa292171b2c16e46db8c5e1d742f5c51f15550c9e3178327065e1d743ac851f0a421b6c3728aa115762ae41c7864b05b2169a193c62f064e146428f8521150e1d6436d86dd0dca2a8455d8ab9071e192c2d381b112162af428384ad091a04147f385ea950f148428f834306822a845568aa50df20e3c32590eb15110c9e317875d0eae43a41a186db0d5a2a7c543862f0cae083419383571faa230c43891a30b8a1a041438aad036e193412651a3a34606dc55651a3a31e2ab243bc877112946862e785950bda1c92452c5cf0b2517b643b88a48bd7192c20b841f1ef6039c2f685eb00e1467e12a8251035a083c0144fad8e220c4c7d6519d8dca0cd43ac4fdd9fba1dba878c64d21e1466e2f88070a33305440b8915ea25b0ea41d28fa52259) (ReplayFast.packedGroup 6 0x3b641eb8edd096a0f4476b836d07aa3b6c03481e31d720774760805900aa03c400e8c7318ea0b6c179810f1daa1f4c08888311b7e0e5c21180bc81ff0b2476581eb1dc6078c75c81dd1d8203d4707805900aa01440eb80f1004600946398c7501f20b6c35d85b7057a095c388871d05e617e41d48ed50b1e166c2cf8ed902e63b5c1b6810b0f9e1f4c3ed87c9070248b41f78dbf04ea454c6a0825107e606e476d80ff01c2499215ec02303aa0af454343798b3e17e2175c82709d90b2663a8c7305923ae40ec8ec105d60af400e8023003200940f28ee3250e16e4942848f0db21cbc37b8378a50f03bc76c80f51c1e016402a80f11dba12d4579caf3021d0b2607a8e0f00aa03c401282c90e360bac38e8ec103be3b8c0778edd250a3b6425a810f0f9e1f6c169805903ae008c0de858f0b3e3b5c1b68382a50b0f2c1d442c9857a075c0118c7318ea123416486d90dee06f2941c44701794a06208809ea0a700641e69052a4ff02f46df5163819a10a428880af22c6150293ec0d307e6023293dc0770119499e426884b105e1d14933927987660e5a40fc11d02ba207c086527783fe01c293ac11f03d6042c1859273901e1f52938c0fb023149be1e483a481df03bc77085591dc949a68cb8dbea4c30fc41bf40ef81de48c624f8edea2a701ec06d809e909f03d408c40efa4d6394407780d71db615bc77247b585ce0b7c36c40ef8f6a49ac728816324e203bc0c447b5a4d6053472840efa4d639440a680ef09ee49ac93885050a12213c76d84a31dae454c0398007001a1ed403c8dbe8f6b00bc3f087b50fca00ec03881d70d8a0ef41d88ee31db207cc21d8ec1017e49a41d55153805e1f8c3a287e10f6a1f94728816324c235048a98dbf007601ec03881d724de1b1401c8037006a3b647608e0f03e648c2937c1d7077a0ec47718ed903f207cc21d8eb91d821d8c1d5819724d3095c2d481c6a2a700bc3f087b5118e1f9401980af084610ac76c8041075601c42d481d70d8a0ef477185b903f23b048a98eb8909f13dc9358e5102c649c4282926f0fce213c3f187db07720fc435e837f24c6108c1b583a51db103be9358e5102c649c406280ef01b603846a08edb02ae06243f184a31dae0ee43a287db24d103be062926b1ca236fc0b680ef01ce3b6c21484a31dae0ee41f88463109a212441288c706fe003c0575271a4d639446398c75024604747658e0f092e129417040efa4d639446df816d018a141427b8d4101de055c03a847324e210ac76c83a521760dac76b83f724c21ef43a288250fc60dfc02b8188a4e349ac728815722be0fdc937c4a31dad49b6288817902a225a247bc8f700e149ae2b98ee4a4d30fdc0ab837f24cf003c0465171807245c2932c01900e10b5600b807085930b5416486d8a4c70ecc2128462a4c30fdc046437586ea0e4292fc1070dda3eca92ec03906da42b292dc1ff0bf149661688f9680fb01f403f8628a4af167c1c85255885205b405751e183da4782929c427015d49460b8825d0159493e0b8914a9323267c4c8833513fd49361b685ab0731492e03a83f3011d0a7e323829ea4931494923c6f30ed149164b289690a6625d28b5c0db013941ae0718070886b10d421f86288a97152c835434b869645aa921c6411f6909ce22184490c5109a613482730c51490625a810ca47f0884047523d80d601b42dc85faa4770f2c2dc907885db0f44176488d8312223427652398b3a3ee2264c12f0992046291bc037076e16ac3d781c98fe60722892c02d024200d41e19124830f0474079815d030d03f626880fd023141d62229074a46b111c1d2523383aa007c05d4005906240740028396a46303841e9843b099a02fc8b783aa8e5b0f1422390ba85af0b5c396831c9f0303b47c0522f805e0eec80e522d80f202b2406c14b10193e0e1268f8304a548ae25a8c0ea453052c655522783c60c22906c0c917c1482e33e8c2a96ab171c5aa4cc7a416331c1dc8ce2a09748348258c52a4231a6c2f94187a422061a406c14917610c3680e8721101a0c32912c0770115488e2948390a437103404f520d83ca077c61f520b87820ef465f4c99832e3262901c0cf01ae2eea8d2c9c50b92270a808c0df04e20aa25bfc01700ba027a5bec2d3241116f632885bd0d7e4692556c03700662f523b1c07b017d1cd639a8c8103b631aa39ac1e903be315a262c3c9098916f630f86210ca20d2c55685bd027648343b187350ade211c574831d00c2404409d92028b7b19442de8fc696f747f46824ae980ce019418e49fb84ba2fb22decaad06961b1c36985890b161e6c2de884707520e9c2a2804909c1211e036806f063916f61a58aad0b7a1d8c3cd879d0f221b1c3698ae90a56211c02484e2908f482c4fd88471872309c5be8c170b562dec25a804917e5211e90589fb060a161c2c48b7f243612d491189e713c627844f58701108e40ba911d20b13f62dfc25a914d23c607c40a68b7b0b56319a90fc67d18f9486e66a921f23f92dfe9058b7f23fa01246074b7f829a01246044ae986962ab42de87630f361e7490589fb06921b1c36984dd24362ba490f922109622dfa910c14d19e9487e0a68cd096ff053467c8b7b02c6299c2e58a6495d330c46138c3509621444530813f15d12df60f8914c96f7161c2c48b7b16fe173c5be505581aa)) (q (ReplayFast.packedGroup 6 0x9aa43ec1fb10f9411e06d904696f31e6c5bc51a38f3a468a8b5c07b22d5011601980448ec7036c3b151818e26460286dc6f921b542ee1e290ba855f18441574fbb878a3eea948c16502d2371a947c29722011e4e3858792a07307ec81c528d83ea08ec15544ef83ea06e2275c1fd0bf9015e275805709dd4a2e07380a4a5131bdc2d246258c9e1daa1bcc3d106f1126e24d8624a50712d4079810ea08f01ec40a867901750bbe17784ec950f1c841854001807212d4823800500022a1a940c03502421b1287ac1b921ea06ea0d4c1df0b22065c0d4527f8cd60aa2840c21504f64202935c66b0d4a499e3098452a4a719e4228523183d6484e09386c4a30f191c352517f824e4a0a004c02f104a1b14004837e9ed33da423147bb8f7606428b0d0b90be5455e0af922c9f0307f47c050ff81ce45fa04bc09700510ad615a8028a1ab19ac1f186450c513f7e31d83df0a360fe2175c3b907e20bac1bf47938f2622c27b9c75321a90ade15a82b71ff53b8e1348edd81be22ca76dc3dd07f13b667ef868496f31ba48224b6b8b16162436986c709ba2d861e383a68a7714ec5358a5f0a5a29ca29dc53b16c214d45bc453b8a7614c45b5481da49e03cc40e40af918e1f34057800b02153b5e2c286551d153b2e2a3854914ad142e324850a9d7318543b54235846a105a707c71d09c536fe0d7819e98eb19140fe869d203e105a419c6dd0d550b6e04c820f010908d6329809d0829044626b811881ff498c212926680b3455c419405580aa03d4707405581fe015402c40ef80ea044202ac05509663b8425a8ed9004a03bc03784af074a48d46df84231d9603c40b8881d2295015602a82db046a3942413c5f304bf192c7b942358aea3b920e5c25f03950446063808c80ab3b6c02a80ff8242016202ac03500aa03c401280f701f2044441380ff046a04343e987d70b1e214c76b84a31db908d60778067003a05c493f40ff904e009407b80f9022200d4077806700aa03c400e8c7318ea108c7718ed701fe04343e987cd0f9240740029189249e00b476c8d41013a027c6df8eb90892110c20982350c5103fe211803501de019c02a80f1003a03fc76c8005150d3b8e413803500aa03c42c78a869dbb13b476e4edf884a49e2543c7d3021d0b6e08e803501e205748fd87d30f9a1f8416d811d031523260cb81c48b1f00bc1dc901c85b703bc0338055003a00940a4814d1a823b7c07b80f90b1e027c76b840d005e3b6c06b8111203903be02c90ff01de39447718dbf019203d4707811d02ba00d402a80f1004a0b6c76c88c91dbe129c76b802f077648bc3d287d3118e2a1a464c0c9023a05740788025029a062440f87e1095e231c1d2842322950b6e0778e511dc636fc06482db1db603d4707811d02ba00d402a80f124820ed43e9901d245e00ac76b8d4101ce232287fc0ef1ca23b8c6df80c905b63b6c07a8e0f023a057401a805501e20f1c1e983cd1db23b7476b9241245e1f4a771c2db1db631cc63a80e111923b5c8298edd1dc635048b087cf0fb643fc76c836d22a60eec1f7837ea1ff038400e8025078e10ec8a983a70ec6100433990ff0139458616d8edb01c2414c76e80f51c1e03bc728811d02ba03c4012810d248212bc2598ed91dc20f1c91a4ee381ea383c0778e51023a057406781491dc60622829c019026a0f4c0384ee391923b5c01780f51c1e03bc728811d006a01543f287e70d8a48bc1d78edd026a4992464c2db1db60f340809264905b484c046458f829a4a0476f42db85b600bc76b80ef1ca203d4707815d094e3b7c0a688c885b7009407b80f9022203bc72880d701ea383c08e815d006a0b6a250c07924a504461d783c107663b8c0888ed8859300ac06b811d02ba00d4164411198e631d41dc83bf1dae128476e40ef81f203dc00c802518e631d409880ef1db60444932906b1a82163c1e083b9077e0ecc7718ed71dba3b64250c4a1230e1b622c7c0f51c1e03746df817100ee00ac062803500aa20b476c842724a6163c3e38edf0d8a048424f8edc905b03d47078171005600d402a80f1004a20b476e81210f4a231c3e68a87a296043421184af074920b607a8e0f0ab63b8421492310b1f0fd48cc4111822249ac76e4111875e01a407a8e0f006a0154078801d004a04840888ed9078a3b5c01780ff0b1e12bc2598ee11d960b222c7c0f51c1e04840788c5c81ff05d40b880fe822303bc76d81111dae03d470784b502420ebc034803500aa00748b091891a820e2c04f411181ea383c25a83af00d200741b6858f105a04441cb458f805e03d47078121006a01546398c75150d03be09880f51c1e006407780eb20a63b740388ed702420ebc1ea83c71dc63b6425a836d22c220842c7516181ea383c07891608b1f008c1c1858f0b223ae408181bca50f05dc92952838e4213d2934c3c708760e92765cecb078e3b6c06980cd1a8236fc90dc447102945fe205809e904f31cc63a80d3104d3b5638e91449d970e9421b92351db603346df4ec181ce486a0e5c5ab03952a1e3d29189104f03349348d4081df0f4c07745b787e645fc93e447d88fa0e42247c43b01790b6e02a80f10593407412ac7d30215092e125861504a90446211842724fd03fe6df92831dc103be09c80eb24c901660778edc80ab03d470782c91d9607ac77180ff0796) (ReplayFast.packedGroup 6 0xd247b1534581464cf4052534381ca0aaa9a0c3e308da105a99fc0a304320caa99ec01d00ca041a345c68b00f94a1e2989084a01f11b4335900e91731ea445c4fa1890e14b47d04911a50e244486843ff8a3a0ffa988c66d04120a5c9888280a673191499c4fd58b0e3f5297fc6d525fd40263a9900887030ef41c05297842e4a5a543c1eb150d4a0e03c9282a2c705e48b1525181964942009c3b300254cee2a2931ca5df190497746f98b0e1be22d8c7050b614bae32292ea969f18bc5a7513987ae44e2484c6ed1211108601b84208bfb019c2fe4f638ca23d8a433c60d10cd4ba638992e8a67311e4353533780da019424150c98f2e432235bc5450d6d43262a390c88f5718c43d5533584120a5c140533392221d5a998c3730721256637b8958a65f19ac228532d8cae19fa977c66725dd4cae31d8635138546be35284170b8a46ba860c6f721160e3c2e290c1095943e633590f898bb048462e4f7b8cfe3dec1fd53258df612b41c59324a653186c20f53278e9a198c10388788deb1bd43b447f190a61fc28dbc6df236d4c96082807096ef14f45bb532389c21c647dd53218c4e0a0298fc20906994c76244931b89ee46f298cc5391609397e1f9882c9a97352c0a48e5ea62f053c69a53158726137a957c20305164aba218c0ab086116fe33387190bae16fa95ec5cf25794c4e3178756a18707ec7d4418d87ba19fc861842c8317062c027818ca623454c1274e8b840e3a2a987c5cb0b594c3637f900aa617195c828460b8c72182a7eac5890ffb17cc68246e78c5a0a2c37387fd20e11c961af8fd4897b14f425e42c58b2a0b143924e8b8cca0f7474552d787c24b5a984c647049d4c1e330853f0edd16c632e85b0a60b18b443c530381ba02f2980c1ef05494bfe35f85871f4e0b728aec2bb22b94bf67928f310e423be297dd28b25461a9a97cc7150db122e645c908ca5ef19ac23686a4a5cb11b497292eca5eb3a9c0ae8e3a83db07b40ea50318cae18bc81850098cda4022979c075018e023a978c1ef0541181e303832ca5df175c35252ed8c8a11b495952eb88da0f8c20d52e98cde16fa973c0dd11654b968b58450a5c701f4051481390260c8288bc3c3222d1ade23585788c0f08341aa43218c0e1adc19052e1828a04fc4fb484b9096154c2b08e6e909739c42b68f268ddf1c4437783130e7d1f6e3ed884aa5bf0cb47b782b306a90e062c88380a5bb2b6c0774f7b8b8a0df47bd52db8776445a96cc1711bc94b5e3328878a5ab00fc02085c2a5a7189c12752d1838a1fe63fc87d2973b19545ce52cf80de07521fec3df07f91be637c8f728b5f19542e587010b5d3d367a6856d0ad23a6a7a6cf4d0aea3aa247cc8f903111af608e81690d7920b603b80cf029220b2966c84d104a0e02965c5cb0e021c92209c2b908254b2622e8eda92171c6c48552c78cb24afa962c71b03a60bfa961c0d7103d4b06036806b0bf94afe22e867ea57b229443bc8770cfd4aee0a18a72a1db200c43882610d02070c87646778cea19da25fc395097e228295cceaf1b6205fc7034b998c26189c129467787c62e622fac67706ce17d295bc13f028a27d25a7c6310c5a2d3a95ac46b25670f8c20e52b195d23e4a957c0890c7e08a2956c06b00ca0a82955ce0102fe36aa948c1f1063939969488e651bea05fc6cf5291a522386c0b68d84a23708341598345065543361a290cc8f5719643d54e6382da360a5cec5cb0d012e66235845297272e745c985c917312e6e2e78b9a88270d8c196861d1ffd100e20184130c510d961b2911a9a9b398c0a48d4ca553447c5c551a18c5a4682953c07d013d4a9610690d2a547039405252a18c1a186c20b4f6b8c9e17aa75cceb90655170638685c09ca30d847b54d419a82394294fc14f1a4135060a48d40a53b016c41a8462a53701a40368192a53304bc08c4b8b81d2064a5c0c0ed05552dce5c58b730a5a2e0294bc2bf06594a568ec85fb1ef5168e32682390b46169c1e88f848373169c8ec81b8a1634144243852f20b742c445f46258a4e1892820c6470d4d242e33386a520b641020d6c6bb1215067e15881ad0422073c0cf52878c6a1b8c2ca51d78ca6107a23bc47b08ed46761e583a4a3373dc47e19106a1a70ae419550bf8ca6475c8698250a06342fc7ea490d88fe2432443d19d2062221a408c127102117be2f7919aa14f162485348178b0a205a5e6c6d7179900061da800081ff034c07f525d8762497291bc1df246d001601c80049577125455d50a58e12429244cc125113112fe29a84bea0ff010483f488b8c62222a543c127150d48c61e19230903b05c440e481f81e6207a0e5c1df03954a0e0669286a2c701e48b142bd9fda0af2419c6ff10650b2607982c8a4a301e49285199818e4662009c0cd0025465607a9194953f198454f48ad8c1e22b292ac121250545fe1e1917e89430334250523f81a248fa926c0cd24a9492e1de924ca48304849205217819a492a16bc13305ad48560929216a2e7047490a515f818e457a89cc1ff22e50cfe19f913892131e54484528d81ca4a321bcc1f906f14a4e21e908285b70f9c16d484f8252213a176c1f905d9495e1e89256834f07640d348a58c5a2292450c65f114143ae32090eaa2b7031c8ad513d83ea44f28a7c0cd229d3ebe06c8fae8f631c143d8426b83de)))) (q (q (q (ReplayFast.packedGroup 6 0x498a662c56119c9317e2c3858b079a317a661c1391f0d32fe67a8cd10972302265ecbdd195b33842138cd28b271b8c31a8592984b36dc601cc25096212cc6014c25999e12e4603469b8d8e161c2c486bf03fa3fbc9eb869b195a017c5c54c018aea33ea5eec429085633325dbccbd199232f4a048c011986501c612814d176e2f7466285110c3e185c65f8453085227425dbccbd176e3314664c55919912ede9e98c010c1e187ca088417198605445db53d39802330c288860f0c3e504420b915327a62702a0ac3c90999504665e94098ade3322660c4b5103d32f69028c01a8225054a0c849f198230042918cbd0ad2332265ec03d01ea3f8c0398cc502c632fca0b940901ae13b442c8907118e1f94926818917ba05245db4c01998a127c6608163180232f40798cc90ad232fca13c3bf18b9509636386d3284700f402084e2a1e700ec8795421849e0d5281ed125207929f653e8a67072a296aa0fc0f51fc546962c38589234950761618048a8371334256538d8b12162c9c65419824a127c6605417998a12bc65e884f180150562a98cc8a8235044612541383de09b47f64bb7a2a62edaa04c3af077e0ecca048cc0811701dc068808aa82315b4664540f81c63e4aa06c0dd1f251cde0ff8737275932f625785890b1612cc25c8cc126be32f2a05c03703be1eb2a04c4cd1979501e36986bf199215b42b984aca80b07f434d85f6a80707740e242838c2e188414193baa803032406a8bd6a7ff07cc9d653fd8b92171c59552e1a5c24fee0ae815f17952fee07a8bfaa7f301ac0c953f781ba47aa970cbf302e22f3a95dd2e1257625d29fac6d50b0e163435f82dd227a4ed25fccbf9181e16ac60153f38a0e41da9f8c6e326994fa69f48ccca7cf4f9c61353ef88463eea9f6c1fb0c3e183c20e80e51f5145568aa83c30782336a8aad15519dd4fae1db83b519dd101e2c3858b080d4fa667185ab18c54f9e60b85ab18714f8e9f18d04a7cb32f42c88c46a7c731b42d58cd6970307ec5c053e19a0a33242c88c54a7bf47fc61c537795c64ddc59753dd86862a5a9edcf972403148c90053cf8e6607fc36385870b121afc42b8cad279d0b5616a809ca7b30f5c9ebc1fd270d4f562c3858d27614f4e5db83f5197d4f4630f85870c1e162c911841d07214f362c3858903fe4f329e7c6170c1e1a9439986a6993b2ec464e83f319414f361e885f8a7972e9460c822118294f264dd93c5148d4f1e0f981d4a78b050458c42c7982a306c1638c1ca78707bc7f64c4183c6079c62053c18d8e1afc39f86990e79467e0f380d50525317e20583908377161c2c681f5207e06ea266c5890b1613341d441b3987e164462f40959fc6183c2c5919f012a06ca23ec5870b160f3423e8314a77f1b1c36a85890b1a0bf413586b4a3ff47fc60a5333805a078c48e4593a666164a9dec0d52035487e90f8cf8a77707cc7f653b98b0e162403480670bed4ede2358fbaa6f716242c5937a990719f464142fb8d8e1b54138826d05f54ed607a907ca767161c2c68239276307d40dd520b9872482c60c428385e20a0a9d7cc4d0b22330a4fdc9fb18d54ea62c393a88dcf080c37353ad87aa4e1a88ac4fd22294eae0a681511a694ea624486f7226540ee1e9903a9fcb40bc7f285b0a74f392c72b82211a5d473e38e91cea74b171c8a14a9195560a2c54846078c0e0ca29d1c02703a20e9a933c60d24cd45763cd8fc69ef345747bc5003890e400a8dfc63b0dba172c8df908ca743377c2158f44a3831b748e0539f9ea63d1c2138deaa04719ac020803b07c6408a9a5c66126954b56337871325a94e761a0860aa7371ba48dd5399807a010427353978ca617aa15dc71d05761b62814c71720514e5613488b28fbb027c052864700f910e609087dc88670f1c21c8483086618a29c9c6510ed54e4628d908ca10b1b94842538f82be37429c6c3c707511dde383853d0eed3f363848fcca7171c143bb53058b064c129c4c0df05514b5e38b878490271d343ac88b7115e204c96b53878b12161c2fc43fd8c76146c1fe460b8c5e1d62102c5830e9a0814305538583f206ea9c1ce2502ca373a8d8c6f323613f3632f8fcca1c31d8487086808bff121c29787070bfd4e06290863b215d22c638b879711612c962e785c916491f4601b87d0a6ff151c2fa4f5d8c023d72745c5831d16224c95f537d8e060e5432f88a2a57f196495f537b87960e9a947c647251d3a2e3a68e8aa6f3019c05d51c58e0247129bbc33b13754dd63138416a5e3037c13692f09147172445147258cc61c9295fc5cf257d3a6e74d856f0ae23ac274dcf530ae63a6a367c12501ae1b3a80dc1230322406c183513f8dfe4c3489f91b6a6e71c1c4f352d7840e4b5a9b8c5c714f93d762f98f5ca6df195c3ba536d890e3f1225fc709097d4dae0768482a6d314c481951c18e0218bc2e590a28b5f18bc2d791c10ead4d9e33085330edd4d5e1f09356972b172c2e38b94a6cb141c9b1c6ed0e794d8633a844ca6bf0f241d4535d8e1e1cfa9adc545109d4d6637b838f082a476423b527787aa49da9abc66121614d5632b90b0a6a71c1c80553518e221cfa9a7c51f1f414d362969084a6971bfc3b75037891240da64cc45307d24a123e8c1d9193100463e887f700214d2603a80aca68f08e48f0527f81be3b7493f80c09ec7) (ReplayFast.packedGroup 6 0x2c40e28c3a8c6b07fc7d445cd85b247c22c9c5870b1a086c9c293ca838b2edc0e285930946185c5db86c70aaa187c36985870b16148c1c883c509ba113466b8ce519e234042128c0089e313c41c8459397de4f4c8c941c5976e07142038c5f19f605445e344f18c3e183c07591d2879f10ec7dd41c5976e161c2c581c5079a0e441e784f120ee11e45bd44f1999207121e7c571038b128c0e241cb8c2e161c30785890be64f5c35341c58c2e183c2c983d10f9502c65db83cf016207145db81cb09e2164e253860f0c3e161c2c5839124ca1072278c58908463eec5ee8cad0c2e183c1e8849d09e247f42b086a089e31b1c2b09060893b338c2138cd483972edc62f80a7039600f49da41cb976e128c2c484231f761b4c36384e30b0e162c1e6839108b2185c30786bf0abe30942ba920f08f2488c9f98785279219840e54283a7c6250a0e5c9e113d227944f38635257907162c484231f761b1c36985870b16309c2138c2b079a317c1c88ba507de00ac06380ef0f7a241c2518c2f076a07145f984e3096a4a0409089e303ae13c42e6871f270e30e20e2c7f7174a031c0158033014e072c61c89db0506306460b825d03b607147f7819718362df460a40b1879e2edc058849d184e164c2c3858b078a0e441f785891f76029c30b861f1856114c2628c2f077e1f0a2c9c5870b16164c613449d976e161c30785890b1612741e6840718be0e443e292b50aea11e491189d513a64fcc9fe8cd48f8b161c2c58593879a0e442c493b6893b029c5db86170c3e1624a0380a70c2e187c2c3845113a6187c30b80a708a2161c2c58bb7093a0f441c887c50b26148c9e94593976e0f442c385890bee23442c583910b8a187c80f906b23aa4f4428c85928f8b029c30b862103fa07cc63b8c61050209744c1449d814e185c30f849d08a2335430b85870c1e16243e247cb8d4241dc5bd449d8c2e187c2c4940681630f3c0538bb70c2e187c2c3860f0b120e4c24e87cb01621a6c2288ce30f8b27546db89d28d3704c4208c0eb032502c61c983d10162031c065841118be276c5d644118b0e162c1e88391014e185c30f8451177610449e988d120d607f40f98b6518f2097463140b18b16161c1e883910726029c909869b016201d491840b1814e0e4c34d92130b0e162c1e8839107de02c43e28745011a48c65b292238d8e161c2c486bf0aea11e42b885f310ae1cf25b2c5870b160f441c886170c3e18842288bbb082223449e9898316ca41aa34dc3d10d35484e1e8825727763324631825d0d3631e24edc5870b12276a664c5870b160f441c8847919913fbe1da92129993161c1e886c70b121afc2f98857094615d439e47cb8b0e16242c58c2b079a317c1c88ba507de00ac03a80c7011a1ef43dc88c70162095c3e593bb182e097460c89db8d3a3fba3e5cc390396128c61741cb876e1fdc019923118362df460a81e525022fcc17282e91842072c60b449d87260f3c05386170c3e116422887cb19922edc618849d0726161c2c589d328124a0c2e283d12446164e2c989daa81330bc1c986c70da62fcc27184b5139d4a0e2c489d50b0e274c36386bf18724f9c2e489d905d21cfa664c7cb0c3e0e4c30b80a708b211441e78bb7094e3324941940909ee273aa04c9d119ea14c44b2528399ea0e4c36386d319d2137425889ce9fef33a425a8c088f970f3c3e58bb69b6f171c2e489d713b21e7c3504c9b937a029428d85bd13b52d960f982808f97187c1c98617014e116422887cb07ea0fbc5b285870b160e44036806913b616f4052819317492d9628d89d08f97187c1c98617014e116422883b3019a188436a84631092231c25092830f960cbc195899b028a27423e5c0cd00f2118c42488c70162095c0bc924f109a241c30f8617014e116422886210daa128c3e5832b194e2ffc64d83690a8e213a3e5c5190c3e183c3e5841d13791f2e28c87cb01c64f4c0c947cb814e4b846178049109e0b442578c1b024e13b21e7c0a7176e185c30f85870b120f3ca048c5f185603342538c3102a630742518c2f077e36dc1f787c308a2309c21387cb08c630d442488c709424a0c09f814125c22b9c5b18b650092213c1a3854727922da431a86e31fed1f0e06680a70c2e187c2c48fbb17ea108c229846309ae212497087c29b6f317c61580a70c2e187c2c3858b072201a41e280a508a2309c2de8db6a8132e940a884a718610f3e5db9265094e0f3a641cd0519063392600c4b115f50f3e053858928123eec6008063075e0f3c83e80f101ea505c2b08c25285205446749419181150a65d18bbd283305c462e541799f605445d18bb9177a05c425a8c5c9b6f109c59d4c018c3e161c307858b072210742b8858928123eec0538c0100c2075c83e80f101ea36daa08c121213b12d417b4db79b6e05445d18bb9177a05c425a83b518b936de0198cd1177e33a4604802b018e0ed40b88121213a4902600c60f0c3e161c2c58391083a03ac9e98db700e230040a9815117620b4418d53d38da6161c2c5806d00d6017c032813927a60e42a04c61f0c2e029ca0484510abe115aa04c61f0b0e183c2c583c5072211ac20e54079f762fd42a28452a7a74c946db526581c647aa6dbc38b026249940834cc98ac233ea59dccc91676147c5984cc98a3a14845b447cb82f2033425087cb106a)) (q (ReplayFast.packedGroup 6 0x24430b86d50b0e183c2c686bf038a19ec352913d05ba08f495190a907de12840a68cdd114e33a20e2c6b701221fdc5db8c5f012e45540a6814b19ba33e46478ca5038a07ac16c8fb7047a313403d82a3005a2f9412b803321ce455a35bc6c7012e1afc39f8851176e317c024810710b21adc4f04859803a317c30b86210b0e183c2c686a510b23edc89e91dd07163e0a35bc0910fee2edc62f809722aa161c2c686b7029a052c0df8243194927868fe842090b3007400c86170c1e1a948ee80e5053a01c2210c091176e16246078421103e12bc5fa4851976e317c04b91550da6161c2c6858b00da01ac02f806502360e44992810107de01247cb81bd005201ec35b87c38f861f145f647c38d8e1afc39f9155012247f433d87c517c22f8c5ec8721114d1ade048818523c612840a68ce9189a40f460444a1829a481a04bcbb70d8e0f4404b806b02662fc49c3879f209d025e2c3858b176e0f441c88091030a162435b809688fb0efc231904309d9025e04887c3024a161c2c58bb707a20e441f78c5f012e333466883bf08fa075c0f981f918c2311c01b802d029a247204bc7c3076a00e404881250b0e162c5db83d107220fbc62f8097029a052c66e8ca50b9a3134016847d03ae0bdc257884f1fed11f62c38589270e17dc38f867b114d025e1da8039012204942c3858b176e0f441c883ef18be16242c684a110a24e1c2fb871f0cf611f401e80f5012e407a428c1d703f2278462444a1876a00e404881250b0e162c5db83d107220fbc2c484a10cf611a4453884d0e3e241c2fc837909da075c25784b50d8a213c0168bf689430ed401c81250b0e16242fb85f303ae07e438f84f510b2217c48388c7203a4634250802d17a51f0e2c3858b176e0f441c8809118be162466d8ce9029a2144667803907661f0c2fb885703ae07e43fb8c4b13c300b448e4851812206145db85890d6f3eec35b8bf48f8719ec5db8091030a317c1e885870b160e443e18cdb07de187c1d984691092214446387fb09422f8c06d916b203e31d410d81d7052631ea250c15f09411f0e03091e7270e1e7c2c0447d914e33346608c0486170f442c3858910ae11f49e640b58b0e16246258221016a32348cf830b0cf61c7c2f940b58b122b1c6784075812203242c48bb7079a47cc5fa89d30fce47e462f87cb00ea2f145de8ba317722ea425a81e505ed01d65db8c5f0f96024406485870b160f341c883ef0c2e163403a80ef0f7a1ee436288c703ae412c3e1803f04ae00a403880ad01da02d40b28c4105c62ff24c1c589176e0f348f98bf513a647e42c3858b07220fbc62f80910b1a2df43e58983007603840148fa900e6075c0fd87ad13ab03540678bac8f5b1f9c3d649d3a7d6333c1e18cd48fcf049408e8c068f5b40743d687e70e8a0624046815d1745260e3e591f917da2f8c5e98ba117962f7c1e1812503ca033c84e48f9807200dc63047f7824a1fb60918c8c8f9700b40158ba88f8b00cc0488bb70b12057c2c9818904ae1f843f388c72296108c7dd87c3203a00b462484a1188d1f0e0eb8fed2095164e0af88f922ad13c606b920c8843338c60781f72585101e36386d50b1216340ea827905f907de677922b19a9071636386bf0e7e481c90f8b2a81232edc04884a723d6161c2c5806909e102c60798c5c812307140588bb701222f3a0d3c5870b125012048c5870b1602441e883910076187c307858d0946129c61781a7185610741df80db00f600a407a810102062fcc80f91f10242075c0f981fd182a305c60c802d032e036421041a78b16161c04884a71862128c61783d107220fbc2c48c5f0d320f3c56389db174a17dc6138c1b1832164c0a881d700720ed409387c2812300ec0d383cd01c202448618c5f174a101c6188151094630bc2c483cf0122504c9f38c390d8e1afc60d873f0e422812048cc5f174a306406886210c1e07dc12793cb187216241e785870b160f341c883ef080e30c40708c1503ca128c0488c1b02a201dc099808d1f361ef460b93e70fee065c0e38a9d04ae14449498c34834f30e40fb8c1503ca00b401d8c2b0782128c61787cb1832482c3e280d913061fb49408bf301ea3f8c03d93cb05d2305ca0e81a69307036442684a7186211a41f783f522a62e923e5cc2b007616342c587cb01a62e9403d802901ea4efc01d858b0b1a30ac3e580d3174a01ec01480f517e6128c617941301be1b1c369858903f63ea41e28c2727ce138c25a8b068f9707dc60a9413182e065c06f84a3185e30e461583c103ca00b401d858d0b161f2c5d2807b005203d45f9812108411f2e60b8037094630bc61c8c2b078230540f2802d0f96407442f898322fe306a4c1cc39182a305c01687cb032e07ec7d483c5246e309a3e5c4a3185e049c60d81fb1f520f149f3838b0b12129c61883f502a227123e2cc1b18721b1c35f84e90e421cfc3e241f7894e30c45be8c1b187207dc61586c70c3e161c307858d0d7e128c617873f0e421f1489e93b3174a107460e815b07ea27223e2c6170c1e482c3528b2a83ef00ec36985870b160f3420380e107221f140fb920900e204ec99247c598be2e942c3858d0f8a086c9ea81bf1832088c16c8c1c8f8b306c25180908f87034404940918b0e162c1e6839107de317c5d28407186230bc0a8807701221ef4483917e838b) (ReplayFast.packedGroup 6 0x2f5491b8bde82d702d40488095024a161c2c58bb703220f341c883ef0da6025c2c6803b01c2071416e80cf02d6075c82593250379071636386bf0615024e05a8091012a04942c3858b176e06441e6839107de1afc04b86c70b1203540f68093007603841e789d3038a23e40b582dd06170c5439f41c5816a16245db819101260f3c4e983cd03da024406a8095024a161c2c5839107de025c0e282dd02d600e446a88d711ba172466a416b80561b143de927a81272edc0c883cd016a07b404880d5012a04942c3858b07220fbc04b816b04aa071416e818901250b765e2828188f247f20e2c6c70d7e1cfc18b81c484ab161c2c583cd0722162401c803311aa235c5ef8bed0b8e3eec23688da83130f0c0c48bec812700ac2c386c501261ef410d822101de3e9c5e941ed83d207840f38c5316fa32520c4c5870b162edc1e6839107de02442c489d307863eec21b842303da33fa0b5c09101aa0a1c05a8095024a161c2c58bb703220f341c883ef012e1cd4556816b005606246358bd507864b720c4c091012e06442c3858b176e0f341c88095016a05ac0158aad050e1cd406a812507de06245f683c312390626015858901de09743de87b90d8a231c4e993ef22b505ae3108617050e0a042c38589178a2e845d5825d130a261c2e38479131102d60488095176e06441e680970c2e18844ed89d504aa0b7414080b517562e842508bac816b2ab45db83cd13b6024409285870b160e441f78589005605ac62b8bd701de02d43de874506161f8c638818903ba3fbc0b68c7718fe10dc7dd42dd84aa0f344ed86d30d7e161c2c583910d8e188436a860f0b1200ec07083cf06160bfc024884f264a13740fc9293049e0b7488e83530aba1d9212ac03f04a905ae04881250b0e162c5db83cd07220fbc0b58bd50f7603ba0b5c6210c2e2edc1e689db0502076c0b584a184ba26020b5c5870b162edc1e6839101221b1c36a80b506162f6417f80490586406a05ac47923cd02562c3858b176e06441e6839107de025c04886170c422ef4067927b0f7a1efc40587fb02d6276c63d80b517c6025401f90731196097463240b583222edc1e6816b0b0e162c1c883ef012e2ef404880cf24f61efc3fd87bd101600ec04ac191176e0f344ed8c7b04aa31940ed8091012e2ef436386d50b0e163418587f705fe02d402480f502524e142e6809484ab0f342c3858927fe07cc18593c10bed05ae5db8191079a161c2c5839107de025c5de8091019e49ec3a28255005633bc0b589d322a23194a058bbd0c42183c2c492150fee0b445be82531946312c112897a82d7064404b8bbd04aa274c6778ccf00720244067802b0b0e162c5db83cd07220fbc369803f02d62f8c070941318f601dc0f4808d0f5a1ef402484a1264905ae067802b0b12163407787bd0f72231c25081d504ae4d240b58165196a0bc460344a183ae07c43fb917084ab161c2c58bb7079a0e441f780910b123eec1e7843708462f8c67581ed82da457a0e2c6170c4216242c681f103aa3e6c17180ed2179064604b8091030a2edc30f85870c1e16242c5841d07220f440e2819119de33a45de83f502ae27144e191a50b02171c4e4879f138d064604881c5176e161c2c5860f012e187c20e8391075e04940f684ed120e1f940c8814d22c9064606b819083db02440e28bb70b0e162c30780970c3e10741c883c507a20ebc03784af03da213c0fb41ed8c1e187c20e86c70d7e07b40f581e504aa128439f8c8f02ae0fd48d289c889432df48258c47096a0ba45fb425597522df45d741ed8c1e187c20e81ed0b0e163412a802b0f962df40de8baf05861c8440841ed807247e46688bb903da01240ab86ef11b90956257812501ae183c30f841d203a217c27a871f03da0954406914d0941095638f80d7030a47f42bc85810cf61e5c45e84230a9907b66688bb902ae0fd48d241c5976e161c2c5860f012e187c20e8391078a0f441d7809119b62eec6718ccd024a00ac067803903da071417b41ed83d607946458b7d1891071625784b5109e301204bc091176e317c04b80c501ae03542788cdd18f200ec03d8fe31f6e32840ac81c518be338c01d807b1fc6454c62f86c70d7e04041c5885927da1cfc8fe41c583fa040480f409790a22edc62f8097012207145be8593242a012408380f110b209544f0871f176e317c8aa809103da1adc48384f5180e312c01a802d03ca1b1235bc7e5031205749fd8c0522a60fbc8c64255812248540c291e3029a33a46268c09224a057412a4593838a02441688593029a052c65245938c1e0714369861f176e317c04b91550122185c2c986a503f6039435b81250fce336c674803d08423ea4992807b078a2f8c2288ccf084e326c4e846b78c2e183c5db8c5f0d4a03940fd8b7d01221f143e1904b0d6e00ec8a9838b1f511ade5e986b717a91f0ea0982e9030e2f2a35bc02d006e24722c9c1c516fa025c0f686ef23f9108601e941e83db2edc62f9155012216342c58cef0842049401e80f50f8a00a403d8bec838b2edc62f809722aa024436385870b1216342c586bf0e7e1fdc35b81c50f8627848fe803d01ea00a403d8bed0b261f1412b913d190207b44fd47c381221fdc5db8c5f22aa185c36a85870c1e163435f86a5227a0b747db823d00f64a8c1f787c2838b1adc04b8bb718be))) (q (q (ReplayFast.packedGroup 6 0x25c12a801d0daa3b0402c8c31018a02742de801900ea0df436385870d7e12b4081905305ba014c5be8b5e80a7031404b809f07de027402c805300a201d41be8c15058e08f460c80cb179e044c613836d06fe20849ef81f3182e065c8c542dd8b0e2e1c288855718690b1e1e980c5013a01643108f89183a062c81c829d02a630e4163899284ab016404b80c50d8e1b540b3cc2b019a03645e78c192826059a0e2c58d0b1643ca0d4c6c70da606a42714097812e034406380d300b201d41be861f0c1e16240e282dd04aa15c49c685630aae2fcc5e78c19184e30c461a818b282612e41fb93e7083e2cf212ac0d300b2095216ec2550d8e1b4c2b88557179e044c2734255985615cc67241c5812e034c02c86c70da6071427184e10a8a02d46628c2a838b025c06880c700b201d41be86d30d7e071412a82ef06160bac16e8bf2861701d42c48c2f17c631ec2af856b0316504c6128ce922a20fdc59e42ef80ea0df430f860f083e15ac2b48c3a85d703440638059009e014c03a82eb179e3064613818b28260db425a93e705de0e6a175c07506fa1b4c35f82dd8ad612b212ac09701a601646158c0519b60a042aa825519c10a0603a837d2409095602981c8838b025c06380d300a616242c5938d075a30145f08cdb088e07246704097812e2ee40e28059174a014c12a8573178d09565e18ba3177a072625980f302ea31720e2c059174a01d41be86d30d7e13142aa84ac83530f1c8f94097974601645d28097097212d40e28bc2812f01d41b68ba303522eec07981c9178610940ba8096839301645d2804f00ea15545df82eb038b156c5de41a980b22e940c8c56b00ea0df436986bf012b15c4256405980a601d406780c9012a01649018ba10316504c5e28bab02262ee41b685ab03222e8c079815d03520e6c8c191fa8353044c5dc84b9096a2f0c2ab8bbc83230164067809501922e84a098bab2406062c5e28113177216ac01d80750d8e1b4c31086d50b0e1624094819117620cac56e831f176a09c4427929309ba2f0c81d816303ea29d42c88ba883230164067809501922e84a098bab2406062c5e28113177216ac03a85870b124ecc5d485911635016602c84f100f6108402c809509e2504c06286c70daa059e181807b228d01662c680950b0e44f406480750d8e162435f818b00b22fb45e98591032207145f181a904d62f6c0b382e90e7e2f640b0872114f1059e5ed8be317be1b1c36985871796138c25a816714c506a60648059038a06445ef8075012a062c5f6858d0b0e44f45e9859100a6014406286c70b121afc5ea85ab039209545c785d30e72221434f87eb1702086c0d4425583f6185c310871f17de1a7c5c082a90b7a0a141b387a083932f8c5f686c70b0e162435f873f17b21c845c741c5819201640c88bdf00ea02540c58bed0b1a161c89e8bd30b2203142c483d3039207145ea85ab12a606220e4c3d300ea032402c819117be0db404a818b17da16342c3913d17a6164402980c5007a04bc03881ef17aa16ac0e48829070507260cb80510391071601f8188812f013c02980968323025406286c70da64e341e380b5086e06440e2856309c1071606280c9012a016403a818b17da16342c3913d17a616449c683c7016a10dc0c8840d095e013c0298051099a2f8c276812901ea041c430928b05861fbc10d81aa8323010403a837d0da61afca0d86c70da613840c4d039277d044e21d80b480b301ec04a8059205502d62c4858b16c1016605a807b012a062c02c8421181d01662c680950b0e44f40c5807b087a10ec0c481630b1a02542c3913d031601ec05a8423087a10ec0c486c728260144062807506fa185c0c891470f1a4f2405d8257022606cc9f2924b0b560162089c43b087a00ec03d8fe30d8e1b4c2c38a6d0a5e298c26e811308d640ec14a912a832301d42c3858917ee2fe4760859123da2e120c4c0952826031403a85870b1231a46278cd319fe06242c885ab14e9062e1ea89da8313058405d8271197102d60ae809500f600ec7f1858d0b0e44f40788ec1031202d204bc09702190626078804f02161f343f0814d031505ae1b68396816b0254a09804f00a203146268c67032e057405a80bf04ae03be968810a816b0424027805300ea108c21e843b197e3344086836d012f1f4c4188396812b035406b940113aa31e403d80951d8231f204ac0d513aa50040a6851901ae31e404a809700ea0df436986bf095a155c63f851112d1025e0b48815087a31fa04ac03b00f62fec7f14075976e128c03a4093876e4072048c5870b1a1cd489e904a80eb2edc25380750122052403a8097012205345df4075976e06441e685870b160e4404b80910d8e1b542c4858d016a024c03a847b038a0b74067809501de09ac0f78fa900e204a417e40ef8502320204acbb703220f342c3858b072202d418580750122025409280970b12071416e802b02d60f3c12a80ef03122b6a0b5c091012e06442c3858b176e0f341c88095016a01d40e282dd00560c2c09289d311f205ac36287bd01dd01d605a8191007a006402f831b13062df403a40ef816a024404a81250b0e162c5db8191079a0e441f780970b12071416e80ef011a2fd403991f3022e3f8a185c6d30b0e16340eb904b0e6a2df40de93bf007a03b499240ef80560234077800d17da) (ReplayFast.packedGroup 6 0x191433583e325da105c072837d00ea3f6480482a0825b112c222862881fb04b407e82e08b7b0ac42de45dd8bbe415a2e9c51102a20fd44e045bd8e3a442a2ddc15d021910de21b8a0d171214745ab4437886e148428d89f2867f0cfc4c6459b8056031c3d24599a516027c120807c8b271224387887a89ff01a403385fa89e31c0c32c83950b96139e2d6887f08590ede243852d0a3e3f1212dca391482196451a83dd08ba18c42788a470e9214e454f8fe1147e230c45f883b108a21c47f484e5085e1eac33f83b7019607a4273871f0e1a063430686731432096c1459305147a174c37588851ef628ec3a28fa10a3a4892273ca41146a18c422e8659148e3f8446188710cfe171441d83dd14861e8495f8a3d0c921bc484c8f7b06fa0fe428c850b09ce0d24509808912c1139e5208a350c62117432c8a471fc2230c438867f0b8a0f7454f8a3f22de139a278ca390f221e545228a430dba4d3451d44e79432289c103874d148228d4318845d07ba196452383690a723f841ad88c310f232cc2ae8cb6831b1964438884508ba0632272c3dd0cb210b2266c70f0dda327a113c63304060a2c11344a18e224532232c121021902e610a80b90109112601e8bea886f272428f8b44881300bc1f983b921590f3e3ff88b70eb90e5e372931287071c2c813431f8e2e139218dc531210d08967728d49044a3af2185c7650ca20d32177c62d1d150bae37d889c85bb0cbc12542558dc60952163c6570d010a96371909e84f71c342ee873884eb1bb4283879f0e710956297909e848f19042d342238b061ae210fc6df0caa228a0e9c62f0eb9073e0bc81711c0907366d781751af9071e8948df883531e3c44741678f36445205fc0bf11d214e447340bf8a7a14fc49c4043808614dc29f893a8087239c29988ea806300dc0198e331c1a365405f8031008634640b381c70c8a192c7d380a11c1639040e68e130442240447e81a90b2238d42048e2e839b037c98041c7817e38cc0e68641038e073c71a80371c1a059c05f81cd0c823e9c70580431a320fcc47d892f0442164470986911c81073e01b8e0d02ce02fc0e686411f4e382c0218d191c660f1c34b868f2662384c7208e2f0442164447e41cd8066365471981cd1c6a06260708188839b073472081a9039d07360e681670086346401880bf0066365401b8e0d03e616642cd8e2f1c160fcc47d82211c26037c15241cf82ce010c68c8901126a022446d41cd82ce010c68c80371c1a38cc7d380a11c1639040d48955126a164413a93311c5d059e0218d19017e00dc7068e330ca6191c32680a11c82059c1e382751c6a06a449a4167817e193432386530066365471993311c5e073471a80e102cd073671980371c1a02fc323864d0142390432980431a3206a41f98934808700c405f80331b2a00dc7068e330ec610ec71a80430ca6091c323864d1c16028472081a904aa2552050c1f3079616e42fb4043806645ac6ca4031806636540188d1901b6010a018c0310436087c0198d95006e38341368e130442382c023c2d923c1010e018821b006611946ca4031843e02fc0198d950062346406d807b0492088c05040318066365401b8e0d04da384c12b80070086011c14688050e8a023c7198275006e38340e681d3039e00cc6ca803104f638d4070843b00e20e9c1d584ff00423b5213dc3f507e638f42538e2e84eb0f1c1e28e3507e638ba10fc0371c1a00cc6ca826d1c26095c00380471c46087c13a8d19029e469a13ac0371c1a00cc6ca826d1c26087c8a98223806e38340e985f5017e00e432989031fca23fa10fc0bf0066365401b8e0d0436087c1118e0b1a323e9c325912a84ab16440e3ce2f033b0f1499840bf8066365401b8e0d1c66303460580bf00d2067413a827b016e071c314419d833a00cc6ca80bf00ce01a401b8e0d1c6630346058273274607542dd8083018506760198d95017e037c0708e3500ce00dc7068e330c3a06740ea85b91c821a940d4891e817f00cc6ca80371c1a38cc6068c0b04aa02fc22488b2835306a433e8e12817f02fc010801f0102020c2dd92cf074d09560198d95006e38347198c0d181609d484082730179071e91d916f20f106a633d80371c1a00cc6ca826d03de4e220c4c3c702cf10ec2414113805600cc90c40a980ce01ac8fa809c812f2adc04ac35d1545014e3a7875306a1014624b84a50db1013e0f393bc802b016400a8bf300ea0df436986bf009e005404b805917e601d41be861f0c1e30140668bcb22a6105c2b68c10809f15ac04a4015802a04c40628192802b025c02c80c50d8e1b540b3804f01e6005403a8059012e1d540288c1901962f3c00e8ec1018a027c1be860f0bd62052028c01d1d8230c403a837d0c421b542c3858d227a062c7db93df183a0cac0a981031321005602c8097018a161c2c681c5179e032c03c8c19227a062c60a8051002a01049c683c7031206a2028c58d0b0e44f403a837d03164f7c0e292e127864474516896b028629b200ac07500b2309c1b68c39008601440178c1727ce065c00a87a310461fd492580a9038d013e04b8059009e0144062807506fa161c307858d0d7e03cc12a8053038a2f3c97080cb183244f40c58c1527be044c2de928b081a1d9434f82a30556095c0f78c1702161fe44644113a5c2161c53d40538da6)) (q (ReplayFast.packedGroup 6 0x2f8630992d297373b446de91631d9d0dee1bd802896532ca458147318e622f825cac2951d392e465ca8b9b17212fe6372860a81ff381c1fa80fe97df08e41514be187ae40625d0c1cf17dd2d165d08be0963f00e45a2458f82c2384214ac58f243a2c7a041c0df12f60a5405d80c10042020c5fbc3a926c103fe25c80fe97df19ec5eb825a97d709c49df8edc974303545d04be1974203640688d2a97bb105447641819ca639640c08df2976f28641458a12964f05740b18e408a8319f42a04a75964e29e42e58a74964f173c9b8486d8c2a4dd22c7c5cf164d15060ae81631c690c067448bb70b1e0c046f9867d1c0d0c0601a811f060221b42a0802f07e24a722c7ce570cfa3aaa2a0ce871d0a14442a04301823e163c1808e4697b347844ac8fb897af19d4229844f07d20ea2476c67b04b5239e47788e911e2239c3fc88ec970f03545c34b5f96be2e1a5eac1631c252f4e3a8877b17970c8c36c4b5f81b22d7a5dcc1e303d63aea5dbce4f0cfa399a5dac02d0b220ef48f44baf833a0dcc8964bad807e07bc0384bab8066364a5d4cdc502e238522e8c15d1c29001e1f9927d000e1ef42e888250709084630a8211041243d2186c1eb06192e8e06980d71a6916de1dc85b692f700ec4bd4197832e500a5d0cba1019e035c6a14ba19a42034c72a4b8f971e2e8406980cd1a112e8669580c71b512e3e06780d7019234325c4cdb302e238220b2c16502d2370a5c3d14f1f5e3702479cd9d1be605fc72c425b84b628da42cc85911e50f461e88373033a17641d34b818c22188c20e4b659d3e057471b4b5f819636a25abc041078a01c25a2c0331b192cf601a9410963705b40b28e40812700e4049430d87860c32442c0f311092c06322934095ff00bc8564add896a250a56dc60f0c3e106a56ac14f1a592b1e0919332958749cc1834abf8e32138a55ecda102e237da198c3311319071e0e3817702c205cc6be41c7838e057c0ae8d888017097400541cf839a073c0ae81631b292aee4cb8961028a26ba0e6c1cf039921fe22c8abb10fe3cda55dc3f507e23582551c12110392a7e54f8aa31af20fc46b14aa387e60fd47a04a9f9e7a35b41fb8f50953b4e7c21484251bb121461dc8006844b089469e885095173ab40ad8d3494db1bec2c4871b22cd298e2bd8577026e03ac93b4a2f8412161c326862890eb21d44d44a2d824212d427949fb86da49824f0c6190c4611424edc61f0c2e11424eaca39148e14bc51d4805900a213a4e9c40b01ce0f3409890ff25162dfc0388021036a47ba446c1251119208e1d8836d084e485c1cc88230f81271607d91c693271bec86b41cf82be073a4c8c10902ba41924c4c60f0ec9261e0a18a2e930b4aec51949838dd214942838abc89eb0efc27a497b81be01c24aec03f03e601c2007c123001d255692285370a7e27424a4c52f0a66273a49ec70f206d24ee32b88c8926b00bc016802b1a6d010e021853a8bab16441de85d4925f09dc83d8628923f0df424284ac923b11e485049038df60acc1a38eb89203147c2ff48ff8a4a3dfa47ec6d9095a0df403a48fb8cba195c55f48dd841636fa46dc71d0e362fd246bc2d10091222e01580d1203903be19591910daa0b0487c40ad8b0a0e5444540118f3642aa006c2b12355002e0ed80110f8e02b4005800d01dd23561ef851d0a2d204e0fa91aa879f19749c543a3879e14d41d1852b10263ffc33a8afe90272b740a189b2879f28fc1d1c52b0cde3ffc1e783a30a62289c0a189608747460430092d5074628e48c092d50c020e8c3378fff028a2b5a1d1cff307464c6c24881d105e2137c7fd856f0c090f3e2958601079e204c29a87911605204e3c88a44879f14ac8c083570c0219bc7ff85f5079e235451b8a190f2a1e5c5218a410dba18bc409833b12c12356295866f1ffe46041e783570c0216242fa87510a6214d457d8aa70f2e2c0431788870b7a2b0a1e7cad50a6a289a115c63b068614841e7822a9197232c74781531cd9232e0a6814b1e250dee153837a91930f7c85848a78dda141c3ca870b0e790c6618c8fa8914b039c241463f879a120a1ffc63f07fd228e9909252913b3ecc7cb488582e6047c40592731f31022e06881db15b6022a25dc709072a197c29683e1090e12ec216487f9e860fcc6b2487b8f3e440a43ac51b135d217e290851d162d21664a78949127a12fc4ae48519aba088475f48298dc63e32410c75125f10afe36882c1057e083487c481187a640d2405c11f0215201624491948d9f0efc36747d1805a1f423fcc6df26f91fde32393108fd719ac3f544e588ba139204ac35f01290aee2c682ba8b5f1b949ce44bf8cbe12fa247c6dd0b5d0fae070848e82d70ec40b540b987d602e2293c5271ed51fd637d8f728d1f12243474031806a00c23f7c645235d12f638384bc8fd70f8c97247e58dbe4682000c12100011f8e017925c8f971bec7d947c58d822aea3e1c6312591144e1eb81fd0a25102616c9346801f079c82a400787e600243de808d000e003c20447bf8df648e219fc33f06860d0454547bb871e12341538fe70132107a3d6c64f1f391cd67d580508d7338fc6f381651d591ade71f81711bcd1a5e0af8d928d234c3443a88a48d1f010401e84f90e1e138a340c6ff235a4c1a2fbc46b2126113c82391788bbf403c83181fd08da) (ReplayFast.packedGroup 6 0xc025c4cd491af619f46b64b1b82c238b256dc4452729163e2c781c4932328e451d8a45210e28d24bdc97112d2258c4b3908712e512ee4b28bd512d2259c25d896c8b1f163c0ac81610cfa3cca476cf511de619f47ad486d9b4a057c0ae8d8a8e6308f49514697971217b60af815d1b31174e2e9815f02ba360a2e9cd9d02e237ca24ac2a31fe20d4a198cdff02e236a2165c9910d2e419210fc5e300e1073696f8352838b3e3c72e415782ba38f2041c56f0106125c25281350a9214140ab877b1f561d4436c8f8b043d056e2dc82fe82af020c0ab91c282b305840ae8e2a82af152404140ff87c6193c20e409b9636174c6cb400b823e002a041c135094a125c0ad8559109e020c04d916b0a0e15cc0ac849f0cf615bc3b684e902ae03fc84581cd052a2c9c3fc81c502963cb479491631b99056624f84a3094a020c2b7875102ae21b45cc83010d961dec196879106a5055e2ac884f0106026c8b5867b22622e8207fc731104d026e2b78331013612544278331093e128c24b867b0a0e15bc2b986fb09d215640ac82d305963e2c5e991390b4a055c175867b0bda47f459380fe82b30cc424b875114da05621f2c3e5135d1be60a5814d0292355a0acc495066219ec0ac87310019056638b84950f22127c283857306621bec3a884e9056a05620abc7f914ea055a24ac71709291506529851f14991256041879106a614142ac849706621bec53e8bd3109e19ec283856f0ae61d4418090fd0df20a8c8b0920b0a8223b204dc495082a2b6c04d449586620df403a849487cb26e44db89ab135a0f944d4415982b225ea15ac4a30b0e0ad494443318a0e020c3a8867b093e04d4083802501ee49bc2b985050f220d54198871700a10cc62c3862121e247f48b0832b066232aa5eac96508ba258a4bdc9b9136e26ac4d6897b13652e66307861f082d107e307861f083d2e561458976963f381c0ba8eae92f71b7485247e3806a2c7a33ac5f51f7d174e0b48de88b8f00e401a8dfc8a832c9c2a0815d17a908be11f822e810715940414493825e311a221c49d17d90ade513833b1489060609187e28137124c17540838ea2026c33a856f0a0a156425284970946020c9cb8b7f22a62f5c22985890e263e2c15b877c8107125c2528751010606042c487131f160ad43be82cb00190606041809b0a12156424b85050ade2f5c10f844326c20ea401282eb020d020e2848559092e213c25184a501361e4428385050ade15cc3a8867b09d229f45eb8b99043e0c043bd808303010c064bd8050843f162c30f8bf68303171c33a84230eda1e3436586fd04960b4416c8be126c20e4c10f867b0be6396c0c0421f8cf617cc14a8b27147a28fc10f8a4283032d1433d85f3172a174c180867d03012e66326929494fb1d442c487131f1625ee166877c91cf07f44bd44438886239c6054959829e34ba473d361089e2e640fa897a833309141198199214d232e70181731ced17b64068c3102a63072262c4c513b5171e1f191d689d728fc2e38a3c8137141c04d433386660d04570425b85b2093a125c60706a108d6307862104a5026e2ac809a838b3c740a98f4e813f08c4120862881371d4433d84a50946026c2c3864d12b247642d383d70bf61c4c15a409b813e0714252884f09461d4433d856f0a0a15cc12d85890e2642e415a83a5049645b40108815046a026c5d043e58a5a421a12dc09f038a12943a8825b102a092c167871705690b3e307862104a10ad609a8fb3059e014212dc67b0be615cc2b78135109e1d443b684e9039a073c53a87f92152096c3bd873484b715cc2b7884f0cf6071404f81cf09462f742748bd3119629f415a825b14ea08d430d916d0f1a068437e85ed14790ad604d8bea813f04d424b84a5013e056e7d58f8a813f303440a867b0ae615bc28284eb109e1db427481cd02b61db42b9856f026a213c33d850509d6071460680e5175a07342748295164e48a44739039013e096e04c825a813f04d42b784a3094a1d4404f823507ca0be43bd8fb300a20ad40834c0d8a0a15bc09a80830cf61414275856f0ae6213c0e2876d09d207340ac815b93f230320acc29502af056c0ab8d5b02b235da0abc15502ae3ca20adcd331ce6056c7554c478ea2046438b80fa846b08d404f4c0d964e1fe64b6896b12ce25943fc89708ba73abc6998e9d0ba63aaa605c61321c503fe7578d331d3a3aac07f8e929413173c2e58b48838b15640e249f98cf627e45044bd387920eaa411c23321b907360e68a751d3a3aac6d891631d5d1df609a8fc087db073453a8822838b1e4433d85090ade14142b984a5092e128c1f682490efa040c175861f038a105c08c8ba1839e096a3bec10706a2012407b88150c0e3e2c5e9861f082e2e821f6c4970cf60fb416c877d05d6183c310824e97d719ec0e3825a8efb19ec1f684a5092e0b347c584a321b617cc2b785050756040c16885730a12086c3a884e9047e0bac2c686170d8e1e3408c826b17d641f43be93fb11cd208e6998eab1b6249b4757477d80ea4f9c5e78c2b184e208c5d243ed8ade128c20a8497094a15cc284876d020e0d44012801d01ee0d9430383ed1f161df45e98fd1018643c42f991fd17da33fc67c916319c5125624a82ea9813104c1a845ed8c5a1b7c2f691b6980b1bdc8c74c019ff611425fdc363224d))))) (q (q (q (ReplayFast.packedGroup 6 0xce64d08a0b067225f22fec0690bf9311e37d9166861b049c18648fb823e38023bac8fb0ee91a2e34591dc97c31b748864a95957247bc3524a8d87be14749aa433d867e26e454a833d15951e0e5f08783151a0d0c5704be1932e25dc19c89b88bab07942ea420b841600a2355c6e30d551a263448be0981b191c7fe446d8c26186c35344518cd611b42289062980b45ac051928b00fe114a5e0cc3302922f025ddc07507ee0fc45dd41cb8c2e183c0e586a097f719a48204bef827640925f5d2d91c792f8634986289197232c0ae81611c4d03465f08e5701a234ba5f0c0d5019e35125e5c5c912211066322841888a33b8c228429b82be379214cc299053601c25dcc29d207d224632292f68833106435346af8d5e1d6c45788651eca2242164c07506fa331c61c8ce3178a0b246074953a7c6254a433c8670ec92e260298bcb06a12dd62518a9e96e718bc76c81d296cf05e46d1439b86da0ec41cd4b5f82e237f25aec15f02ba36322ddc0f30b750afe36a82be90a3034c42843018d860c0247fc79b11fd28b61da8a2c886314d421845bb823a16ea2cdc0330b352d562999318898b131443b46778a9219da5a6c71717f52b8e0f38bb882cf1c3c0b346f18cb643b232fc6f121c1139e32f84e6941300f49fa49898caa46fa04bcc3d02c6340a04ac097012a0d6457149498d7e262243bc61f0c2e114a1e4c3c9074d1b467a991771de90c0636886d50601165643b85948a7328244a489d10a72277a504c9eb13ee14b44ee4159941205624accb7312b214cc2978b5c92b32d9c29c8b748bb706742ed8bf4904f25643fc8827232d06d60da8c048ff31fe40a681511a612c9e4dd8a93935e14bc4d6497b92f6052c0a98ea892f739c40a68f2692b3488461a4827986e053467b47f99aea052475447679fba1a122c7c62d0c662a4a24acfab05f9055e24a816302ad125670181751d510fb668981751a610ad615a8e0902ea3ac215ac15d02c6390a0bfd3ab1d5a05246bc408397c2020a0accb551699020e15a808302b2213c0bf83ed092a19ec30085070ece422c40a849f09d21fe224ac08302b205fc1f6849f17d50ad61f6849f094619ec041815902fe0ad459343ed82fe03a409a819282ff12540bf85070cf6020c0ac8601104e127c1f68815109e13a42c747f997de25640e78a748b1f422c5f781cf12f512560418159093e05fc1f6867b0afa0f4c45243ed998605fe24f84a3010605640bf82b58b1e4b5a0bfc08302b2404c0bf884f093e129425185070106056430084e90cf6303484d857d16be0fb414a8b1f0ff2053424a417f8a0e15c4041867b02b2180409a819309fe127c252875109d205fc38b82b482ff064c33d860109fe2e24476884f02a205fa606c3d7252a17ca5afc3d316bd2a764768151171110ae2158f428ecf0f5c7c246e98dd21d9a25dca9d27424e7a1f2c3e50975302e0d785a697ef033406c8dc497df27e404d87f882ff180433d81930ff227e406e8ded1c8a05fc7ae409b81364ae25f5c67b164f15f4282936a963f2c9c58f4be1810605647bb4b8781a2034c7764b5f81c2120a545c30b0de60d42185c30b06a129f63178631139523ce0f181dd1d6d059647981651cc6384a215c42b1bb5264622e89aa8f070cdc19d8a948a834e0c73a41c185a607021bac19d06ea11420acc1590aae153c3c187810946129424b8b990ea215023c1c54f0aae156c2a481590a0e264440a87829323020c7ed884f038e264433d882709d2422c3fc4991909e19ec0418fdb104e071c7ed908b14ea25664ac8f5a92f7422c24a8a7512b30534759482787ae17ec0fc88268f07128c20a45a599f6053461d42518ca609422d1ce451c2a19f471b458f8c1a4ca22a0c6d905621df2264cb8716bd12ee7768ec71dfa38dc6ef800b8196002a198c33102be05746c744958d6e25ea1f2cddf02e238da120c5410a42150428e8a7082b3153c28381590106491c2a4824107c9124e1388f6c84831414284855b0a92020c0ac867b0a0e124c24a92a316fe0394946824104623e0c81c801d253212ec36a91ab020d12ee28385490ab614242828493010605643a8849525462dfc0728241175a4a9c3c1903905f1124e33d855702b214ac04181c5039612ec2648493004a1bdc93791608977020c9238495102a1a5c4c88a42838b07140a688ec892b1be45458e7484231be44ac8e6e82b3163c28385050cf6125c2528a7d1f0a1cc42ad8549109e127c041875109d205648558fc70976183c1808781163505662c785070a0a19ec24b84a514fa3e14398855b0a92213c24f80830ea213a410884bb0b4627e40ac8781092a0c0410d8bc5181e45cc61c45a3852a2f8225dc4bb14ea2f82108c497094a29f425187510b4a0ad42d18bef03ea08443c081cc97c32f5469a81511d552f7608380f704952c6e58d8e0902e639f20acc1591cf605cc7034bd5829205346bb497b94ea3d6a2c7c54f0cf6141c2ab80830ea225ec855858f07ae17cc0e5871317431294180458f8ab6155c041854f1906213c2a48751094a163c04181c511da053424b84a509d229f425d497b8cf6141c2ab808312f60f5c0e584a3094a125c1eb8a7d0bf607e43a8830114fa1e042f991d921b218540e6497b8106141c2ab854f11da156c0e2814d1906213c295875112f612942c7c58f0f02) (q (ReplayFast.packedGroup 6 0x1afc363873d0e7216942bf828101ce10346ea8b7f0c6916962d2854f1bfd169635f880d0d8e1cf4099873903fe21f42d288fd0c2e188436a860f065643c416885511f8e0d547cb88ad0032447461f8fbd177130fe9dc82a890fb141c14085250d7e2034363873d0e72169430b86210daa0cac14082d10aa20d549ed831920824ee218cc6170c1e3edc072887d047a005c7de8318901b1b342a98e008b4b1b1c30786bf101a16942a985510a9e1ce439e85231f8e2df48248c3f01ca380e88193da987f185c310860f0d4e09349dc80a4974b07840ed8c3e8b4b23f42d286cd1c01203647e90f10a9e154c31686c70c1e1afc39e8fc7209118b6406862d029e2e92700c559154137fe3668507154123f636386d30daa1b3435f85550ab623f26fecb8b1bf71a9c9dc48a38cf2228a6fcc4990f6934762d58942946300ac68e4337866e0d0c5184bfd80c601849c3411d823a306c08f8bf2823b04740918bfc9bef2c4457e8b05162613c458a4df58cd205f26f9c141027e2b626f6c46d265d35a6222866b087a3b8c35341cd86a6073494b8d689b172d941df92f49a7f07ac0ee81e31d6917061df85c0900f362c7534307829234fa148c1e70522201c1834de996ba3a326cfcc3d029a33f21bcc3790cce41026a5c6870d1a01f2180c6cb060135065748de8976f2edc5204c05980a3502691cd231a9534566fc81491a2936166c28d9f02e237d26c2c15f02ba36126f4c2f923b607521ccc3b3073243142334dd79bae05840b98df69bcf007c00b801d041e43e26edc14314753766165886d07e20cc2626d1df1899375e735815d1c3d3746061933d018137366968d959b2a3a820bec6a902fa1a9a626c6f3215642d247dcc53189a23ec7304dc180ce01ac8fb4ad582962b52228d2eb07c62fd42284d9d9b3a326a6dfc71d05fd002e35b800a9b7b30bc0a48bbc9a5b05340a88d2c9b733e8c1d34db784ee04b26d9c01d1f2d36c69148c389b5324f42668593079611226d2c3b9259a11a2049c1df0125368e2548fc09b4310a406683f3253936760a593169b2f39a40a48d5086ef08348634029849201f411b83770051098e331826286f30de420cc61520990de6354864708320de41274d95829235ba005ce3f1d923c14779800b1bcd363e0a48d1a9b1705246b94d61891235826c1c4e3033a12b26bec14b029e344a09dc13b25212ed62dc93c683cb07945da4d7b809224f268bce030292345a6bcc72124e935a610c837a9a47052c0a78d22846f08dc12486289ac70efc0e4415b82b64d4263dc4df0082451262bc6bb0d82138237cc23d10fa31ec9a1421184221be40a98c569abf39dc0a48d5e8983132c260442b885610942148dd6877b35a46b18f49077a3ce2592c67d08d113fe59285b909fd35de48386c509da00dc0198db89adb35b474b83bb1d0135b61df83b91d0535a61df8d6898a704946294c1f877e307a6b4c3b907823cfa2e0c3b507763cd210fc21f0b81358e1dd83c31e7513ce1df8463208613ca60fc3bb1e11087e2f0821e9767307c0a48bb28c5b203460e4333866618b26b0c049093e13826adc3bf05ed13ce1df84f29a9b04c492f4acb8cde1c4c0c64ac195222c4a316cac106762b2a2cac62d0b2935162138cc29a872bf422e8af09a6b4c3469a8b149a7b3b840a58e589a6f05446934d35a6164c345844c9f993e34ce299852f15f53486690814d02923512690ce5702a23482692cd4d029a05446914b9b97363b3264fd31915f930160a5929e959319ac8b58dfb1809009e01383a88dcb1b945644b9f8dba4c4a54cd1372242444c54c4acfa24243a45674ae58dda327a568c6dd15a21b945cf479d81a64a72145c3e107be2b92114c6330516080c11446438c861e743b246b1840e0d6c3584c9b9cea05246ae4b93a23e3e023eec66b0fba454c64d4b9197222e4a686c51f0a422bc2677c71126c906be12f90c1035e1eea54bd0db152d33a69a58fc32241333e7d183aa8e6b1c4439a91029993147c3574327917e1e9c19347bb8ca61eea162c86f0dc218b42e782c50445122e1f08fc91f410e1e2458386998b198c8064cc3819a3da48a54cc19e4a38942598f2e831b18c40c64c8b829a145a550c6c719151bae3889362880b1c343758aa088071b7484f407f814a027462584050806191403f841699733a640a48d68996f19b465ac297208114a628e88c886930d249c9431986320d5207fc52901fd32ce73a814d093e3caa656c617271a115a646cc8d0c42323436a832c994b0ae48e64c9f854e46ea30dc6130c361a8264dc62308a5096e125825b0399317e0ba8df69417282c62f8e78991b1bb48dd8b1d85722c72592c3cb247a257258ed0cb06590a5614a8b1d164a2caa645c6bf0daa1b4c47e4c8186e6495a0dac19d036a2d5a63dc1fd0e7d31e65228a39147628d48428a2298d331a463281731b2931de35f86c70e7d17a62f485e700e1066e0cd93b098eb01dc03c8d1098d305dc6324a0b98be282a632cdd102e238a21f5c3eb004249a2397c161271d1cae397872b0db131860ba817b1bf1317e0b0815d1c512b6e0af815d1b0d112e22580df0d2a2b6a46ac48711a9315e0a88d24981719346054c538242314a625c0e718964a2a629c1271be93136091811d1c2d312e863840e941705cc702497d8dda4184364c6c90959) (ReplayFast.packedGroup 6 0x301a184c2fb0612148c398430980720c2420381bf0aa607842d2842100f61be643b842100e6069418c803900ea00bc36386170da6183c42784af09ba4dec35287a10f1a0bc455687c705ee30ba2d2c1bf00720c240f081a50aa6148c36986c709c2036c18c8075005e16242c5915310ee073c1d691f9184a0bdc52b8cbd17c50bee01c85a50d6a1ba42bf93bf01bf187c3108421010a037c17d935b01811ba60fd914c8d6b18d40d3c2d1034d169629185a48c6b00e430b85870c1e162435385f31906280c59545a58072185c2c3860f0b121cc435385f319062cac501830985a22ba49ed41b3836631aa01cc507007103361f88ce480730c24a128041007a00e406686cd11a630942aa8aa0861300e418486cd0b4a2a82184c5710611169601c856b0613141c14080390d7e1b1c2d286cd15420c242b68038861300e42aa80390d8e1afc39c83090c2e423c30f8039279e372422680cd044116962b6873c8a0301d46228591195513ce27981eb03be3162279cc9503ba31aa273cc2102be2f6a25fc07506fa161c2c493e112a5112603a83b1077233320dfc5870b1a090c16c81be8073141c01c42218a723402019c033282623e2045c075005e328c1648bb1188a31cc62d83bb044200dc04541a78c42183c9049420834b016461580d9183100e601c86c70d7e069439e85690501069601c81330d9a069422c80cd0d8e161c30785890d7e1ce46ea85c5031607fc42b9059090211e448680b508922364a1288d311a2233c3848c03072a0f7427341a58ad22a8201cc6bf0d8e069c39e8c7700720694066879b0b8a1b548d581a10b0e0a0428c89b9122226c20d2c1a718ee1afc363873d0f3600e406691f1034a069c63b86bf0d8e1cf43cf93b917e20a049008106883730745ff815d00ea0df460e8c9d105a2ec20d3c03916fa069c066841b0f360c4c0d2c2350c421b540d2832b0f05106e30780390dd22df40d3823500ea0df430f841b019a188436a858706561e0c64e8ca11762311416489c312f2068c42841a5846a01d41be861f0c1e106c2c38c9d188a270c4c781a512f1069e14081a70e6600e4377829e859330740928ca2853f2df4310860f27b603946d98523049a028a0d3c5810d8e1afc39c81a71c0509ae62a87d118d9092e62287d118b5069e30b860f01ca37ea027c9af136625844d684bf135500e60278c770b9a101c01c829f0496069c1e5828100ea187c3ca80cd0c2e1b4c2a98501089a14e46708bc31922313c0f188508497013c63b829f0072092c14041e196aa31040f08c4284971884307879f0b8a01d41be861f08361e549e4879b019a1b1c30b86d30daa16242c5855304b6092c2709285089a309429c89cf137e279422e8ce084970d5c36386d30b12213c26e8393228626ca027c039053e1e7c3cd80cd0e66013a06dc7e710f9013e1688b7d0c421b54366860f0b1216341aa804904962a84127826b0aa607ec82590110592073c4ca896e80730a7c3ca879f0f36033401c82810aa6101c63b85cd0d8e1afc37c80cd009e036a203c4f30fda30ba027c6d30c3e1b1c30b858701424eec26e844d223a14e41a88c35192231fc161804e81b731dc18c80cd0e3e01d401786b5080e108403d887709922ab49bd87b30b2614e467540398d9a0b440248aa10aa64f6c06d81cf12c100ce01c803317bd0c6603a83b90776336a14fc6c70d7e1cf42c085a50a4a0c6414f45ef86be25822d2d1030d8e1afc39c86170c1e1a9c9dc873d0b024f6c292829e881b31cc0a58c18880f2e945aa429f8d8e1afc39c81ff05a23e5c00c81330c6a41241aa818b223a0a7c2f78c3e81cf10340738b7f24ed0a7e36386170d7e1ce414f93b8819b141c3668aa1019a169436386170b0e183c2c486bf0ad2423c39c873d1baa4f242e2818b03fe04cc292885720b2120423c890d16d602d42248c2510b224b449c8feb127d033636680cd15410c2635f86c70e7a1ce43699425115a1372066c0cd0d7e1b1c2b687f10e7903362d286d30d8e101c2708d7b058604a426e84af0afe1e7c066871f0b0e18b46de88d700ae31dc43093b926f602841e5880f1f22108c0d381d7168a0c24279c127024a306a184c07506fa13cc1848c868357162c2c48877075a06ac57d44078b4a15fc3ca879f0f3601d41be80cd0c3e183c20d86c70c4216242c586bf0c5a101c39f813316fa0b445ee8355049e07ec8088877075a23f2203c075019a36f41dd85a50afe1e543cd884f002a0df430f860f08361c7c01786170b12162c399928518a611348fc88fd0f66075c20386b496ab310463848ad9b924f3a3f8c739026e185c3078dfd1f2518d64568354819b141c06641ab997a2d545f440cd8d9a18d4066856d154103363668aa10c6a1e543cd85a50ad2033463b852322a621dc9bd88fc819b18d42b487950f36169438f807506fa16242c5873316fa148c8a9887711fa0eb41d384af127a35ec03482e90842235c16180a5209601cc10d80cd179e30bc61c91ff182a015c3f881aa979f04940a58ca2819b2ab403a837d198e00bc3e38c2f187230ac5e780cd222d1f1e5568075005e01646bb82f70f8e33ac66d924d17c523f69e486d30d8e137442781cf184a29a452b8a611fd6292a43ecc2f02422fca406d11d06a113ce03a802f25b613cc01b8c628c6b1b1c35f873d281e))) (q (q (ReplayFast.packedGroup 6 0xe403a85870b120fc40458b4b16a621349fe882508aa3352076c00f002a01d41be8b99006600e401786170c3e161c307858927b217cc1eb86a7034a19ec3cb925b270e15649e481d703e603b46158c35182e0ee41f8808b006e213441786c5023a50542268c2706da109476f852f166103b601985890b16037c01c803307ae4e1c0f981d70c2e16242c385f30c1e4f6435387972792156492d867b034a003c03a802f0c3e112422688f909ee02cc1f8808b109a2094362837f02460db464440b3993e3382007c015006616242c58c3100b2003c06d857d0166037e27b935e8167005467a861f19f201d466e83b90c2e183c668844d06da109406f867b0f2e1a9423383992792213442485ab105e231c6338edf2786504c29e825701662f9206fc01519ba109467c80df007213dc04187a081bf01d41b680390b0e2cac1cc85c916dd036e00a855919f5003e03a801519ba0ee402c8039005e185c2c3860f0b124f642f983d70d4e31f433d879724b64e1c2ac93c9191e075c0f98cf50246319c01b800f0a7e1432045c3f108d1021600a8cfa80670a0400ac0330ace00cc00a856d284a00e45fe8041007e00f42c48cf118224f8c56e8cd680f700fc2c3858d227a12fa019c039002a2ff4020803f007a1b1c369858900664e6403d85630ad23094141407b8c2e005401d861f008200cc22b86d30d8e4e6401c8bfd007a161c2c4807b0aca30944a38941128624e42e4844280f700cc24f857e806700e400a8bfd008200fc03185870b1a154c2a78551039600cc6418085097e3414657913d00f647f2042c551007200545fe85530a9e018c0e580331906010401f93b3097d00cea12803917fa010401e85870b1225144ab895b27fa07da00ac01501b6062c2b4856301da15ac30b86c70aa21e14019808508fe430c501860f1f6a2dac01c8959011630d40a58ca68067149400a80db031615a42b180390dd2280c2b5840727660cbc14386170d8e15443c284590a3201d4017860f01be19ec7da80b516d600cc4ac8c3519fe313c02c85d481bf4f2401c85870b122cac32b8d0516e62e4206dc0150ad2183c30b80db0ac641642a88b6b0d8e1e149e48c9f1a01036e2b48084802b127c00a4085807216242c382950ff90056292801501b6037c210812b0c3e18848c9808481bf00542b680db01be188436a832b03c2055406fc0390b4a1ad206dd2650029022e30b86c70f0a088200ac519034e005406d80df0252108401c80750c3e188436a85870b1218b41958085011648449ea941320961e0c6508bb105922142045c62d009200e430b86d50b0e183c2c6808b080e46ac97f938509e61a948fe81108117188436a832b0c5a2df41748783011504a611a81a10c5a0cda088c07519c621445e240df81b600540d3857f01be03d40948421063201d4017861f0c421b54195808504b6504c9ea884f022212bc0198783183a328c62282c918b601640ec82f681bf15fc06d81a7002a0b3c11a8b7d01bd036e00a81a702aa036c31086d506561e0c20d4155859e08d45be93be80f730ec0aa8bc6802b069c18c85190d8e185c31086d50b0e163419580150aa606ac21080490a4601ec16181b3227a4a8c504821b05d20b94125878d050a09ac0f6c2b712c106ce210807b10ee06cc02486d52356068419b840710ee103412681ed0df1093601c85870b1217cc9bd879711f906ce36386d30c42183c2c4858b16fa09340528069074e137442741ab802a154c0d3830903564efc07285870b1a44f42c4803924221b4c36384e100ea0df431086d50b1607ec86183d903660eb4435887706060e848a941ab834e00542a983090a321884307824d034206ac19bc0390b0e16244d989b913622f2c4db41ab8aa600e430b85870c1e16240d586a5052a36c20d5c6d30d8e138401c86170c3e161c2c4858b0be64a143cb844d184a4f2440a81aa86131b4c36384e10daa188419585890b1645ac9708877075a30944b382fb94c20a7e0a18a2a802b18840d386d506560c642c3858d002a1084024852300f60b0c12d913d2546282410d82e9187633c462a8c6d00b204943e8424b8592092a135c09509cd092e60e80590495096e310860f0c6a2df412681e18f0632ba00ac1a703c24efc0d380390c2e183c00a86a116f630ec0a58cae802b069c0f0829f0586161c2c6913d01b600543108319007216242f9825b043621ac135425b8c2e183c29192fa83c3188436a832b0072185c2c3860f0b121a9c31a85f316fa320c126916b25c207848fe83391955078601c85890b0e17cc50a8a77066e14020d9c0390d8e185c3d08fcb06ce1e320d3c2fb0aa60c240d388d700920b64161840708420c6401c861f0c42161c2c4808503c24844a0984f304b613cc42784af09da06cc4308059101e30e48b48c1a84b701d46de8cdb10a22ef20d9c075005e0df417b8037036647920f0c04905b2101c0f086210c1e012416c824f034a0c6401c86c70c2e1b4c36a858904b60d4c1ab884f095e13741c98fff27921e8435285c5228626cc03a802f0b1236f448d82f6834f0bec2a983090072069c2d2c6e9277d069e06d831900ea185c30781a70b4a1a942dd8c3919c62f1458f8e5e8b7700e42c385890529169636986c709c2036c00a8075005e16242c585cd250a07848fc8c250f4a0bdc3e68c2f0b76) (ReplayFast.packedGroup 6 0x50452a81f30a8a297c22e82fb9d3e05241fe42e98282290a167c5cb0e3a4712164c6cb1ac10afe0938d5a852b29445418a8d14cd0a0e4278b1a85032a0c52a908714d509ae5288a4b14921b749b641778a9214ac0bb845d210e3b2a12dc1411309092e0a08a6a80af015c0ec42359626050452041d9a24629020e5ca4f2702289202bc499024a015a0d3cf7d011626f2092c6ed0ea21c2c48481f9114d015e00784990e3e14640ec8553034e164c6bd870f202a0e4c3fa83130dde171455d800f100a12bc6f981ed00ae261451d8533148a188c0e988b711021ec451b8605147d015e1618ced186e32a46498057024a0b644308c51101e489a0d3c5190396126428c82350496096c32b81a70349096e539824d828628ca125c00f109e154c28c81cf0e22454c0b7836904f209c4125824d06661e0c6238611220109360c8818a849741241a882cd05fd08d600791d0844314a451a41f394d629cc5428a5521ca18bc85781d321a22b341a18a971645076624c86ed03e607642578d070e1e1d0c0fc8cf3187a332c67380d70772207c4468c1302c20b9465d41f9801e04cc859872a83ef003c3a987f51f8107ce0f9800f0dda440c388833306a24d94658889c83e7003c24c91d083c3291c5868b1926d22be20ecc519039726ec32b89af135223244d641bf837e27ac29889f6837f14dc29e89de837725a44b1897312ce25d4297808a83673fc44c041a78eda07b40e988af1eca069c17d41ab8a6e2dda0d3c9d526a506965388a690a52294a0cdc655261d05b60cd92ab02da05a46c8419ba1be3a8a0ccca671fc2296a0c8c16318bd062e42581491ab102d605a8a0a82df282c630815d02de34520c0cd19029238120bbca5108ba296a0acc6ff26e5055637f870714cd052e0a5817b02961cbc0bb8dae8297052c0b18b6682971cbc73c412992c20d744cb4123801e46ea08eca450682288a088c35b132d03be6d4874281db0f0459240df8cc61ac206dcf5f199d00ce2918032819b1a745c940b582c63182059c647057d0246116819a8117146c7eb900b0d5a0f7c35988b90a2d001e1dc8006810b1c5c33a407b866626ca03ac03f033101663a980ee80730ed459e40338c964d6200ac79b1305003e019800f002a01d41be8191173100ce02c800f00ea185c30780330ae615c401c86a1019a048a02cc033001e15cc0424039807216242c385f3001e15cc2b883d70395003e00a803900ea0df4007803f00822ff402c80330ade01ec1f7841f187602440768b7d097d01ee00780590066155c05a808b0ade01d405983f7178e016400780330ade00e45fe860f0c2e0174020861f0076155c22b8063090601ec35140b58c2e010430f803b08ae1b4c363939900722ff401e8c0f17da335448c8cfe81171b4c363939900722ff4020803f007a00542c48cf918ce334465f8d1c80b3003c00a807506fa2e640198059011602cc5bf8bba816700e42c38589126e24cc2e48930811700ec02089db002a01d41be8b9900722ff46718bed07e212744954059801e00ec02089db007a005436386d301b633d465f842b273224e2007c0150d9a003c4a480590ade2a8202cc00f002a252435f86430072161c2c480330ab202cc14a80390b12161c2f9807506fa331c00a8b990c2e187c8f18c3919c6016405a8423089a505404540b58b12162c1e4807507e200e42c485870be60442059c0151292156403a837d173200e42c485870d7e190c2f9860f0ed6337467a8cf901660fcc5df915317ca131421480b5037e4eba05ac0390b0e16245b68b710b962dba007c033001e15bc61d811d01be185c019800f0ade155c1e9860f0252120423886a3016a13dc28481bb175a185c3638785279201d41be85870b1234049f193e116b62e12094c01500ea0df430f860f0b12162c09485eb1b7204a423d807506fa0fbc2b7855707a6161c2c4850908ee075c0768b7d1f3634049f193e1029504a62b785570c3e0f4c03a84f702460fdc5e388a522a632b2091c03901663f5208ec033001e15bc61d800f00724ffc2c485870be6183c019856f27b2416405a88f9275a07e40eb86170e6e037c36385570f0a4f2427b80ed023a206c2908538823b016400a807519a6313c64883b124422b1a076c05900ea335c0c08c9681bf00cc007856f0109003e01985890b16037c007408b80ea0df46638ce319fe303c1f886bc801f03b4007801500ea0df45cc80330072185c30f85870c1e16240458c391856309c1f880b30d4215642268c35084a2cd459985c9167102ce01c85890b0e05645a593fd16a5022e076800f002a01d401986170c3e183c02c811d0afa113427b85090a0a055433d87970d4a06ec14c93c92786022c1f880b28117187c30b844d00ea0df466380151732161c2c4808b19c604a4624408b80ea022c426882506fe048c1b68cd482ab016401c807502aa0fc4671814d23f9055630f8617089a005403a837d198e2e6401c85870b1204446718ce102b22cfc59b852d1685044601c80750b0e1624088815919aa33fc1b692630fb60dfa0a5c511170904a62c893e91691048e9e4807506fa161c0918cd327ca2d6c5a04123807201d41b68da50702313c4ac84250b920e6208ec05901da003c03a80330ab2033430b860f0d4201d41be8cc7002a2e6401c85870b12341467281590223)) (q (ReplayFast.packedGroup 6 0x462018ca1306862912006c0af0672015c17d800d015e1464018832f00b202440f640598c8e083402c4091a6ee0a7c0d5403180ae0bec0488553001a02bc28c89d5031600c44278191039e0b648a9816f06d209e43fb418ba23600c60c0803101672e0c2988b8c815f003402b80910aa60bec28c80af034a02cc19781ed04ee454c0a5c84f039d02ce0598281148a062c0cc40b38166454c0a581cf06d20bc433693348167191c059884f0cda07820d2c20d034a0cbc86941a5a23614640e68281034a066611581990dba33a419b8a58839b446c2a9884f039e44746e840af80ae003417d80af039a37cc0f64277a51e213c0f0c3691415073628c8df30502291463c818ba1b60732059c00f0316213c1a881cf14160b64404836904ee093a057c5190ea602cc106911b065a0cac19780af001e0d5c28c84a909321b6437e8773117e3fa40f0822b14a629a446a8a70845722fc3d38609159d07861ab8773117e1e9c1818141159d02be597803195a207843ad400d80ae02442a98519001a0d4c3c180310f060d4c427819113a900c60078f231e36212c787818b1952035c01780a3014a4a8c56480211a9601a469e884f1e5a0e9471181e900723c52006c0570122154c17d851900620ce40078ac9015e0cbc19e8ad50db60acc3fa884f06560ca41738d7d0402003425981a115de2c2c1158a8e815f068c057422d94d214bc53841a393aa060629b853d160902be0578b83171a14c45424031801e015c17d80910ea60604018832f067a464436d810305661fd4195832905ce29b430a8627043200341bd83ab22f601bc87a40318aa6146411681a3117e1e9c54c803122a6028c052801d00ca04640e781a594ba19840d240318a3208b40d188bf0f4e2a642a984a9093200c433083030349068e2a981a322a6028c052801d0432019496f811906ae073c0aa87728347003c2a98519031612a424c835500621fd433086fd0edd0606007805705f602442a987530cf61464211866b159212a424c884f030200c4197833d15aa0a0c8c882c302060acc0908ffb06560ca4229844d223a29b46fc861504320d5c1c980bb1a46202435280c5180a171414891430cc62c1c57a8529162100c6007884f006219ec0c5835505b21fd412389350dfa0d6c1818a1714f6294c0448d311a7635c46b581a311310d6e4278a99115e3d94057876f0ee6198c1ab92df02de084c5108a1b2006287219ccc9f0a750cde2ff814114ad0a0e9ee8b2e845b2cbc057c1e11531024617d80570a3215fc2a6866b0122191c23a9041196a3ed4057822d050607b49bb829f0607050458b429f86762b5c56c900315bd0a0e2a6852b0a320a0c1408a45039b073451d428185022a12141c00f06d2025414187310606213c6b48d1502ba308a141c84f1bad08b600786470dee436c86c8c0b0bd20ccc1a8823b045a2ecc08090f8815f003c2a6866b20820a7423a8647084619ec3a980b3041a3e7c6b492a708820cac1968239001e24d45c78045100e12a424c884f229a170436c869718a6365c17988f30a1a1e9471b80af1bbd092e323820d0dee436411c8058812315fc2a6842300ae19ec04883530f06367473a8f251e3e213c8a985410d9d07360e69003053d073653c8a51054a299a0d6c2b105fd0246048833d06aa4d1464d409180ae0bec19c857f020606b4522810304961534211867b0122201c42782d118a61a5c5b28d8b088e2e8c233884d120e13b474a815d1b1d06b60d6854d0a560a0c0aa86fb0a3202441978a99115e126408281f71eca1dcc3b7902f06ae198c94b92df1ff6185410981cd1f6a16d450f42838df614ac28c8091065e2a6414188af093204140fb83571eca1bf43b941ad835a2cba125d153014a019408c8696835b14ac59686dd0a3202441978b1904960cdc5a886391535024600782b30df61d4c36d832b06521fd46fc8419012206b219cc57f0a9a19ac32086f725f60ce40dcc1b906aa464219cc6f70c82169c16c8d9c85030a045394337866e0786457886503c10cde3af88290dba2e5a18cc00f0cd6190487592430dee06e46b4928502063002184d3650dda12240fc430386d2213c0e342fb801e015c3cf82af10f61c449b2831724bd092e84f824a85d3427c0a08a38857f0e8c8e084b1033505de4e69003137d00de36e9313116a21bc45b88710c5e47042478989173a4b2c01b81db08be0afa02bc1d900ae05dc4dc89af05d226dc4b089a905f60514209899685f7146429585530a92151c17d42e98a321e842bf852b060606ec17442cf93e61b7498988af1eca25a437f84db0e4a0d744c0911d133906ee36e9313116a21bc45b888112c629f44ba81bb0cae3df4045848912ca14ac8de82cf12d90bee36e9313116e21141ef908705f6273a181c5190a56154c17486dd262622dc45788451eca4c344e683df210e27ac2a289dd05f7196422e8e9f02be10ba174c9c90116283a0bbc05702ee2c5c0bb826b828229120f9c88f156905de0bb81f314762c54135813f08262b62135c5190dba4c4c45b852b0a92151c57e8af11a860f745658df683e714643d0857f0a562c5436e9313115e3d949868b1882ef146417481770aa61e840a081430826289a0cdc701033505de36e9313115e3d9445b883b0c5e15fc295930d03e615242a3814104d605dc17d41f38a56) (ReplayFast.packedGroup 6 0xe0204bc3150e8100de04b80371475025e00685510ad2025c0884037806e26e401b800d0aa215a422c8519015e120423f847108f2039c077812503322aec4aa86dd0dfe146488e93a913024cac2f790f6824b12bc28c89cd13ba283c31d86dd211a22dc41d8edb07fa049429a8974824b3ac47ac8d03019e0eec446811186ce0ad2073c9bb022209940cc40af8a4602bc01b800d0aa215a428c81ab137604940d380e7034504962a885690a3211cc07781a30a323ac40d58125136e05845f040ef899a1d0c0ff80ee81cf24f48818048815f00dc00685690a32148c4dd817701ce02ba0bbc1ab0a72069a088c53902ee3fac088400f801e36da225c00f1bcd11260078d4a8887003c2284435801e368a219c00f25cd00a600780288863003c2604237801e08da215c00f1a99108600787dc883f003c7e0441b801e2b9203fc00f00fd103e0078734881b003c2254407801e1a2a04fc00f013d100e0078c4a87ff003c34443f7801e30321ecc00f188d0f5e007872887a3003c9cd43c9801e2e221e0c00f17410ed60079270845f003c11743b1801e4b8a1d6c00f175d0e8e00788228733003c3be4381801e24ba1bfc00f13890d9e007880486bb003c2de435b801e1662096c00f02590b8600782e086b3003c4104051801e01421a1c00f08650d060078f78867f003c8d8433b801e49fa19bc00f21f10ca600790088637003c24d4319801e435218bc00f0fe901f6007807c8607003c21a4269801e09a217dc00f24bd09ce007827285d7003c3da42e9801e442a07dc00f01f50b3e00787ca8593003c8cb42b7801e0baa152c00f22650a7e0078808852b003c2074291801e22ca141c00f1f6509ae00788a88497003c7ca41d3801e18a207ec00f0db100de01b826a81cf11bc2398264806f148c006851901fa096c0a080e71486400c0e98a3908e24cec01b8a3481cf050415b85690dda440c388835126ca1ce418b80e7193503f607e824b028209de51a8feb146d092e0a08a4681fb003c3a9800d0aa215a422c851908de11c4239824b04ca050413b8489237a4ea42de811d01fa22dc4388a410c5e29d499642778282290414a9003147100de4718a43148200dc51f424b801a11cc238846f0aa215a428c826504ee12bc24491bd0282092a13bcaf9148e2c3418d8b2c84cb0c546774255801e46ca125ca5511ea2a0c540803714fd0036291800c848f050c51441f3822e31ea0e9c2b7199228da0e5c33b15b106ee0078f74835718bc31d89c6815f02bc4dc41a3824a14dc0d14125824a25ba0d3cf7d034e275a0d1c2cf13e104964b48973037625c2006c4a7001903f60e981ca811302241ff40b383462c642988b0c80af06ac059404f801e15143878743099a03f41e884e2801b04944dc8125135204940068057009e1e5c2bf852b219226dc4d790871359013e3cb857f0a924324376890904f617140274125824a07cc522420582824adc57641f380ae003409287970afe152433490c90a322c2c58b8b031f4221a44018845239207cc5708b030cca02ac2188359040e0e4c59482652291049609281cd95e2050451a4125824a003402b87970afe43248e48df30a560adc5218a3b0dba0ba2092c00d093204920c5cdf300f7376c513400d801a01ec4dc41298cba17248e2407b80ae01ec2bf879f001a062c0e68129136e26a428c863b040a2f82115c9af1fd626aa0e6c519136e0734102c96103c314dc4d741cd935218ec5f085ef037344744c0418b801a26ea057c9b7135e400c4d6407b801a015c28c855300f602bc2a289b90a56062c0dc819902522f8431d89a8837325d44fb8145134d062e4dd8199031632dc4c085ef17c24ea4995418b8372062c67489aa815f00344dc851900ae00342a9807b0a5602bc0e68129136e2f8431d8176839b4ddc50789cd13ee100c4f5417782ee27020dcc63d0c7625e20ccc9c913e63fac4ec411193a2273c84389bc815f146402b800d0aa601ec295854d137602bc1978111265601640c5c32f067e0acc4db8be106ae0ca2088c00f232219ac3a9864121d6490c37b824720b235a42e2824b09de0c6415983e906520d5c42788170d2e25b2057c54d137614ac057800f0ea6190492186f720b235a42e285e7049606e4007824b0dee091c87586410cd61d4c08182b303623fec600900920fe26049568fb10bde0b6440b854112d901ee37682af00f61224387874303f2133203dc18b0dda09ec2d0852b00f6284483489cb13ea27fc50389e9134a121c1ef86370cba145c43487a9264e08144c58cb712fd01ee0c586ed04f61684295932b015e26c43c193770dc632dc881807b13021c1408890f68317003c15786ed0316122438791b90e85062e4dc85a10a561534057832f2206016419f40af815e26bc4d689a904aa26c2057c9cd13ee280415289ea801b003c057800d031607b48e7811c8317003405783030676062c0a08ad88317003c1a087530b7a050456240af815e003417d818b033106961c9871d09b9062e244906f0a32291451a8a431476332431d911307be1b7451b88b70a8a46f451f85850cba3fe443c83570402062c0a18a268317062c1964199815e291a0c5c2b3059102be9e282fb0a320c0c057816f82822bc2057d113115e3d940a08b150dfe1c94555813f223a2b62048d153014602940e7801d00ca)))) (q (q (q (ReplayFast.packedGroup 6 0xfc404c834c809f1bcc1c3864f09121d3c20e83e707e100a60a585250de6190c11a852503d6142c84485610de6039c85b83890c921d3c027814b06ce0df42a386430a8a12241458719157e03f41419423059a3e5c19f82bb06820d3410780290486171492b84ff0b66093c17c8287053e05dc56c813f147505de0bb82cb0a3a04fc5694177948e28d451b86570a3a18c40bb42438e9e0d9c8b783691ba2071c03d40298e9e00a412185b31fa50a2e292874f06ce1bcc07390b70a8a12247dd8e0e83d71d3c1b385250de6039c0f5404f96f2013a0a5c33f0a4a1bcc07390b70a8e14ac1458b79071e112c0a585250de6039c85b837d079626ec348896b028a27b2225c52b0a8e0a2c5bc85250de6039c85b838f02960df44d189a70d22267a1f8c71d28460d020a5c5250de6190c0a5428b809e0a2c1f841eb8e3a07aa1f8c5250de6190c4da404f8a4a1bcc07390b709121d3c3cd804e8517039c2a385450a5612243a783f113764c34461884505160d9c231814512c6112c4b2446393822744225c71d21f61392145c52b0a8a151c29286f301ce42dc1be89bb0d22257c225828b1339112e295930d1186211432b874f06ce266c4cc899f08ba4224217855d0ac2029c19843f193460f2e4b8814513e50eae4d78385828a265a169cb5d1c9107fe040812c83d712246c141e58546001a0efce2302ba39c2023c243008d075e35d86c8836b0efc8c44109877e049c3d740a592aa49144fb853513b9023616680fc804f0f2c5da85b9004d01be2ee83aa80270f544ae4007800e112c70a4007800e3974239846f00263bb42a885631dea3bbc2598111075a23a2009c08d1dde0efc0378dc5000e397423784730222010477584b500263172046c007093e11ca037c03b000e07fc23940078d363bb407980070aaa159c77a8eef02ea12cca1340078d363bb4642800717ee2e1c23340078d363bcc23c8eef0aee001c77683bf024203cc0848c8518ba2ea403783f508cd01be1df84ed10b61d1423e8423102a4c0c6a4807300b7054404640079dda0efc09084af096a3bac02d8d49170e054403b83f5011a1ee43e088c7106a11ec23184691dd2108c2db800706d6467477b405b896a3bac25781310212038c90d8dc517ee2ea402d83ef07e202940da8ee880b712d477584b7095e0efc0908131006a330c21190bb1dd201bc7c88ef703ca3af402d81eb03be3b4c76182d317b1016e01a812103ca00bc1df928100b61ecc426882b0e4211a43f2838480df01bc0eb83a506d62bfa23cc1311de603cc34d8eed0ab63bd40ba851108f23e1c6a4447b8e5a42ec6e28bf70846493a0dacb570bb606d223ccb8702a201dc1fa87d9011910e6288815100ee10e2239ce5d08e611bc4b04473829a3bca237c44b0ba1119e1648d48889732141b343b98c8e112a126c3b913f5045608a871d09f6138204fcaef0a62295204bc4fd0f3e027c3a0824d026e025c5c586a8849b13f43cf809f0e1e341c3609423049a025e27e870f0f3e027c68386c12846025a04fc70f0f3e0abc184407d8c8a0f8c335906300fa027c8ee445f80be01740c9445588aa1e7c283891c801b00342c044558a0e1e7c38886ed055e440c13542758e2209d219ac9b9066a2632228c4f926b910d634f82a887fb13f404143db822215ea1dad067076900de2aa854f006d0eb601e906c84c718c4963425b8ea60d72126c1110b01073636e86ff20610716088857883331c3c376848901f904662c185cf1111039e0cc86f30a4a02443b480e7068e1d948ef81cd0ca24d12073c19909ee149437980910eca19443b491df2112468c3a785090a0e093494582c90e62028c0529131003a17f408c81c50d2e039c537424d8332149404881cda3be07340bf857116e9066629286f301221d9430691a309ee066404189f1049a1e1c4d0424d828a25ba0ccc0912112468c28384f709d226ec59381988297052c4f84199936a26dc89f89b0812313dc2838791012203fc2ac91a30a4a13a459389b5136e26ec4b089ad135e34d455d8487118623047b18903100621544378977131a405c25e86e1223a05cc0b88e9b0e46260433e820304c5052e4b78145134103fe0ac89eb0e06283a048c7910ae6156429284f7029628ec3c883ad148e13dc28485050a4a468c2b785590ae61e441d683fd0122193c07f81990946105c7d283db104e0fbc21a8a408123024429787f904b6240c126425ba68a3d8c126ca350a52195c07340918e9e295428e8451067202441088cb90946213c1e08d17097221fc1268107004a1c6c1d4424d92060932048c74f0592499c04893451ec6096a228c7f912f61d8412d89931ec64d1221ac5730ab215bc32b90b1029a3a6c6d78e911cfe35121fec3ad09ee28e21d6c7910ae6156429284f7029709943a787f90592052a048c34b1326024412640ff8e9e13dc23580ff23be0b242ac827da00a148c23583e30bee114c9338fa30c3218741d692a08417083c10542778dba428a132c0b313a907fe24f8110835709dc51d41a78e360bfa0d1c54f0221025e240847f012d0666699853a824b1e5c238812482ef11743e1883d0d0505861af8aa4824b15242bf41118a4a00da073c141130d00de073800d006e148c2a888b1266e1d4438b843509320ada077c367039d039e0068569205200da057d08304fa) (ReplayFast.packedGroup 6 0xd5c06f8287068226e44db88870dba0bbc4c689b121b6134c0db837d0b8a4b1c44a88390f4e0fec305808705b9037e103874d07ba196431887ab0de22254449881910723d9c4008583064209844d8832f066a1e0c0e1864d21b606dc2e1837d06e60b3c1fd820b04a502a605481a90f224922054c0a9136e06a405489ab132214940aa87490a161bcc9c983dd0cb218c44d880df12ee1b7c2e78119043a16520aac155249106a63798525065e02a44d583dd132226dc06f81a903661e441a68867136613c44d641b3935e0cbc06f89b707ba1e442a38765215625844d68651136213c44bb85cf13661c4c0d98347070906ce197898d06161b9c0d941a9932226ac054832f01be26bc295852d135a1e4443340df9376037c29989ae81bf26dc4dd86ff07ba18c49a583f11186037c438932d0b8a172c8b789b281bf0d044c0834901be265a054d15d0a4a1e6c0dd80a90a0e15da054c1a9015106ee0d4867b07de1e6c28380a911fe03ac241863f07aa25f2054c0a90a9906a63c786510cf606ec0d48341000d06ee3c7917c813b158c04e41a18bea26020b3c1110b0105563c889ba816726ac1ca89b281531c3c3a7879b0612059a04ec56b0221011e0a88d4e802b240c379874f04d61b2c75c8011a3460cbc4818f630de60cfc88e81bb008e004400a8a4712c22edc1518a411432284c4ea8d35000e230c2b087ff1de205441144015a23a468c7b1809d015100461e880110f3600545bc87c48153011c37981bb23463d8c88e82a3067e240c05480b3000e1584778815124ca351a054cf630341011e37981bb23463d8c88e82a3067e240c02380a902aa06864c0832f136a25dc4c689ad1376195c1af82030c661ddc46187ff10e241c411389b10342197c85541559a4201248b585d2815344747b1809d9582443c88e8f63158205041a04047a23a468c7b18bb70696193c8ae89031ec6468c88e82a312c23484054916b00920274192835706961bcc0dd833f057245340738a4702aa09f43b988bf1fd20b1c12f838f008e075c17f42c785461bcc51d82c706fa149c2568029146e121472c83e1191509f6295827d06710b1e3a782c70f5a1c6c014831b1dcd0b1e3ba88c310ba21c419b858f14ea0b1a19bca25142a165c53b409d92c2468c7b1911d05460ae44819297065a0cdc10c8049176e348404e80a91a8106ee1b181ba869725848d18f63223a0a8c4818bb7268a3482160c48d058203f20ddc34b03750fce44787910f2a4dfc56f8ae115ae1b74513928715b10f9e9b286ed07de15542af8137017e2a7c3e281f882531c7409443db8e3a0f2e024901485b7209c0774029805215320ffc1ff05b50eb62a284dc812b02542818a4687131c741ec4253810e094a0f2cac103c90dee30e861501c20a42107c5530ad215b42b281c4802f005c10741a3802e068a1bbc01707b5003600b800c835f005c0d741c5802e071201bc017006d082e00b820a8223005c0884059802e016210fc017043d0d3e00b841a819b005c066434b802e2c7219bc01719190a6600b8298862b005c5dc42d5802e0dea153c01714c50a2e00b87ba8503005c4084209802e144a019c017006506b600b83368357005c23b4143802e243205fc01720d501f600b8f8080e3005c8654063802e1b6a030c017214d017e00b831480bb005c1a74041802e2f3201fc0171ff500f600b8fe68077005c153401b802e01c200cc07d0885005e472801b002e017c02e8041007e006401d803d00c2117c05f8063095e050c20e85530aba06ac0e38369020e0d2c15588a30a9906ae00d841d0aa6050c02f80190355050e05f8929028602fc00b841d0f42006c031852b119a195c383876f117e1e9c0d68141129d06b646681410b5e06b44874143802e2482031c0630286117c05f8017007600f434b868f0f4106ae48181068287006c0148914817f117c01d803d00360f2c0e34063919a050449f40439a3205c4687401b88be00ec01e81ce802f117c1c483e707e6233401d803d11ca073c34b85530596147c4a6895107e6233401d803d0286005c197801b05720cb41ab88e50d2e073c2a982cb0a3e148429583cf117e1e9c82f891307ce017c02e806100c6408c2a693a91295006e00b832f0896050c15c838907ce0fcc02f805d008200ec01e806100c6083419281c7113e23dc47788f111be1c7432e863d106614ac82e80be802f112c0a182b907ce0fcc3aa88cd00ba010400c8017003600ec01e832b0c3a189c1bb8d9d0422159425385530a460eb41458043039e06ac140414382860b541f383f30eaa00ec01e81c706d208241a942d587ce233402f805d007600f403080630286073c0e386970aa60da4108820905a9050e47081431199112e02f8019035a041a1f3c8cd07ce112c4708143828623aa225c797083b017c02e803b007a064c34b43f3a346249a1f8c6570ecd0a5e0b88d9a8413082414b866d20e50f9e38b83630572227a0d6c03f007a1c4418981ac87971dfc34b4389808200fc1c3c66722910d363c8860086832e544c042bb97ea436a145c45700760dea127c6630eed090e32c83dd08ba10ba11acbd322f61ce2107c555034507ae1f9879c82ef137c62b8489264642da0a5c4cb0781013e58a8b190d222c3a014c6f300521894822855d0a4a039c1c3804f09121bcc3a7833f06ba)) (q (ReplayFast.packedGroup 6 0x1b0c36b82cd00520f22047c71d0a99003e9fb8bc10422014404780910b0215e43bf800f025a0c941b4408fa7ee2f0410883c10e2e1c7404780b18ab205fa048c43f07020dec181408fa7ee01de13287f880a301440db805117820d9a028c147016203a49fb8bc11196345c07980511b2a04840478d2500ee202c69787cd0fc235e45ea818f01a2035c13680cd1971023e09982d103e2128416b841e80a303a4058814727ee2f0418080510e4e0244692814f011d0246168813a811f03a4058814727ee2f0468b8d5f011e0344690830100a21aec24b813501e6232c692880b110a1f5416187fb020e055412b828d043602441aa4155803a4de415e408f83de09b4978823f067501de058814701d24fdc692814f1a2e03cc465880b0f9a047c01a81b51972038403b81ef04da10d203bc0e90162051c9fb8bc11a2e00d4692811f01e6232c40587d30f9e1d140a7807702921f340da8cb9011e032401587d50ff6348406893a7247e00e414983ef1d1e19ec0c4408f81c20b6420491e101a2086c119824520f648bc04783ff06063a141f7863e829f078c0f380c9081234820a3d3f7042102c69fb80b0822712241ac40b1822608441688d2505b203240f18bc105860d9c46580b11a2d044e024811302660be2089c04927ee2f04074810701f203dc08982f907ae2ba2089c0f701f200749fb8bc10422012407480bd017619e417c83d70dd2447498f827e81d34fdc0bf40cf860e3932064ce4b029234e2063cd6f029e3c82058c0f3023e2b0c40540939f5646a203cc06727f1016e168804ba5621c4421540138192016c78f81b31c4a004c0ba8078802706cc71280f30192016c78f80130ae2032402d8f1f0366389479284650abe3302009c0131e4a032402d85711e3d004e3e787b70026373c0258f110776016c78f80c9036638942af80b0809706cc71280f300b63c7c064818d1aba01dc0258f2b02a2051c28880798abe3cba025c05b1e3e15ac06440138366389407980c900b63c7c075813100f2004c02580c701963574772807d01263c441e6840b21fe006c8988dc10042134c1c8409380b63c7c064813100fa3cc43ea880f0f9e06cc71280931d8a033c78b83c700ba2a1c77c40cf8b560552049c0c900b63c7c07581310366389401a8cb1175a07bc1e38f1706da05543d185a9032a07541378267052a0d6a009c0790366389409087d30f921f3c07980c900b63c7c0758131006a48b412b80131dca01f479891251d7e07d400d83cd078e3c4478b802f06da055404987a30b523b140ca81d4802706cc71281210f92032402d8f1f01d604c401a92511d8a004c79883c303d2449491781131d7e3c444e98d5c80b7016c06481b31c4a033c06280e901ba038c0038dcf1aba05c40d18f2502420efc0dd8423084e3c5c85d8f11030e1f3c3e987450f92044c90b82892459061e06780c901ba373c0d18f25036638940908186837706cc5518e248347032406780dd01c631d46ae8dcf08b2016c0d98e250946127c7888a9f1e5646640a88423084e16dc78b836b24dd061e07981710215033e8f580c880b7033c78884f71e4a0eec0d98e2500b602c60e48f2e80b7033c78884f71e4a0eec0d98e25024212bc06484ed0162216c02d8d5c819f128c0d980cf09be0f141b980c91962061c6ae80e3094e15dc20590ff226245041c88177003e007432681ad0685061e0d980cf1e5e3c942578e25094e3cac0b4c1750871033e0d98e251e4a048425780c9019e35742af8f1f077e13b442d805b8e8a01dc2af85551e3e3cac1fa80d300b5033e79280cf016305a425781b3016238920b4c1b31c4a32c416481711b9d033e06483bf0375032606781a31e5639d406481b31c4a05340c340cf9e5e0ddc73a81b31c4a05a465989608193033c0648d5c8377157c78f41b78256464a0d9ccb106cd06a611d82a2819332c406b80d501923c7c7728dcf22a645ac329840104620c0c134876283431c5480a418d8816454a0aad241230612d41cd41458d960b3420f411998ca037e0bc81751b1102b63878489062e0122054c341136901c615b836300e23dba043c087137602a411589b8810f021c48486311356171496380ad010e0ff40548659132204642a380de8233224c41f88971f9e1714376870b0ea20f744f488a1140e17642f085e301be14ac216842f0726029c3ca8961076a0f9c2f68e94815b021c1fe89ab015a037e376870b114e24243ca82a7022242443008789225e15ac17284bb127a08d2056c08707fa26ac4c886311212171496388951fd220e429586ed07ba005c4d7851b1fbe247c28b408781be02a450680870a5626ac4c880ad1302151c4f3814510823fa408c41458a560f7432c842d07260e547b08a04815b02b42a389e6815b1d1c29583dd0cb218c40a28a05015a0e542168843107e3f3c4498fcd04b21a120a2c52b0e2619bc0c68869023340cc4f940df810e02a406f8981023227d44b0814502a904664c889ab0a560f7432c86310a8e258408c88b7115e21144388865085a19fc1c985c50b964ba44f1936913dd046636e811882ab44741f940df810e14ac4d580df0dba2584055824310821e9c08cd391135d037e05489b8810f26444d580a9010e0fbc4dc89b710ea2622043c087236a26ca043c997034226cc12b875107ba18c4389866f2302) (ReplayFast.packedGroup 6 0xac0a881e71c7e005c2b384a71c8638ec7188429077e049c0f5400b80163bf46a881511e0a005c2b38f071ac63c02005c11d00260d5410d835100a6001c02280f1004603e4024807911c6047c0f3911d02161f3c3e98745203a01540498567094a128c15e84150482002a049cde31e9635cc40e845b25e501561df803907860f947a28bb51ea9011e94d80150326037403c80bf0092011c0bc81751b31011e023817100aa005c6f5405580921adc0a88d10808f01240238e3f02a2346a023c0171c8500be07380ec804b05ec06f4015832603742b0802500920054017817b023100be0c980eb0ac2037401785730ada0094024805524ce4a6c03c80bf256a113c08380f9012609043a786f3083e236c2564025812615842b9819301d60374062929b00f202fc0258049020e033c0638025008d031e0a88d0e804b009409180c6819f05446b540c782a2346408f881d0846109c1d28d66812715842b685730326037494d8079017e012c5c5818501263d5c7a68f031aea3bc46f28127077e079c2cd87cd0092041c5f58e3d01e2202a049c02f009600541328049012500562b0856d0ae600bc061819301d6037494d8079017e2e2c024810701ee00940118055089e005409183a8802b15842b680790ce2114c3138085002a0cac3d0835525de06f49844085a05a0da202ac177067100be04287910ac215b42b9876d032603ac06e929b00f202fc0258b8b020e00bc02a815302a2104c1a88d5522c6342a02ac15302a230246ac402f809200bc7818e191df6358c77f402f8092051c07b875108261c5c1a8833306363c9c02a80cf018e355c78c8dcb183e079c01781271b41021694d8085002e156c07980850a8e156c00b80c3032603ac94d8079017e012c5c5810701ee03e40a4810d06aa0cf4009414982922a742fd85fd0dee3e2a0a4cb2b029e12b437b85fd222205220a7c75109560c6c7c587810bf6181c0a4408580f2012c3008049020e03dc0118084829718042a58bd682930d4419992fc8187012c45380c281db149407940c38e22030c3a7842a81871c440c980eb01ba012c024810701f20bec376849526ca141c06183c90c32188c2b084e10291012e076819301d6037403c831d009635ec3a787530c32188c3a8805302930ccc2298339195103b600b856101da012c3a980530666004a04fc149013e2d1a07ec6ed01fa125c39f405780ae08b4542414995de14f42978a4c828f00d45d541459d4a3a4c01c8e06827721d44dc400d8a0e0032091c01d00461c740f940cf9c423c346a980cf1e15045613c9232816726ec4da89b1136626b405993a4813318e43554041a17e026402040ad815a24f200cc6450031043e3cb9338821b191c82c8bfb0a9904260c2814d059503b60769247002a2a2a079c0ed020e00942468c4c81db1bd41a3818b0dea0d1c55d40a9854602a400340e9818219ac14840d98ca607fa06bc695080d03460c58aba819f12cc0b440cd8d860512064c0d901d9030e3a982c08163122408a408f8e1a056a03fc863058901f63a5848a80f7431c03f4077841201f42bb40518a460e3c84a864b23b206aa014c5470341003e0018be7005230cc0af800e805300a4028857519f901465f38cf702f2188c30c875308a6337c214824714b100a62b08cfc801f1d4c03d400380060b243a9818a800b13dc0bb400380a24fdc1088bc100060b447cb801d01f203dc00283d70dda048c185400595d20bac05d86f31019000e9fb8d2517820844028800f0c2618541b38d1701e6047c03b84931a4203440f380031972023c01483c100e612bc26384cb0ff2055c0748425021a0ecc00287d280e70ce42a687f880532f040f3849301a20d9c68b80351b2a15e42c083bf0ec201cc05880c9005a04243f980291ba2030406186fb059a01a401080cd24aa03a2066c24b246902c6309860d05b20e8c1aa407383ce047c01a87d30f9a222c3f08d2f02ba063a001d3f700a2124c69081e701a22f041b38d17023e03cc0709083017a095c13c8021019e01cc6ca800301d20fac5b084af0b52456408740038072495400192d080e74fdc5e083671a2e014407080bd00e6007424980d11a42047c0798035042204d42ab810702ae0b6408580cd019101de9fb8bc1001e0d9c309860d042201dc06b85450af2052c2264077a7ee2f0469283671a2e047c09d80b1088e01da058d3f7001e18ac6928bc106ce345c08f8147197204ec21186130c1a1134074852b029212d40588d9482934fdc5e083671a2e047c079805106ae05240a08b0482930ecc5358a61021a1f4c4189279073a0dbc1b8905b079d051e9fb8bc106ce04ec2118d1701e601441ab8459087610f4238846b01d21fe40ab84b915de29ac530810d14ca14543e987d71062214c0b583f9106e3d9426d8a2d14ce141c6ca413b88464fdc68b80f317820844028876d0a92023c3fc8157087603a425c8543021903a674781491ac9035e21d889b02fd03360f1802d0f9e1f4c3e687450fc240741d780cd09060fbc91f818f1a5d03361ff817e8053095c13c8197019d003e00793f71782084402880af0052023e047877f0f020f042c0408f8af215f43bd83c0805301449fb8bc1001e02bc10880290ff215e41e0871d067100a69fb800f00a22f041b38211011e00a417f82791ba20f64244854c8053))) (q (q (ReplayFast.packedGroup 6 0x151c5978547019f147c58c40cb80060b2a063c2b906c20bf2061c011162d02fe0058011017e00dc06180030d6d030e05f854501864eac09880c709120e2400340c3902a499434b40bf8022151401b84d7016e157c05f80c306ce1d4c6738cd9018e050409f881518de2b9a063c1511791030e67e8366817f004401b80b70abe004409584d909a24a6c03c8007017e0f6467e8b81048102de6cf8366802b004400a40af8022081204dcdab096a369a048c091015d024e0088354811b46dc3918a89136102262388fb519324172043c1d704d501de2be857708da186c09c80768107021c4d4407f85d60b8c16f88dd007501f603787a080e34a6c03c85fa802b1e0c00a406f81a201bc182807080df01bc2b0841280df01bc3c882b906c6181a038c75106ce2d32037c36321de0acc1968365219a1e5c107875100de01c418f90ce80e30d9c0e3406f8432189c30e861505660d9415187510eda25845db8d210592100c05182d11736105c3bc831a80bf05d40bc8d9280b7371c0b88e1a8097130c1c440478df60232017cab7005e011c554852f1555011e7fa8aaf005e4cec5538533155500be7fa8aaf26de44643b9900115622acc3838aa70ee22aa2015c6870d1a074a00dc02b04b601c400d869b008e0dda00dc55d0aea1a4c34c869f00e2096c017802b0586006c427805b001639940b6809b02ca1c84596892512462c24186853d01aa012a02dc75320f6038419480e88037120423f801a8097032c6d7404788e21532017c1050056050c2f886ee805704d40a182b3026a00ac37d8753005e18543138219042e011c08184a305a9011e1e9843108e215bc037402f85660caa015c28103f6204a00dc30f0622006a014c2c90d2d006699d8264802b0d4c009400b92c2016c00580150052290451d802b0dda00bc51c9357146e011c13d82af147e006432e8220808f00a4520879f005500be51d80291482002c015802f12c2016c244870f00be1e6452280470d5e18240258a3680bf00ac38784890dda00a45208743099a0abc0fc402f8eda025c132402b80161db400a8029148228ec3a58a430dfe00ac295853304ca28dc8d1866b08e200bc99d8a45038a28f451f86dd0c8240142c2865d146a0f7c31d9391116e20ec44088790402017c1078fb520b217145c585ad02564c5202fc0291482190437b8961002a28ec85b813124ca0df45c580890d4a45d4509402b8016290c02d8029148228ec02f8a39200600aa02fc00b14861bfc02f80d10ea629144b0800b14760d7488e811d198a286202fc02923462902025c771205e28fa017c0291482468c522805b001628ec37190d10bfe22dc45a8a39110221bc24480970a8a4cec5218129147d002e52380291482002c015d1a31489002e015852b001628dc0148a411476432451c804b146a421c9f88a43005e28f2025c02914821e5c3348015123a043c018c131171500ae0058a370052290451d879314861b74864879714721804296934d147e28d41ca86450a46036c7a3400b802a00a452083830f2e0494238854920421e2c94d80790296002c6fa40158052290451d84e90a0a468c27b85070a12291451c8a430e061b740158a470f2e012c0188a35002a18ec9a6860104ee28dc51f85c52486172451e402b805229048d18a450a0e290c36e84f7147200ac51d4055862a4102018c029148219a451d933923960c5414c88e703fa284c50c82a10cee18f410180e5146e00cc3328a3d0b0601f2014c02901ce291451d8055148a00a451d84f70a0e28e40418a432006291a014ca3b0022291402f8a390052291c32b9051117e3fa40188a37269e2582018c029148e00445228a3b00be09940458a351472401451e86e3005724044b040298052224c0188a4300222914317890907061e542e28a370cb2098c33f8a3508b2148c0b3857724ca10541c5802a80bf00c4521870f091200a44578011148a18bc02d80470eb9016e008804a80530044014804b9476015452240299eca21940188a43147600a451c930b1f42291c1c18a36805300c452186ed002229143178a3b0912012c51b8f7d148e1d4445382e10051012e0188a430e1e12244398f650dda0044522862f14761d2c1c1933b075a291c51f8393073e3fd42d887b106ae070c2e284eb08a2401451a80c307be025476b805f0cf2080405b828480630344008805b115e012c45a8a4512c200c40498a2300fe28e42a380c680ff1b743178a3b0e96121c1db8703146e01fc8028a3c812700c42918011148a28ec4b0851f00b622bc02586dd0c5e1bec159811314720edc51b80030ced00c60088a4512c2016c457804b116e1ffc51a80150126401c88d8a19142600c495740938022291402d88af009628d400a8093018f1c541e540c389120a92049ca3b148a28d428d805b116e220451c82bf18f1016e52286dd0c5e28ec3ab80558a3e2582025ca470dfe28ec7b28873261a4d9c2958265146e122499d8a3f034a066a008c0d10a4a1bcc00882b91d71011e4b0811d062e07b2022c1372206030a017c5e504e900ae2ad85610dd60e3c2af8561002e01749328b81230a016c1288a130382089200ac52b0a8e28ec8438a3880171fa489d901104e2191c19d4007802a064c07580dd018a4a6c03c80bf00962e2c0248107005e011c02280070016366468d8e1d1c6e) (ReplayFast.packedGroup 6 0x21c08c82c901d209cc0de8067039217e446e859d01f60632043c20f09ee01de07a800b05b60044290809e8043083c005875300ee0b240ab802102a203d203bc1cf001500c688d82b903a60d84038820d0ea606840c1805d041e04f40aa814f256210cc0718573089e00c40de81771902021c0eb80490f7e0bfa02ec13d02aa053c0b2816900ee04e402e813b053e113c08e8f91022204ac0588089004e069a038c1d306ae042403889bb254a043419781ad839a011a038c07d001601c404e869b016e0ad2038c07d03a60d8400582b922361d4c0ed92b1000e070c032812b03be01c40d6871b0ce24c7432682ff0522009c22741df8da205d42d141db80fa0ddc24f857c83b3446c02441d385720834196411d8a0a14240cd40c1920a0a3a05ac0b5001500e61df80c10b8e047401c929d07ea34a20a2cbd5023a05120e5c131000d062e001854c82c72114401818b02c60e4c44181ca80bb01740ec405980b20762009c01303b104a609481d881c7038c0ec41a98cf606a20e5c90b03b107261c381d8838719ec95441c18cf60792038c67b00e1022604481d880ef01dc0ec401b80360762015c02b03b102ce33d80b280ab01540ec40e981d20762054c67b015106f698481d8837711540ec4097812e07620dacded03b106ce6fa81d883630ee40ec41af889207620bec17d03b106b633d92c0835710640ec41a586f2076203dc07b03b1068e20681d881af035c0ec41a187ee07620ceca9503b1066e18a81d8832f22440ec4195960207620c9c67b0e7506462ef81d8814319ec050418f8fde07620c6c1ad03b1062e2df81d883131fac0ec4187a5da07620c2c79303b1060e18c81d882ef49ac0ec4173a30e07620b7c67b05d905b61d081d882d73ed40ec416988ea07620b2d05903b1058e2eb81d882bf1e7c0ec415d8d2607620adc66d03b1055633581d882a7199c0ec414f8c8e07620a5c64503b1052632081d8828f19ec15141438cf60aa209fc67b0be504f623881d882770a740ec41398d42076209bc6a903b102fe36e86e4805f02fc193802e81e30d8c15c80f08207384c0b88dc280a30d7c127403d84be06c437b8103020a00f40284135871e1bdc1cc90b6802711c43358013001e04d40b385090a0a015209ac013001e11d48f540e381c6108203ec67b00f90176423905908e201745f7816680b308e402c41298d3a00c40064125824a057414b41259be2057c6c041239bde057c6bf411f95b62af208ec02d1461017e02f8bea823304646d681791d5104660b1829a822f440c287840e822701bc4dd410f8dee0e3c605828b095904364db810b8016050458a410980de4442083c09301e6004a07cc523035d0116022936281d715cc8f580e301d6128c24f841500162a7c0b789a881ef390c0b88dea80af06440ef40118022015a006c011001903d6008813a81e7004419e40f18022181a076c01110bd039e008843681cb00445a7407d802201f206fc011164103560088352818b004457b40bf80222ad205ec0111419025600889f480db00444f44047802226e201bc011139500d60088b0a804700445ac402187da058c0ae8d18801f00443c140038016004405f855d0ac2151401b852b000620540078021029a205404a4021802200dc2a280bf0ac2000c40a80210046045c16540238a8a02fc2b08003102a00840a9802301ea2af2011c0110046203400880bf0ac215140018815004215742958037001e12441c440038022008401180bf0aba15842ac8545006e373407a80db003a000c05e902b018a053469080f5000603040a0815102e634ac69382791a3e076c0908035095e245c6ad4021802202fc2b08545006e039440a8003004205340a88ba68043004401b80e5000605340088037017e1514072881506ce157400184890ac2084492c8d250ab2373401184af018200d409080df09aa011c083806d00d6019405e9075004208541d3867303a6039c6908b4503ce03543298a2f074606746b6893505ed035600880d50421039e11786950555037e05f855901bd03960088023017e15742b085590a8a00dc295800f012a0534008852b001e039426a84d7099e054c55e804710190396295800f01bf0d9c2448e0e801f1d4c00788ab01ca053406f813f02822b9a072c14d1859037e614842717a1036e165810901ca05c406040d5808e0d52060c1511a25008e060802300222aac28f8ab4814f029c5ae8b5e8183004405f8561006e0302011c011017e158401b80230183000c007809586ce0b2a011c0110a8a008c40a814d0a5602fc2b0855d012a035488380db117e1e9c2ac84af018202ac59d90970282054c0088b6920be2d8a060d107118a1f7c1ab81831b5604f409083bf15e5008e008814d012a02fc2ae85610a8e151401b821106d21d4c19183250e3a0d9c06f80ab01ca3db40608065004503960a88d0881bf004459d831b0829036e0a68c2d01b60d9c19840db902a054469540af80222cba011c0110e3a1d4c24481f707121bb41aa810700fa4c2401193a91f7236ec6df4095817e15842a380af012a03363a98366812b02541b3814d184502be00880bf0ac2151401b852b01aa441c45f87a7015e147c290813f15e2425c06681cb20be2baa057c0110a8a02fc2b08037015e03360e38753102a0304867821100ca033419640d58022)) (q (ReplayFast.packedGroup 6 0x1e9c7b8825b131900a602380d1021226ec019800b0a7a4d4c45f87a7006a03d401680d105720cbc0148e51117602a2016cbf920be00b44c640358a7a4d4c45f87a701a21d4c0148397173e263408b89b6806726b406882550052034400080a9135e002c01885370cae0344023862f1ca20cbc41989b68063034408489ba805300640148031135a01f400580d1008e06fc88d8977006600f408986570e0e26c404c832f00c644d2019c031001606fc02389a91376022c4d7403180fa002c12a83aa805303440dc8029131a044c0238bf9115e3d9400581e1220d00a601481130062011a014c0d1005203cc107832f015a0344106870f09fa1d4c2a29191010604d402081988063083c4d6870701a203cc10680290cae1d241978109131a09944d7876f0a0e022c24388c11352043c4d88223055a0caa017c00b220e06e2016c03d136100a6068800100fa041a012c0b7005205fa00cc10901a1001600293f70032002c017817502f200b46cc402184aa034200cc01100fa00b449e806f006500460128367005e00640108031041e0094005805f06ba0042018c0210062006400280792536002c017817502f2009401b80431716104401a857704ca012c6cc40378042002c017817502f2001401b8b8b008704ac6cc40378042002c017817b02f2374c002929b00f200c404e80350356008400c803702a60214159802100321bec005802f02ea05e401280050e363664174837e806f001494d80790062027401a8021001600bc0ba817902fa056c1b480cd1b3100d630081b2806709940174031806600ba00cc02f0066002c017817502f200940028031036e0062019c185012e0992018c0d10002024c07983671b0d00be016800500160084018802f0ada03da017c02f000a002c02f80f70aea00cc0218035077e034c1fa927b0f8220d4234807d0e3e04c45c58103019200dc093812100b61ccc720403787ea034c93d87bd120e13d201acddd02e238d2019d265000900c60108005001603dc107805f02a24994021402f800a03ac0128367000a002c71c817127ee3782008c06f001600440df402d804a0d9a010d3f70009004600580110302033a00cc0d1057244740788021000a01e406e940d225e02ec040832b0126000438882ff00320452010c00500164fdc0104005800a00963a980d0800b002c077802509ee00941b38111038a137c21d8004804b03441b3800b005a125c0178025062e1c5c0058367005a0b2425182b50ade159420a807702ad00be2838000805b002c1b381c5022215ec05a809102ba00b4306806f01c2055c1ab82c9005e009401880732106020c13c81050066087c059403188d601da017c00b06ce0714088857b016a024403781570ca601da012c093004900b603e82b4804b03cc02b4021804a31a2003c00b1b0a0b2469240018002074c1b083570212002c15c911b041a1d4c195832f005e001c4c6802d0592124c897908302ce008427481a5026e17144dd89ab006202f44f98feb139100c63708680805b042400389bb005e0424003800b03a60d844c0911b00020ae4106832b014a0cbc4c680310a9a441c45f87a7005a02f482f93a913f900b688388bf0f4e230443786ff005900c66f580ab1355001e017800103a60d84084800b2236062c6e88031000e04ac07b80b1067100c688d810903a60d840008dd10316002c02481ce805f0ae4106832b0002074c1b083570212446c017818b00620f6c19c40318ea6446c15c810903a60d84000820d06560d5c017818b041e002c0e582da805f01f40a7832f1302029408991050cc6230c45f87a7005e1ab407f86ff0e0a02f44f989d9140a1d6482f83e10c06058c4fe402f8226029488288bf0f4e2304437898d065e00b64d589b7008e1b84674905f01ea03e44d84021821a06b44dd400183a60d84084911b041a1d4c010852b0a8a005c000807d005a194c2359397256604b47ce802f006a23b47ad81a90062097c4fc403582de097c09f40318016070c05b86b8805f194c23592b3005e042c9cb837d200a013c28f80af0d22037a017c46b00fa002c4c6898101fe26ec88388c110de26dc01784e924ca059a017c6e1011900b61ab802d01ea008c32b802e80472c6428f851d004500be6868030805b002c0168037006a00ba01bcb19161a2cb4057908715f100d632d9107117e1e9c01880bf262500c601a80c30a520312016c98d130226ec88388bf0f4e0e5c0368095127600da000c02102aa04f4000929b0ac204c402a4001829e04f40008165023a059a000c20d0ea606841f480210882053c096813d0306055400b85450846074c00582b90ab2076401880e706560004016831b033a2ae41798059047a2e3c02682e71b09013607a8d3f1a5a1c840a2402d866237644368aef08c22134412824d014e2d7404d8d8c8003008400b814f0ea606c41068559025a06840ec844103a6002c37b8001095a302c01d40018ea606c437b807f1b0a23ec09e83310fc605540a7842306c20ae4106821b06360e34179812511ba07740c68101033605cc26485d30b3e0174016804d02460b4c060800104ba36d202ec7e30a1a22f41df8de880630b2c005402180e204f401881c50a0a0424038813d006207140aa820d0ea6060c88d82b903a60d840d0805d004204bc17a82f1041e053c005819b02e6) (ReplayFast.packedGroup 5 0x11000e000400580050006005c004855f0aba155c0079103223a024c07992930025002600280170006001c004800d02be003c3a9911d06ce00040a3800b002a174c8b58d20802b000400581411521003e000800b01aa003c108916b0027213c08f400d801200340034009800a007c003c001000a001c2b08009002a44740104009800a005c00385610abe00940988b8b24ca00a49fb8009253601e40018001003206ac0c58155036a05f438d801b01aa004a00dc2b1223a0cac168802705fd00260028003109d001e002801700060004005884f000e0354007821122d6047a003c005002e0004004916b02fe1d4c00280170006213c000800922d6084404982d1000e0b6488e92930212002c065807d0ab234b40c581870346111c222802301ce34845a2872103ce03b40a2816100560c9400d4009a23a042415c87530016001400b8003109e032c00081c7005a007403e85590aba035c19884c9031603b4211815508c201ec4268069005e4cfc05183b1268a0b6416881af0292001c47d8ae306ea21b41de8008805f0ae43a98183031206540cb816d042e2ed446d82fe805b002c00280170006213c06d40258002041a010c001001605040e0401f8e2215842ad80448003000495280d0803b002c00280171b3e0092000c01d0002034200ec01d000a158400e80050ab61c44022401d803a007c2838376803f034400b8753003a0094005401d80421c44037815f003a0ac41a28313000a15742ac86ef031600b400f884f1f5a0bfc962827913c20aec050402d86d2213c7d6401f87b21bec0cf8679003e08dc141803e803f02e401d401d81a2083415c805302be01bc107871100160bec02483c100d6019408d8133018e050c65282ff06ae001406580070a5615740c58423005a007c00e80d903aa008c202807500c21bb407e865726de0394124808f0b8a230c6e68d21168a21c40f3867f029a00e2016c0490e22034415c82fb02660bfc0af86ed06360d3c07e8c0b03a2064a014ca9d026d006e3a9801105924fdc065814d1a6d0046023802901a20044000815f029e00cc0b2812902d500460168031152603443a9876d0052006c109802f135e3f5c4d481830021006e01680291302006c0dd89af135a002c0188051117e3fa49b489a8806700c4016876d0052004200dc03100160d7c33189770c7a00b454980d10eda00a40ac91092336230c4c6885d136e1b744198be1065e146407a801b006600462a68010806700a40a5875302aa401495a83e3032226c406b818e805b26bc0688029012e00044bb8031001614dc01780d1117e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28931 : (runProg 6 (evenMask 217) (s28931,get4 s28931 0) p28931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h74 h78 h79 h91 h96 h106 h109 h112
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s28931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z4893 u78 78),Z1023,Z1023⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z7197,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3789,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,(R Z5053 u79 79),Z1178,Z1178⟩,⟨(R u112 Z2076 112),Z6486,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2881 u64 64),Z7462,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4175,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u91 Z1392 91),(R (R Z5604 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,(R Z6706 u64 64),Z2276,Z2276⟩,⟨(R u57 Z3001 57),(R Z7726 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z724,(R (R (R Z4771 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨Z1735,Z5815,Z1735,Z1735⟩,⟨(R u112 Z2506 112),Z6904,(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3256⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z4934 u79 79),Z1088,Z1088⟩,⟨Z1976,Z6314,Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z7249,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z277 u66 66),Z3854,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1229 u96 96),(R Z5200 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2176 106),Z6546,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2906,Z7479,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4456 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R (R Z5641 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2368,Z6781,Z2368,Z2368⟩,⟨Z3072,Z7759,Z3072,Z3072⟩⟩,⟨⟨Z864,(R Z4822 u78 78),Z864,Z864⟩,⟨Z1803,Z5954,Z1803,Z1803⟩,⟨Z2607,Z6936,Z2607,Z2607⟩,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1118,Z1118⟩,⟨Z2014,Z6354,Z2014,Z2014⟩,⟨(R u117 Z2780 117),Z7290,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3883,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5327 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z6610,Z2217,Z2217⟩,⟨(R u121 Z2933 121),Z7568,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 Z603 13),Z4600,(R u13 Z603 13),(R u13 Z603 13)⟩,⟨Z1519,(R Z5681 u109 109),Z1519,Z1519⟩,⟨(R Z2425 u48 48),Z6819,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3103,(R Z7814 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z916 u66 66),(R (R Z4841 u78 78) u109 109),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u4 Z1837 4),Z6016,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6976,Z2661,Z2661⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3730,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R (R Z5021 u79 79) u109 109),Z1151,Z1151⟩,⟨(R Z2051 u48 48),Z6422,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u53 Z2820 53),Z7439,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4068 u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1370 91),(R (R Z5519 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,⟨(R u57 Z2950 57),Z7649,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u13 Z708 13),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R u91 Z1590 91),Z5724,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2490 112),Z6856,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3199⟩,⟨⟨(R u4 Z982 4),(R Z4870 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z6078,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2700,Z7028,Z2700,Z2700⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1053 117),(R Z4898 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,Z6218,Z1962,Z1962⟩,⟨(R u53 Z2735 53),(R Z7201 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3801,Z248,Z248⟩,⟨Z1183,(R Z5065 u109 109),Z1183,Z1183⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6506,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2893,Z7466,Z2893,Z2893⟩⟩,⟨⟨Z493,Z4220,Z493,Z493⟩,⟨(R Z1418 u27 27),(R (R Z5622 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6716,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 Z3013 57),Z7742,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z780 u48 48),(R Z4780 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u106 Z1746 106),(R Z5835 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6908,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3260⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3639,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1100,(R Z4968 u79 79),Z1100,Z1100⟩,⟨Z1986,Z6324,Z1986,Z1986⟩,⟨(R u117 Z2752 117),Z7262,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨(R Z1233 u96 96),(R (R Z5238 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6560,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z2910,Z7483,Z2910,Z2910⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4468 u32 32) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1496 u77 77),(R (R Z5645 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u106 Z2391 106),Z6786,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3085,Z7764,Z3085,Z3085⟩⟩,⟨⟨Z887,(R (R (R Z4826 u32 32) u78 78) u96 96),Z887,Z887⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3689,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1122,(R Z4991 u79 79),Z1122,Z1122⟩,⟨Z2022,Z6378,Z2022,Z2022⟩,⟨(R u117 Z2784 117),Z7404,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3973 u78 78) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,(R (R Z5349 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2222,(R Z6626 u64 64),Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z7629 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u13 Z654 13),Z4616,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨Z1535,Z5693,Z1535,Z1535⟩,⟨(R u112 Z2435 112),(R Z6828 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7835,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4846 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),(R Z6028 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z6991 u64 64),Z2668,Z2668⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3738,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R Z5027 u79 79),Z1158,Z1158⟩,⟨(R Z2056 u48 48),Z6438,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2834 117),(R Z7443 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4088 u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1375 91),(R Z5551 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z6674,Z2242,Z2242⟩,⟨(R u121 Z2973 121),(R Z7666 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z712,(R (R (R Z4743 u78 78) u79 79) u109 109),Z712,Z712⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5730 u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 Z2494 112),Z6870,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3207⟩,⟨⟨(R u4 Z989 4),(R Z4874 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z6090,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2705,Z7034,Z2705,Z2705⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3587,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),(R Z4903 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z6230 u64 64),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z7229,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z253,Z3823,Z253,Z253⟩,⟨(R Z1207 u32 32),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z6522,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z7471,Z2898,Z2898⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4372 u32 32) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1423 91),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u13 Z2299 13),(R Z6730 u64 64),(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7747 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4793 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R Z1761 u66 66),Z5855,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2576,Z6912,Z2576,Z2576⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z1105,(R Z4977 u79 79),Z1105,Z1105⟩,⟨Z2003,Z6334,Z2003,Z2003⟩,⟨(R u53 Z2756 53),(R Z7271 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z304,Z3874,Z304,Z304⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5243 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2194,(R Z6568 u64 64),Z2194,Z2194⟩,⟨(R u57 Z2920 57),(R Z7487 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z4492,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1505,(R Z5655 u109 109),Z1505,Z1505⟩,⟨Z2414,Z6790,Z2414,Z2414⟩,⟨Z3095,(R Z7768 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z899,(R (R (R Z4832 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R u4 Z1822 4),Z5990,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6944,Z2639,Z2639⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3694,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,(R Z4999 u79 79),Z1126,Z1126⟩,⟨Z2026,Z6392,Z2026,Z2026⟩,⟨(R u117 Z2788 117),Z7424,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4008 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u74 Z1326 74),Z5416,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2228,Z6638,Z2228,Z2228⟩,⟨(R u121 Z2941 121),Z7640,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u13 Z661 13),(R Z4648 u109 109),(R u13 Z661 13),(R u13 Z661 13)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5697,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2482 112),(R Z6838 u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7839 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4851 u78 78) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),Z6044,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,Z7006,Z2679,Z2679⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3757,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1163,(R (R Z5034 u79 79) u109 109),Z1163,Z1163⟩,⟨(R u112 Z2064 112),Z6450,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2844 117),Z7450,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,(R Z4112 u79 79),Z387,Z387⟩,⟨(R u91 Z1384 91),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2266 u42 42),(R Z6686 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2977 121),Z7682,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u13 Z716 13),(R (R Z4748 u78 78) u79 79),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R u1 Z1674 1),Z5740,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u112 Z2498 112),Z6875,(R u112 Z2498 112),(R u112 Z2498 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z1004 68),(R (R Z4879 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,(R Z6100 u64 64),Z1935,Z1935⟩,⟨Z2710,Z7189,Z2710,Z2710⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1972,Z6302,Z1972,Z1972⟩,⟨(R u117 Z2743 117),Z7244,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z264,Z3829,Z264,Z264⟩,⟨Z1215,Z5135,Z1215,Z1215⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6532 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z2902,Z7475,Z2902,Z2902⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1435,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1435,Z1435⟩,⟨Z2348,Z6761,Z2348,Z2348⟩,⟨(R u121 Z3039 121),Z7755,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4814 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5864,Z1788,Z1788⟩,⟨Z2598,(R Z6916 u64 64),Z2598,Z2598⟩,Z3301⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3672,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1113,Z1113⟩,⟨Z2009,Z6342,Z2009,Z2009⟩,⟨(R u53 Z2760 53),Z7284,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z323,Z3878,Z323,Z323⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5250 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,Z6590,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z7502,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4520,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,Z5660,Z1509,Z1509⟩,⟨Z2418,Z6802,Z2418,Z2418⟩,⟨Z3099,Z7803,Z3099,Z3099⟩⟩,⟨⟨(R Z911 u66 66),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6966,Z2649,Z2649⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1130,(R (R Z5004 u79 79) u109 109),Z1130,Z1130⟩,⟨Z2030,Z6406,Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z7431,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4032 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u74 Z1331 74),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2234,(R Z6652 u64 64),Z2234,Z2234⟩,⟨(R u121 Z2945 121),Z7645,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z668,Z4683,Z668,Z668⟩,⟨Z1567,Z5707,Z1567,Z1567⟩,⟨(R u112 Z2486 112),Z6845,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R Z3180 u64 64),(R Z7847 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4856 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1865,Z6058,Z1865,Z1865⟩,⟨Z2694,(R Z7021 u64 64),Z2694,Z2694⟩,Z3441⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),Z3778,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1172,(R Z5044 u79 79),Z1172,Z1172⟩,⟨(R u112 Z2070 112),Z6470,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2848 117),Z7458,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4140 u32 32) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u91 Z1388 91),(R (R Z5597 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2271 106),Z6694,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2981 121),(R Z7696 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u13 Z720 13),(R Z4756 u78 78),(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R u65 Z1700 65),(R Z5795 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2502 112),(R Z6880 u64 64),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3243⟩,⟨⟨(R u68 Z1012 68),(R Z4889 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,Z6182,Z1945,Z1945⟩,⟨Z2716,Z7193,Z2716,Z2716⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u53 Z1027 53),(R Z4894 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z7198,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3791,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,(R Z5055 u79 79),Z1179,Z1179⟩,⟨Z2079,(R Z6490 u64 64),Z2079,Z2079⟩,⟨Z2882,Z7463,Z2882,Z2882⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4187,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u91 Z1393 91),(R (R Z5606 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2278,(R Z6708 u64 64),Z2278,Z2278⟩,⟨(R u57 Z3002 57),Z7727,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z730,(R Z4773 u78 78),Z730,Z730⟩,⟨(R Z1736 u42 42),Z5816,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6905,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1090,Z1090⟩,⟨Z1977,Z6316,Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z7254,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3858,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R Z1230 u96 96),(R (R Z5222 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6550,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z2907,Z7480,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4457 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1474,(R (R Z5642 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6782,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R Z3073 u64 64),Z7760,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z877,(R Z4823 u78 78),Z877,Z877⟩,⟨Z1808,Z5962,Z1808,Z1808⟩,⟨Z2608,Z6937,Z2608,Z2608⟩,Z3319⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3683,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1119,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1119,Z1119⟩,⟨Z2016,Z6358,Z2016,Z2016⟩,⟨(R u117 Z2781 117),(R Z7291 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3884,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1288,(R (R Z5341 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2219,Z6614,Z2219,Z2219⟩,⟨(R u121 Z2934 121),(R Z7577 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u13 Z609 13),Z4604,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨Z1520,(R Z5683 u109 109),Z1520,Z1520⟩,⟨(R Z2426 u48 48),Z6823,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3104,Z7819,Z3104,Z3104⟩⟩,⟨⟨Z917,(R Z4843 u78 78),Z917,Z917⟩,⟨(R u4 Z1838 4),Z6018,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,Z6979,Z2665,Z2665⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R Z5023 u79 79),Z1153,Z1153⟩,⟨(R Z2052 u48 48),Z6426,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2821 53),Z7440,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1372 91),(R (R Z5520 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2239,Z6666,Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z7650,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u13 Z709 13),(R (R Z4739 u78 78) u79 79),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨(R u91 Z1592 91),(R Z5726 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2491 112),(R Z6862 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3200⟩,⟨⟨(R u4 Z984 4),(R Z4871 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z6082,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2701,(R Z7030 u64 64),Z2701,Z2701⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),(R Z4899 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6222,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z7212,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3803,Z249,Z249⟩,⟨Z1186,(R (R Z5075 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6510,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2894,Z7468,Z2894,Z2894⟩⟩,⟨⟨(R Z514 u27 27),(R Z4224 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5623 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2282 106),Z6721,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3026 121),Z7743,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R Z4782 u78 78),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u106 Z1749 106),(R Z5836 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6909,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3261⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z4970 u79 79),Z1101,Z1101⟩,⟨Z1995,Z6326,Z1995,Z1995⟩,⟨Z2753,Z7263,Z2753,Z2753⟩⟩,⟨⟨Z301,Z3866,Z301,Z301⟩,⟨(R Z1234 u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6562,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z2911,Z7484,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z577 68),Z4472,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1498 u77 77),(R (R Z5647 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨Z3087,(R Z7765 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z890,(R (R (R Z4827 u32 32) u78 78) u96 96),Z890,Z890⟩,⟨Z1816,Z5978,Z1816,Z1816⟩,⟨Z2623,Z6941,Z2623,Z2623⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3690,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1123,(R Z4993 u79 79),Z1123,Z1123⟩,⟨Z2023,Z6382,Z2023,Z2023⟩,⟨(R u117 Z2785 117),Z7407,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3984 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u74 Z1317 74),(R (R Z5350 u32 32) u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2223,(R Z6628 u64 64),Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z7633,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 Z655 13),(R Z4628 u109 109),(R u13 Z655 13),(R u13 Z655 13)⟩,⟨Z1544,Z5694,Z1544,Z1544⟩,⟨Z2444,Z6829,Z2444,Z2444⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7836 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4847 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1854 68),Z6034,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z6997,Z2671,Z2671⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3739,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R Z5028 u79 79),Z1160,Z1160⟩,⟨(R u112 Z2058 112),Z6442,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u117 Z2835 117),Z7444,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4092 u79 79) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1376 91),(R Z5560 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6678,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z2974 121),(R Z7672 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z713,(R (R Z4745 u78 78) u79 79),Z713,Z713⟩,⟨Z1659,(R Z5731 u109 109),Z1659,Z1659⟩,⟨(R u112 Z2495 112),Z6871,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3209⟩,⟨⟨(R u4 Z990 4),(R Z4875 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6092,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2706,(R Z7035 u64 64),Z2706,Z2706⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,(R Z6232 u64 64),Z1969,Z1969⟩,⟨(R u117 Z2740 117),Z7235,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z254,Z3826,Z254,Z254⟩,⟨(R Z1208 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2163 106),Z6524,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2899,Z7472,Z2899,Z2899⟩⟩,⟨⟨Z523,(R (R Z4424 u32 32) u96 96),Z523,Z523⟩,⟨(R u91 Z1424 91),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2306,Z6749,Z2306,Z2306⟩,⟨(R u121 Z3036 121),Z7750,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4794 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨Z2581,Z6913,Z2581,Z2581⟩,Z3295⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1107,(R Z4978 u79 79),Z1107,Z1107⟩,⟨Z2004,Z6336,Z2004,Z2004⟩,⟨(R u53 Z2757 53),Z7275,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z306,Z3875,Z306,Z306⟩,⟨(R u121 Z1268 121),(R (R Z5244 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6577,Z2196,Z2196⟩,⟨(R u57 Z2921 57),(R Z7488 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z4496,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1506,Z5657,Z1506,Z1506⟩,⟨Z2415,Z6791,Z2415,Z2415⟩,⟨Z3096,(R Z7786 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z901,(R (R (R Z4833 u32 32) u78 78) u96 96),Z901,Z901⟩,⟨(R u4 Z1825 4),Z5992,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,(R Z6945 u64 64),Z2645,Z2645⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3696,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R Z5000 u79 79),Z1127,Z1127⟩,⟨Z2027,Z6394,Z2027,Z2027⟩,⟨(R u117 Z2789 117),Z7425,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4016 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u74 Z1328 74),(R (R Z5509 u32 32) u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2230,Z6642,Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R Z7642 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u13 Z662 13),Z4676,(R u13 Z662 13),(R u13 Z662 13)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5698,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2483 112),Z6840,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7841 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4853 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),Z6046,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2690,(R Z7008 u64 64),Z2690,Z2690⟩,Z3427⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1165,(R (R Z5035 u79 79) u109 109),Z1165,Z1165⟩,⟨(R u112 Z2065 112),Z6454,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2845 117),Z7451,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z4116 u79 79),(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨(R u91 Z1385 91),(R (R Z5592 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2267 u48 48),(R Z6688 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7684 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u13 Z717 13),(R (R Z4749 u78 78) u79 79),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨(R u65 Z1689 65),Z5751,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2499 112),(R Z6877 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z1006 68),(R (R Z4880 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6174,Z1937,Z1937⟩,⟨Z2713,Z7190,Z2713,Z2713⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z4928 u79 79),Z1076,Z1076⟩,⟨Z1973,Z6306,Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z7245,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,Z3830,Z270,Z270⟩,⟨Z1218,Z5137,Z1218,Z1218⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6534,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2903,Z7476,Z2903,Z2903⟩⟩,⟨⟨Z546,(R (R Z4451 u32 32) u96 96),Z546,Z546⟩,⟨Z1436,(R (R Z5638 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2356,(R Z6763 u64 64),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7756,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4815 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5866,Z1789,Z1789⟩,⟨Z2599,Z6933,Z2599,Z2599⟩,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1114,Z1114⟩,⟨Z2010,(R Z6346 u64 64),Z2010,Z2010⟩,⟨(R u53 Z2761 53),(R Z7286 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3880,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5286 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,(R Z6600 u64 64),Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z7510,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4524 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1510,Z5661,Z1510,Z1510⟩,⟨Z2419,Z6803,Z2419,Z2419⟩,⟨Z3100,Z7806,Z3100,Z3100⟩⟩,⟨⟨(R Z913 u66 66),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1833 4),Z6006,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z6970 u64 64),Z2658,Z2658⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1132,(R Z5009 u79 79),Z1132,Z1132⟩,⟨Z2031,Z6410,Z2031,Z2031⟩,⟨(R u53 Z2810 53),Z7432,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4035 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u74 Z1334 74),(R (R Z5515 u32 32) u96 96),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2235,Z6654,Z2235,Z2235⟩,⟨Z2946,Z7646,Z2946,Z2946⟩⟩,⟨⟨Z672,Z4696,Z672,Z672⟩,⟨Z1568,Z5719,Z1568,Z1568⟩,⟨(R u112 Z2487 112),Z6846,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R Z3181 u64 64),(R Z7851 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4857 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨Z2696,Z7023,Z2696,Z2696⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3780,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R Z5045 u79 79),Z1174,Z1174⟩,⟨(R u112 Z2071 112),Z6474,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2859,Z7459,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4143,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1389 91),(R (R Z5599 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2272 106),(R Z6698 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7719,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u13 Z721 13),(R Z4763 u78 78),(R u13 Z721 13),(R u13 Z721 13)⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨(R u112 Z2503 112),(R Z6883 u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3244⟩,⟨⟨(R u68 Z1013 68),(R Z4890 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,Z6186,Z1947,Z1947⟩,⟨Z2717,Z7194,Z2717,Z2717⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1032 53),(R Z4895 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z6210,Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z7199,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3794,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1181,(R Z5056 u79 79),Z1181,Z1181⟩,⟨Z2083,(R Z6492 u64 64),Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z7464,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z4201 u32 32) u96 96),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1394,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1394,Z1394⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6710 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 Z3010 57),(R Z7729 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,(R Z4778 u78 78),Z758,Z758⟩,⟨(R Z1738 u42 42),(R Z5823 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6906,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z4948 u79 79),Z1093,Z1093⟩,⟨Z1982,Z6318,Z1982,Z1982⟩,⟨(R u117 Z2750 117),(R Z7256 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3859,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1231,(R (R Z5235 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6554,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z2908,Z7481,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4459 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1475,(R (R Z5643 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6783,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3074 u64 64),(R Z7762 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z882,(R Z4824 u78 78),Z882,Z882⟩,⟨Z1813,Z5970,Z1813,Z1813⟩,⟨Z2610,Z6938,Z2610,Z2610⟩,Z3327⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1120,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1120,Z1120⟩,⟨Z2018,Z6362,Z2018,Z2018⟩,⟨(R u117 Z2782 117),(R Z7292 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1290,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1290,Z1290⟩,⟨Z2220,Z6618,Z2220,Z2220⟩,⟨(R u121 Z2935 121),(R Z7596 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u13 Z615 13),Z4608,(R u13 Z615 13),(R u13 Z615 13)⟩,⟨Z1531,(R Z5684 u109 109),Z1531,Z1531⟩,⟨(R u112 Z2432 112),Z6825,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3105,(R Z7822 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z938 u27 27),(R Z4844 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z6022,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z6981 u64 64),Z2666,Z2666⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3733,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,(R Z5025 u79 79),Z1155,Z1155⟩,⟨(R Z2054 u48 48),Z6430,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u53 Z2822 53),Z7441,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1373 91),Z5521,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2240,(R Z6670 u64 64),Z2240,Z2240⟩,⟨(R u57 Z2953 57),(R Z7651 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,(R (R Z4740 u78 78) u79 79),Z710,Z710⟩,⟨Z1594,(R Z5727 u109 109),Z1594,Z1594⟩,⟨(R u112 Z2492 112),Z6865,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3205⟩,⟨⟨(R u4 Z986 4),(R Z4872 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6086,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2703,Z7031,Z2703,Z2703⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R Z4901 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z6224,Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z7224,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3806,Z250,Z250⟩,⟨(R Z1203 u32 32),(R (R Z5102 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6514,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2896,Z7469,Z2896,Z2896⟩⟩,⟨⟨Z515,(R (R Z4264 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1420 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2284 106),Z6725,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3027 121),Z7744,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u106 Z1752 106),(R Z5837 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6910,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3263⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R Z4973 u79 79),Z1103,Z1103⟩,⟨Z1998,Z6328,Z1998,Z1998⟩,⟨(R u53 Z2754 53),(R Z7264 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨Z1235,(R (R Z5241 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u106 Z2183 106),Z6564,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2914 57),(R Z7485 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4480,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1499 u77 77),(R (R Z5651 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2412,Z6788,Z2412,Z2412⟩,⟨Z3091,Z7766,Z3091,Z3091⟩⟩,⟨⟨Z895,(R (R (R Z4829 u32 32) u78 78) u96 96),Z895,Z895⟩,⟨Z1817,Z5982,Z1817,Z1817⟩,⟨Z2634,Z6942,Z2634,Z2634⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3691,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1124,(R (R Z4994 u79 79) u109 109),Z1124,Z1124⟩,⟨Z2024,Z6386,Z2024,Z2024⟩,⟨(R u117 Z2786 117),Z7419,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u74 Z1320 74),(R (R Z5351 u32 32) u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z7637,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u13 Z656 13),(R Z4632 u109 109),(R u13 Z656 13),(R u13 Z656 13)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5695,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6835,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7837,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4848 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),Z6036,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,Z6999,Z2675,Z2675⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3754,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,(R (R Z5030 u79 79) u109 109),Z1161,Z1161⟩,⟨Z2059,(R Z6446 u64 64),Z2059,Z2059⟩,⟨(R u117 Z2836 117),Z7446,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4100 u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1377 91),(R Z5564 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6680,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7677 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z714,(R (R Z4746 u78 78) u79 79),Z714,Z714⟩,⟨(R u1 Z1663 1),Z5738,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2496 112),(R Z6873 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3211⟩,⟨⟨(R u68 Z999 68),(R (R Z4877 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),Z6094,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2707,(R Z7036 u64 64),Z2707,Z2707⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),(R Z4917 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1970,Z6294,Z1970,Z1970⟩,⟨(R u117 Z2741 117),(R Z7237 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z257,Z3827,Z257,Z257⟩,⟨Z1209,(R (R Z5125 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u106 Z2164 106),Z6526,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2900,(R Z7473 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4436 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1429 91),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u13 Z2310 13),Z6755,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R u121 Z3037 121),Z7751,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z811,(R Z4795 u78 78),Z811,Z811⟩,⟨Z1782,Z5860,Z1782,Z1782⟩,⟨Z2582,Z6914,Z2582,Z2582⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1108,Z1108⟩,⟨Z2007,Z6338,Z2007,Z2007⟩,⟨(R u53 Z2758 53),Z7280,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨(R u121 Z1270 121),(R (R Z5245 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6582,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z7499,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z4499,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1507,Z5658,Z1507,Z1507⟩,⟨Z2416,(R Z6792 u64 64),Z2416,Z2416⟩,⟨Z3097,Z7797,Z3097,Z3097⟩⟩,⟨⟨Z903,(R (R (R Z4834 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨(R u4 Z1827 4),Z5994,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z6954,Z2647,Z2647⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,(R Z5001 u79 79),Z1128,Z1128⟩,⟨Z2028,(R Z6398 u64 64),Z2028,Z2028⟩,⟨(R u53 Z2807 53),Z7428,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4027 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,(R (R Z5510 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2232,Z6646,Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z7643,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,Z4679,Z666,Z666⟩,⟨(R (R Z1552 u78 78) u96 96),Z5699,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2484 112),Z6842,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3158,(R Z7842 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z966,(R Z4854 u78 78),Z966,Z966⟩,⟨(R u68 Z1863 68),Z6050,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2692,(R Z7015 u64 64),Z2692,Z2692⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R Z5042 u79 79),Z1167,Z1167⟩,⟨Z2066,Z6456,Z2066,Z2066⟩,⟨(R u117 Z2846 117),(R Z7452 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4117 u79 79),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u91 Z1386 91),(R (R Z5593 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6690,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2979 121),(R Z7686 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u13 Z718 13),(R (R Z4750 u78 78) u79 79),(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R u65 Z1692 65),(R Z5793 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2500 112),Z6878,(R u112 Z2500 112),(R u112 Z2500 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z1008 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z6176,Z1939,Z1939⟩,⟨Z2714,Z7191,Z2714,Z2714⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R (R Z4929 u79 79) u109 109),Z1081,Z1081⟩,⟨Z1974,Z6310,Z1974,Z1974⟩,⟨(R u117 Z2745 117),(R Z7247 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3831,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1221,(R Z5167 u109 109),Z1221,Z1221⟩,⟨(R u106 Z2173 106),Z6538,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2904,Z7477,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4452 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1446 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2357,Z6779,Z2357,Z2357⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7757,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4818 u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5869,Z1790,Z1790⟩,⟨Z2601,Z6934,Z2601,Z2601⟩,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1116,Z1116⟩,⟨Z2012,(R Z6348 u64 64),Z2012,Z2012⟩,⟨(R u53 Z2762 53),Z7287,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3881,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5289 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,Z6602,Z2212,Z2212⟩,⟨(R u121 Z2931 121),(R Z7511 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u13 Z600 13),Z4548,(R u13 Z600 13),(R u13 Z600 13)⟩,⟨Z1517,Z5675,Z1517,Z1517⟩,⟨Z2420,(R Z6805 u64 64),Z2420,Z2420⟩,⟨Z3101,(R Z7807 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R Z914 u66 66),(R Z4838 u78 78),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1834 4),Z6010,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,Z6971,Z2659,Z2659⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5010 u79 79),Z1135,Z1135⟩,⟨Z2033,Z6412,Z2033,Z2033⟩,⟨(R u53 Z2817 53),(R Z7433 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4039 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R (R Z5516 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2236,Z6658,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z7647,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u13 Z706 13),Z4704,(R u13 Z706 13),(R u13 Z706 13)⟩,⟨Z1569,Z5722,Z1569,Z1569⟩,⟨(R u112 Z2488 112),(R Z6847 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3182 u64 64),(R Z7852 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4858 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2697,Z7024,Z2697,Z2697⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3784,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1175,(R Z5048 u79 79),Z1175,Z1175⟩,⟨Z2072,Z6478,Z2072,Z2072⟩,⟨Z2878,(R Z7460 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4167,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1390 91),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2274 112),(R Z6700 u64 64),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z2999,(R Z7722 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4764 u78 78),Z722,Z722⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,⟨(R u112 Z2504 112),Z6902,(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3246⟩,⟨⟨(R u68 Z1015 68),(R Z4891 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z6190,Z1948,Z1948⟩,⟨Z2718,Z7195,Z2718,Z2718⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),(R Z4896 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z6214,Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z7200,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3799,Z228,Z228⟩,⟨Z1182,(R (R Z5060 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,Z7465,Z2890,Z2890⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R Z4204 u32 32) u96 96),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5620 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6712 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 Z3011 57),(R Z7731 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4779 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u106 Z1743 106),(R Z5826 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6907,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1098,Z1098⟩,⟨Z1984,Z6322,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z7261,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3860,Z281,Z281⟩,⟨(R Z1232 u96 96),(R (R Z5236 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6558,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z2909,(R Z7482 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4464 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,(R (R Z5644 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u112 Z2388 112),Z6784,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3084,Z7763,Z3084,Z3084⟩⟩,⟨⟨Z885,(R Z4825 u78 78),Z885,Z885⟩,⟨Z1814,Z5972,Z1814,Z1814⟩,⟨Z2611,Z6939,Z2611,Z2611⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3686,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1121,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1121,Z1121⟩,⟨Z2021,Z6374,Z2021,Z2021⟩,⟨(R u117 Z2783 117),Z7403,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,(R (R Z5346 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2221,Z6622,Z2221,Z2221⟩,⟨(R u121 Z2936 121),(R Z7622 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4612,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1533,(R Z5686 u109 109),Z1533,Z1533⟩,⟨(R u112 Z2433 112),Z6826,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7831 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z940,(R Z4845 u78 78),Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z6026 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6989,Z2667,Z2667⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3735,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,(R Z5026 u79 79),Z1156,Z1156⟩,⟨(R Z2055 u48 48),Z6434,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2833 117),Z7442,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4080 u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1374 91),(R Z5534 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2241,(R Z6672 u64 64),Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z7664,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z711,(R (R Z4742 u78 78) u79 79),Z711,Z711⟩,⟨(R u91 Z1597 91),(R Z5729 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2493 112),Z6866,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3206⟩,⟨⟨(R u4 Z987 4),(R Z4873 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z6088,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,(R Z7033 u64 64),Z2704,Z2704⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R Z4902 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z6226,Z1966,Z1966⟩,⟨(R u117 Z2738 117),Z7228,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3808,Z251,Z251⟩,⟨Z1205,(R (R Z5118 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6518,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z7470,Z2897,Z2897⟩⟩,⟨⟨(R Z517 u27 27),(R Z4284 u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1422 91),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2287 112),Z6728,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3028 121),Z7745,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4787 u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u106 Z1755 106),Z5854,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,Z3291⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3645,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R Z4975 u79 79),Z1104,Z1104⟩,⟨Z2001,Z6330,Z2001,Z2001⟩,⟨(R u53 Z2755 53),Z7269,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z303,Z3873,Z303,Z303⟩,⟨(R u57 Z1242 57),(R (R Z5242 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z6566 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z7486,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4491,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R (R Z5652 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2413,Z6789,Z2413,Z2413⟩,⟨Z3093,(R Z7767 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z897,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z897,Z897⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨Z2635,Z6943,Z2635,Z2635⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,(R Z4998 u79 79),Z1125,Z1125⟩,⟨Z2025,Z6390,Z2025,Z2025⟩,⟨(R u117 Z2787 117),Z7423,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4004 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u74 Z1322 74),(R Z5394 u109 109),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2226,Z6634,Z2226,Z2226⟩,⟨(R u121 Z2940 121),Z7639,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u13 Z660 13),(R Z4644 u109 109),(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R Z1548 u96 96),Z5696,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2481 112),Z6836,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7838,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4850 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),Z6042,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R Z7000 u64 64),Z2677,Z2677⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3756,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,(R (R Z5032 u79 79) u109 109),Z1162,Z1162⟩,⟨(R u112 Z2061 112),(R Z6448 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2843 117),Z7449,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,(R Z4104 u79 79),Z384,Z384⟩,⟨(R u91 Z1381 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6682,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 Z2976 121),(R Z7681 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z715,(R (R Z4747 u78 78) u79 79),Z715,Z715⟩,⟨(R u1 Z1672 1),Z5739,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2497 112),Z6874,(R u112 Z2497 112),(R u112 Z2497 112)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z1002 68),(R (R Z4878 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z6098 u64 64),Z1924,Z1924⟩,⟨Z2709,Z7188,Z2709,Z2709⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R Z4919 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1971,Z6298,Z1971,Z1971⟩,⟨(R u117 Z2742 117),Z7243,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z258,Z3828,Z258,Z258⟩,⟨Z1212,(R (R Z5126 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z6530 u64 64),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z2901,Z7474,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1430 91),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2316,Z6760,Z2316,Z2316⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7753 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5861,Z1787,Z1787⟩,⟨Z2585,Z6915,Z2585,Z2585⟩,(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1110,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1110,Z1110⟩,⟨Z2008,Z6340,Z2008,Z2008⟩,⟨(R u53 Z2759 53),(R Z7282 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z317,Z3877,Z317,Z317⟩,⟨(R u121 Z1271 121),(R (R Z5246 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2199,Z6589,Z2199,Z2199⟩,⟨(R u57 Z2927 57),(R Z7500 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4504,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1508,Z5659,Z1508,Z1508⟩,⟨Z2417,Z6798,Z2417,Z2417⟩,⟨Z3098,Z7799,Z3098,Z3098⟩⟩,⟨⟨Z908,(R (R (R Z4835 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R u4 Z1828 4),Z5998,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,(R Z6958 u64 64),Z2648,Z2648⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R Z5003 u79 79),Z1129,Z1129⟩,⟨Z2029,Z6402,Z2029,Z2029⟩,⟨(R u53 Z2808 53),Z7430,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4031 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u74 Z1330 74),(R (R Z5512 u32 32) u96 96),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2233,(R Z6650 u64 64),Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z7644,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z667,Z4680,Z667,Z667⟩,⟨Z1553,Z5705,Z1553,Z1553⟩,⟨(R u112 Z2485 112),Z6844,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3179 u64 64),Z7843,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z970,(R Z4855 u78 78),Z970,Z970⟩,⟨(R u68 Z1864 68),Z6054,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,Z7018,Z2693,Z2693⟩,Z3430⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3776,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1169,(R Z5043 u79 79),Z1169,Z1169⟩,⟨(R u112 Z2067 112),Z6466,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2847 117),Z7457,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4120 u79 79),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u91 Z1387 91),(R (R Z5596 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6692,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7687 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u13 Z719 13),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R u65 Z1698 65),(R Z5794 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2501 112),Z6879,(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3237⟩,⟨⟨(R u68 Z1010 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,Z6178,Z1942,Z1942⟩,⟨Z2715,Z7192,Z2715,Z2715⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,(R Z4932 u79 79),Z1087,Z1087⟩,⟨Z1975,Z6312,Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z7248,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3837,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1224,(R (R Z5195 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6544,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨Z2905,(R Z7478 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4455 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u13 Z1450 13),(R (R Z5640 u32 32) u96 96),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2358,Z6780,Z2358,Z2358⟩,⟨Z3052,(R Z7758 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z859,(R Z4820 u78 78),Z859,Z859⟩,⟨Z1796,Z5872,Z1796,Z1796⟩,⟨Z2602,Z6935,Z2602,Z2602⟩,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1117,Z1117⟩,⟨Z2013,Z6350,Z2013,Z2013⟩,⟨(R u53 Z2763 53),(R Z7289 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨(R u121 Z1279 121),Z5303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z6606,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z7530 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u13 Z602 13),(R Z4592 u109 109),(R u13 Z602 13),(R u13 Z602 13)⟩,⟨Z1518,Z5676,Z1518,Z1518⟩,⟨Z2421,Z6814,Z2421,Z2421⟩,⟨Z3102,Z7810,Z3102,Z3102⟩⟩,⟨⟨(R Z915 u66 66),(R Z4840 u78 78),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u4 Z1836 4),Z6014,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,Z6972,Z2660,Z2660⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R Z5011 u79 79),Z1146,Z1146⟩,⟨Z2046,Z6418,Z2046,Z2046⟩,⟨(R u53 Z2818 53),Z7434,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4052 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1368 91),(R (R Z5518 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7648,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u13 Z707 13),(R (R Z4737 u78 78) u79 79),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨Z1573,Z5723,Z1573,Z1573⟩,⟨(R u112 Z2489 112),Z6852,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3183⟩,⟨⟨(R u4 Z980 4),(R (R Z4868 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6074,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2699,(R Z7026 u64 64),Z2699,Z2699⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3787,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R Z5050 u79 79),Z1177,Z1177⟩,⟨(R u112 Z2073 112),Z6482,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2880 u64 64),Z7461,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u74 Z469 74),Z4171,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u91 Z1391 91),(R (R Z5603 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2275 112),Z6702,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3000 57),Z7723,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z723,(R Z4766 u78 78),Z723,Z723⟩,⟨(R Z1734 u42 42),Z5808,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u112 Z2505 112),Z6903,(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3247⟩,⟨⟨(R u68 Z1016 68),(R Z4892 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6194,Z1949,Z1949⟩,⟨(R u53 Z2721 53),Z7196,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28931 ok28931)
