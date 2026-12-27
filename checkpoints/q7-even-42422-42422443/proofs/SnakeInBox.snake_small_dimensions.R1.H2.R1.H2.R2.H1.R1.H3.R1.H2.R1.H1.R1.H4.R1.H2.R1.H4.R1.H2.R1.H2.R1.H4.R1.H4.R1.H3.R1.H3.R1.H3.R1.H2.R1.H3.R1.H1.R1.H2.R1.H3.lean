import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s26333 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3342697) (lf 8117504242315940200504) (lf 155659)) (node (lf 12416589993) (lf 126450682986526) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 9372080998813587701818) (lf 7047028805) (lf 7047028805)) (node (lf 1679533) (lf 6493929531958414721038) (lf 1679533) (lf 1679533))) (node (node (lf 5167489035) (lf 963865986695086126) (lf 5167489035) (lf 5167489035)) (node (lf 12148170915) (lf 94566053740588) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 1008926169741606996) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577650871) (lf 7231844334202947633172) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836387863) (lf 117656804573268) (lf 47830836387863) (lf 47830836387863)) (node (lf 833265998702641304) (lf 9298239972726016966702) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794139) (lf 9372081019704308629600) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 8117414151631694954518) (lf 3211535) (lf 3211535))) (node (node (lf 2214846481) (lf 819749693805658142) (lf 2214846481) (lf 2214846481)) (node (lf 105015911309487) (lf 8265105215404137693238) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305041) (lf 5903633720499123699724) (lf 15101305041) (lf 15101305041)) (node (lf 3195205) (lf 6936804522011184791584) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3408249) (lf 7969876249829001691198) (lf 1597587)) (node (lf 103915728511117) (lf 1135030259721961502) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214723) (lf 9371909871923351961676) (lf 5302214723) (lf 5302214723)) (node (lf 16175145137) (lf 990876589947060238) (lf 16175145137) (lf 16175145137))) (node (node (lf 783705509597364358) (lf 1026919680013271092) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 9371954890327439704108) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 1135039055815114836) (lf 14698569923) (lf 14698569923)) (node (lf 8389369917) (lf 7674674278363839266836) (lf 8389369917) (lf 8389369917))) (node (node (lf 2214797333) (lf 117655797940229) (lf 2214797333) (lf 2214797333)) (node (lf 103366643826842) (lf 8855355988668131672116) (lf 103366643826842) (lf 103366643826842)) (node (lf 68725718605909) (lf 1144052852273938552) (lf 68725718605909) (lf 68725718605909)) (node (lf 3473695) (lf 891800697484918816) (lf 3473695) (lf 3473695))) (node (node (lf 1351717) (lf 1080959575597105182) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 1035927977907241014) (lf 499769) (lf 499769)) (node (lf 13134604255219359170628) (lf 6789122472035066576908) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440975) (lf 8560145022098342395936) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 8412499018511429255212) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 9372026965513663807564) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 8117396132835138928654) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 1026920779524898870) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 8043600166933097791534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713690646) (lf 1035945570093285462) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1040497) (lf 8117540251321749930004) (lf 1040497) (lf 1040497))) (node (node (lf 120409073868947) (lf 1080987064931844192) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107757) (lf 9298167918430513791028) (lf 8389107757) (lf 8389107757)) (node (lf 139103322218715) (lf 846777893270290488) (lf 139103322218715) (lf 139103322218715)) (node (lf 3457325) (lf 972878684917268536) (lf 3457325) (lf 3457325))) (node (node (lf 56628003266595) (lf 1035927976698888222) (lf 56628003266595) (lf 56628003266595)) (node (lf 55530505183301) (lf 927843785873408058) (lf 55530505183301) (lf 55530505183301)) (node (lf 135255433986214) (lf 8560081960708442816524) (lf 135255433986214) (lf 135255433986214)) (node (lf 3424599) (lf 8117414159328276348964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253509) (lf 139646903238686) (lf 1253509) (lf 1253509)) (node (lf 132503030849705) (lf 7896044227642150830124) (lf 132503030849705) (lf 132503030849705)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 8117243013746342936596) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403111059) (lf 1035940071326973957) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1080959575597416494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1080983765390327898) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251))) (node (node (lf 6241624085) (lf 131949449314309) (lf 6241624085) (lf 6241624085)) (node (lf 4228341807) (lf 9297996782744185028662) (lf 4228341807) (lf 4228341807)) (node (lf 17114554575) (lf 6936615359831718608908) (lf 17114554575) (lf 17114554575)) (node (lf 3408183) (lf 1044956070164627548) (lf 3408183) (lf 3408183))) (node (node (lf 3288670247) (lf 981896874993221662) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768159698950) (lf 9298140900131284402234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992018976014504) (lf 8117423153333391573004) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3318163) (lf 7969849220534656024624) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 7674701321951836094524) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 139646433132574) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 9298086866831360507980) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 7305586271203111387150) (lf 7449927759) (lf 7449927759))) (node (node (lf 774698310208405636) (lf 1026916381478387758) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 963864886311043116) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 1144034160575987796) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121032793) (lf 8117288049742616723476) (lf 8121032793) (lf 8121032793))) (node (node (lf 84023517438318590189256710) (lf 126452897726548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 9372080992216517935150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374922) (lf 9298240002412830916708) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3211543) (lf 8117423158830949711894) (lf 3211543) (lf 3211543))) (node (node (lf 794657) (lf 1008900880973791262) (lf 794657) (lf 794657)) (node (lf 105015844192430) (lf 9298122883533751631926) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101206689) (lf 7674521151578461880332) (lf 15101206689) (lf 15101206689)) (node (lf 3342661) (lf 8117396142730743578656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 3219847) (lf 8117540274411494113342) (lf 172037)) (node (lf 12684992653) (lf 1144039658134208542) (lf 12684992653) (lf 12684992653)) (node (lf 6107521035) (lf 9298140910026889052236) (lf 6107521035) (lf 6107521035)) (node (lf 958563) (lf 7010483402019495477262) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 1135006071070359604) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 9298185928430976794668) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076869) (lf 1144052852273938516) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104597278908) (lf 7231970434992514236436) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 5972959257) (lf 1144031962157006934) (lf 5972959257) (lf 5972959257)) (node (lf 4094124077) (lf 927840487338524724) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 828743701940862996) (lf 8389369947) (lf 8389369947)) (node (lf 3195173) (lf 1044923084815794208) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 819754091852234782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 3825606689) (lf 9372026953419035902006) (lf 3825606689) (lf 3825606689)) (node (lf 15638241445) (lf 7305631306099873546252) (lf 15638241445) (lf 15638241445)) (node (lf 3211601) (lf 8117459193125526880288) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598021) (lf 113258757996574) (lf 598021) (lf 598021)) (node (lf 104465417232550) (lf 810742496564248620) (lf 104465417232550) (lf 104465417232550)) (node (lf 14832738445) (lf 981897974504915022) (lf 14832738445) (lf 14832738445)) (node (lf 135256306499762) (lf 7231979438893234110478) (lf 135256306499762) (lf 135256306499762))) (node (node (lf 11879456909) (lf 1135007170716205110) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 8264979110216524578862) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 9372026971011221946454) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024121) (lf 828747003898298390) (lf 1024121) (lf 1024121))) (node (node (lf 119859250946194) (lf 1144037459580928096) (lf 119859250946194) (lf 119859250946194)) (node (lf 8389107765) (lf 8855473082258443518004) (lf 8389107765) (lf 8389107765)) (node (lf 123160135155916) (lf 990893081346408504) (lf 123160135155916) (lf 123160135155916)) (node (lf 3408175) (lf 990895282450038844) (lf 3408175) (lf 3408175))) (node (node (lf 88859811120682653817520134) (lf 927843783054671902) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 102262635135034) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 7305739392490930634764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178841) (lf 8560136018197622521894) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 981879285692973100) (lf 1384593) (lf 1384593)) (node (lf 8855234388183685070992) (lf 837764096744439852) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192783) (lf 1026933972792016974) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 828747003764080660) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 113258758045774) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 963865985822670894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 1144034160576233562) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 8560009908611962896406) (lf 3178761) (lf 3178761))) (node (node (lf 1279072875734794252) (lf 1144046255673950320) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 8412634131997808754742) (lf 4228309023) (lf 4228309023)) (node (lf 139652608213198) (lf 5903624713299868942348) (lf 139652608213198) (lf 139652608213198)) (node (lf 3522871) (lf 8117306070738196004896) (lf 3522871) (lf 3522871))) (node (node (lf 3825541157) (lf 1135019264605519902) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 9298167921729048674362) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 8560226075896518934540) (lf 811051) (lf 811051)) (node (lf 3424613) (lf 8117504237917893689392) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7969876248729490063420) (lf 1597573)) (node (lf 1417261) (lf 1144031961552699422) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 1080976068271833164) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 720660612304338958) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401540) (lf 95666438078510) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337364) (lf 8855419034664868462636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 1144037459110920276) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 113643491687329514818043960) (lf 6789194534027151147028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7896026202252887867526) (lf 139646433132549) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104751532957909034) (lf 8264961099116549947444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14698569883) (lf 9372081021903331885156) (lf 14698569883) (lf 14698569883)) (node (lf 3375389) (lf 8117504223624242528278) (lf 3375389) (lf 3375389))) (node (node (lf 15033704592) (lf 1144008871808172062) (lf 15033704592) (lf 15033704592)) (node (lf 4228325425) (lf 9298140897932261146678) (lf 4228325425) (lf 4228325425)) (node (lf 123709622460577) (lf 828747003227209740) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293511) (lf 7969840204539308245024) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1220741) (lf 3441021) (lf 8117540284307098763344) (lf 1220741)) (node (lf 26941189316623) (lf 131949449314334) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140365) (lf 9298167931624653324364) (lf 51132727140365) (lf 51132727140365)) (node (lf 974931) (lf 8560009904213916385294) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 1144013269854748679) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 9372026947921477763116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 8855446079352376918102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114775742) (lf 7969849205141493235732) (lf 17114775742) (lf 17114775742))) (node (node (lf 12416393367) (lf 1035947770123173978) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 8265105214304626065460) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057741) (lf 103364428587068) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211559) (lf 855780696558911536) (lf 3211559) (lf 3211559))) (node (node (lf 6641602578041397330052) (lf 1026919677798285342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806195463340117327904) (lf 7600977394952135344186) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 57731273252903) (lf 6936714439023520940044) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 8560280130087163756576) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598041) (lf 123154228576286) (lf 598041) (lf 598041)) (node (lf 104465350049934) (lf 810742498980167724) (lf 104465350049934) (lf 104465350049934)) (node (lf 12322920481182758551622) (lf 1135020364117213262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121131093) (lf 8117423154432903200782) (lf 8121131093) (lf 8121131093))) (node (node (lf 14027202705) (lf 1026922978548154426) (lf 14027202705) (lf 14027202705)) (node (lf 135802505339063) (lf 9371783754641110941742) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 8855446081551400173658) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121098337) (lf 891797398681600022) (lf 8121098337) (lf 8121098337))) (node (node (lf 2214764557) (lf 1135032459349426276) (lf 2214764557) (lf 2214764557)) (node (lf 139100906021037) (lf 1135006070466347060) (lf 139100906021037) (lf 139100906021037)) (node (lf 138553499295948) (lf 936852083230507068) (lf 138553499295948) (lf 138553499295948)) (node (lf 3522863) (lf 990896381961666622) (lf 3522863) (lf 3522863))) (node (node (lf 127005875364007) (lf 1008908577555300382) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 8265105217603160948794) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205353373736) (lf 8560117989505461846028) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293529) (lf 6936804530807277813808) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646761) (lf 1080958477495304236) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 8855355984270085161004) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 9298239990318203011150) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 936833394821169172) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704687637) (lf 1035941170838618117) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136297) (lf 9298140893534214635566) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297449857048) (lf 9298185957018279116896) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293449) (lf 7010555464011580047382) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121423) (lf 138546787581959) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341855) (lf 9371864823832450269238) (lf 8523341855) (lf 8523341855)) (node (lf 6510321745) (lf 6936642381429482881036) (lf 6510321745) (lf 6510321745)) (node (lf 3440955) (lf 8117315077937450762272) (lf 3440955) (lf 3440955))) (node (node (lf 7046897705) (lf 1080977167783411742) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 8855473085556978401338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072817) (lf 5534689832924518449166) (lf 2072817) (lf 2072817)) (node (lf 3408231) (lf 8117414170323392626744) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 7969930291925018607676) (lf 1204363)) (node (lf 11068316686594672508940) (lf 1135026961187029022) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15638077641) (lf 8265105227498765598796) (lf 15638077641) (lf 15638077641)) (node (lf 7584161873) (lf 855768601125699598) (lf 7584161873) (lf 7584161873))) (node (node (lf 81604190059559036492267526) (lf 819754097153851444) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 8412724198492798189612) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 1135032458745249876) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 8560081965106489327636) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 1008923973201428566) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 9297996781644673400884) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555817037) (lf 9372081023002843512934) (lf 53332555817037) (lf 53332555817037)) (node (lf 3522845) (lf 828750302701617184) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 963865983540641822) (lf 2617548835) (lf 2617548835)) (node (lf 516145) (lf 9371954895824997842998) (lf 516145) (lf 516145)) (node (lf 811075) (lf 972862191303327756) (lf 811075) (lf 811075)) (node (lf 3440973) (lf 7305766425083811184672) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 139646433427486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249052438445024641036) (lf 9298194953222417596492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 679987) (lf 7010555459613533536270) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 100064484294710) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 6863008546213539004462) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1026938370838528086) (lf 1761367) (lf 1761367)) (node (lf 1040509) (lf 8117459186528457113620) (lf 1040509) (lf 1040509))) (node (node (lf 14563877013) (lf 119855828107354) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 981883682867068980) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 846766896543399972) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 1044931880908816432) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113757855876) (lf 927841584031383582) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 9298077849736501100602) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 6936768482219049484300) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 6936804524210208047140) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253511) (lf 8926461982) (lf 1253511) (lf 1253511)) (node (lf 7583703087) (lf 8264961094718503436332) (lf 7583703087) (lf 7583703087)) (node (lf 14027448519) (lf 9298122896727891165262) (lf 14027448519) (lf 14027448519)) (node (lf 8389566517) (lf 693636815919431700) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 1135009369739460666) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 9298077843139431333934) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134423) (lf 9298185953719744233562) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 6125039690877872898070) (lf 3162371) (lf 3162371))) (node (node (lf 6241394701) (lf 126452897874022) (lf 6241394701) (lf 6241394701)) (node (lf 138551150198956) (lf 7600896327959819272246) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101255887) (lf 990910671921840216) (lf 15101255887) (lf 15101255887)) (node (lf 3473717) (lf 990906277566316624) (lf 3473717) (lf 3473717))) (node (node (lf 8486322024707362447494) (lf 1144016568389681182) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630687948871) (lf 9298122885732774887482) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461608) (lf 7969840193544191967244) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440987) (lf 8117396151526836600880) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597722763) (lf 810743599364210734) (lf 9597722763) (lf 9597722763)) (node (lf 3691405347) (lf 927836089292013612) (lf 3691405347) (lf 3691405347)) (node (lf 123709085573325) (lf 9372081009808703979598) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783959) (lf 6493974571253223391252) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 113258758340686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 1026916380605972526) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866687640) (lf 9298240000213807661152) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244301) (lf 7969822184643240591382) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850933027094542) (lf 1144052852743716988) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 69823216705567) (lf 9298086854736732602422) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288929) (lf 7674512144379207122956) (lf 6510288929) (lf 6510288929)) (node (lf 3350935) (lf 7010555469509138186272) (lf 3350935) (lf 3350935))) (node (node (lf 15637749927) (lf 117653516222494) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9298239979323086733370) (lf 5973286983) (lf 5973286983)) (node (lf 1876173) (lf 7010429358823966933006) (lf 1876173) (lf 1876173)) (node (lf 3178857) (lf 7969876246530466807864) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286731) (lf 3359083) (lf 8117540271112959230008) (lf 286731)) (node (lf 15637815465) (lf 131948912214046) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 8043708269816829296716) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 6789077437138304417806) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167521805) (lf 963865986829303854) (lf 5167521805) (lf 5167521805)) (node (lf 12148170899) (lf 1144008871808499756) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 1080983764853276756) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144050110474928310) (lf 7305631310497920057364) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 47830836371475) (lf 119855693643860) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717040758936) (lf 9372026949020989390894) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696388745191374922) (lf 1035953266674679908) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3244303) (lf 7231979443291280621590) (lf 3244303) (lf 3244303))) (node (node (lf 270367) (lf 918828887084204062) (lf 270367) (lf 270367)) (node (lf 140200551866551) (lf 8412679167994082541622) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101304993) (lf 6936651388628737638412) (lf 15101304993) (lf 15101304993)) (node (lf 3227973) (lf 7010591498306157215776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3424633) (lf 8117450202418946539582) (lf 1597603)) (node (lf 11879686285) (lf 1144037459110920222) (lf 11879686285) (lf 11879686285)) (node (lf 6107553867) (lf 8265123241897275113548) (lf 6107553867) (lf 6107553867)) (node (lf 16174948529) (lf 6493974567954688507918) (lf 16174948529) (lf 16174948529))) (node (node (lf 927820697673220230) (lf 1035926879268028468) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702859493557) (lf 8486529189186280128556) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698569875) (lf 1144046255204073556) (lf 14698569875) (lf 14698569875)) (node (lf 14020088513050675216444) (lf 7969822183543728963604) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825410069) (lf 117656670634070) (lf 3825410069) (lf 3825410069)) (node (lf 104466155454618) (lf 918833288083767348) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241869909) (lf 846753702403866636) (lf 6241869909) (lf 6241869909)) (node (lf 3490079) (lf 936836693758705696) (lf 3490079) (lf 3490079))) (node (node (lf 55528894275619) (lf 95665565057054) (lf 55528894275619) (lf 55528894275619)) (node (lf 4094042145) (lf 9298194941127789690934) (lf 4094042145) (lf 4094042145)) (node (lf 13134604255219359170596) (lf 6936696424625011425292) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3457359) (lf 7674728328156437577760) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1368199) (lf 95666571690014) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 783720901215895596) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 1135019264605880396) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 7010609502809062080526) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 1080963975053443126) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 8486322024702932336686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 9298194958719975735382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040481) (lf 8560280123490093989908) (lf 1040481) (lf 1040481))) (node (node (lf 120409073868939) (lf 123154228772960) (lf 120409073868939) (lf 120409073868939)) (node (lf 1024061) (lf 9371954894725486215220) (lf 1024061) (lf 1024061)) (node (lf 139103053766861) (lf 972878681226281016) (lf 139103053766861) (lf 139103053766861)) (node (lf 3506477) (lf 990893083426783288) (lf 3506477) (lf 3506477))) (node (node (lf 56628540203047) (lf 100063611633694) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 9298086856935755857978) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 6936804511016068513804) (lf 1908841) (lf 1908841)) (node (lf 3473751) (lf 8117360117232259432486) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384581) (lf 783720902088310828) (lf 1384581) (lf 1384581)) (node (lf 132503030849681) (lf 8264979109117012951084) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750412365) (lf 8855446074954330406990) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549813) (lf 720660612706992148) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 1080976069681348684) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 95665565368366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 9298239996915272777818) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 7674566193072293806102) (lf 3514795) (lf 3514795))) (node (node (lf 6241624077) (lf 131949449314311) (lf 6241624077) (lf 6241624077)) (node (lf 4228341791) (lf 9371783759039157452854) (lf 4228341791) (lf 4228341791)) (node (lf 17114521807) (lf 7010402336126691033100) (lf 17114521807) (lf 17114521807)) (node (lf 3424567) (lf 6125057710773940551712) (lf 3424567) (lf 3424567))) (node (node (lf 3825541159) (lf 1008918473160097822) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 9371927876426256826426) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 8117450174931155845132) (lf 909387) (lf 909387)) (node (lf 3440993) (lf 8117423173124600873008) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 7969849227131725791292) (lf 1138821)) (node (lf 3959808043) (lf 1008923970718318622) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 9371873843126332932172) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 7674521152677973508110) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 1035923580867362862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 9298122878036193493036) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1080987063388209236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121032761) (lf 8560009907512451268628) (lf 8121032761) (lf 8121032761))) (node (node (lf 84023517546404981246148614) (lf 131950321729620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104751533025091634) (lf 7600878312461798129716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1558312547387064394) (lf 9372026978707803340900) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227927) (lf 8560145016600784257046) (lf 3227927) (lf 3227927))) (node (node (lf 10805772432) (lf 1026915279751708702) (lf 10805772432) (lf 10805772432)) (node (lf 139650796044470) (lf 8412697182392592056374) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709890961617) (lf 8117243009348296425484) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162439) (lf 8560118000500578123808) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 3375485) (lf 8117504248913009967172) (lf 303109)) (node (lf 846773498580074636) (lf 1080990361923141662) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 9371927886321861476428) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 7674566188674247294990) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 1135006071204577332) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 9371972904725949218860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076821) (lf 8855419057754612645974) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 7969840197942238478356) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 1008926172224684122) (lf 5973155865) (lf 5973155865)) (node (lf 499771) (lf 1080962874132299828) (lf 499771) (lf 499771)) (node (lf 53332555767885) (lf 846758100450377748) (lf 53332555767885) (lf 53332555767885)) (node (lf 3227941) (lf 990882088310505508) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 918833285130780702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 466993) (lf 1135007169977974838) (lf 466993) (lf 466993)) (node (lf 134705812644037) (lf 7674566187574735667212) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244369) (lf 7969930276531855818784) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335889) (lf 8926167070) (lf 335889) (lf 335889)) (node (lf 96768768655502) (lf 8043591158634331406380) (lf 96768768655502) (lf 96768768655502)) (node (lf 990906280989720716) (lf 1026933971449708622) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007157) (lf 7305766415188206534670) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 1144014369836744758) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 8855274920576303972398) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384967) (lf 1135024762164019286) (lf 14564384967) (lf 14564384967)) (node (lf 8389533793) (lf 846761402407813142) (lf 8389533793) (lf 8389533793))) (node (node (lf 119859250946186) (lf 1035953265466703877) (lf 119859250946186) (lf 119859250946186)) (node (lf 8389107757) (lf 1080962874669400116) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295962) (lf 855787289937690684) (lf 138553499295962) (lf 138553499295962)) (node (lf 3440943) (lf 1044938477978583100) (lf 3440943) (lf 3440943))) (node (node (lf 88859811120685952352403462) (lf 102260219002910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 918844288368394372) (lf 1135009369000935482) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 7674674273965792755724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211609) (lf 7305766428382346068006) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 1008900883457245228) (lf 1646737) (lf 1646737)) (node (lf 1080961229026328720) (lf 9297996777246626889772) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750412305) (lf 9298185947122674466894) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 846761402273595412) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 963883579015348302) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 9298122879135705120814) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769429) (lf 9372081016405773746266) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 7010510428015306260502) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020239884300) (lf 1144046255808168048) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 8523341879) (lf 8855355989767643299894) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 8560027928508030550048) (lf 3277113) (lf 3277113))) (node (node (lf 7046766629) (lf 1144026463994478622) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 8855464078357723643962) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 8117540246923703418892) (lf 614443) (lf 614443)) (node (lf 3457381) (lf 8117540266714912718896) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 8117450201319434911804) (lf 1138823)) (node (lf 24741897609229) (lf 1026940568519524382) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 112158239785036) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 792718206342397966) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 981879284820557868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609772716176) (lf 1035953265466703956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1024123) (lf 6936768486617095995412) (lf 1024123) (lf 1024123))) (node (node (lf 963870386017198214) (lf 139646903238740) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105016045559987) (lf 9297978767246163886132) (lf 105016045559987) (lf 105016045559987)) (node (lf 120960977617050) (lf 1080990362460094566) (lf 120960977617050) (lf 120960977617050)) (node (lf 3440925) (lf 738678310154043424) (lf 3440925) (lf 3440925))) (node (node (lf 123156108083344) (lf 837765192095219742) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325409) (lf 8855446061760190873654) (lf 4228325409) (lf 4228325409)) (node (lf 1013430876934635680) (lf 846761401736724492) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3342663) (lf 8117414157129253093408) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1351813) (lf 3473789) (lf 8560280156475442823248) (lf 1351813)) (node (lf 34637904994319) (lf 1135039055815114782) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458639373) (lf 9371954907919625748556) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 7010510423617259749390) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 837769595174993974) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 1135001672419835948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 1008923972329013334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523849849) (lf 8117423157731438084116) (lf 8523849849) (lf 8523849849))) (node (node (lf 14563877015) (lf 1080983766262743130) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 8855401024664405458996) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 846764697520144416) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 882802294323183664) (lf 3227943) (lf 3227943))) (node (node (lf 8412490009117514285188) (lf 98964099989534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 8265060181606887161914) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 8117306059743079727116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 6789194542823244169252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 598057) (lf 126452897726494) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551566) (lf 8486466157483194499150) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131061) (lf 8560145012202737745934) (lf 8121131061) (lf 8121131061))) (node (node (lf 7674638256168252850316) (lf 1080966174076698682) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 8265060175009817395246) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1008926171352268890) (lf 119311441649815) (lf 119311441649815)) (node (lf 991345) (lf 936833394955386902) (lf 991345) (lf 991345))) (node (node (lf 4093911061) (lf 1080990363332509798) (lf 4093911061) (lf 4093911061)) (node (lf 139100905971885) (lf 1144013269855305780) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101288663) (lf 972880880249536572) (lf 15101288663) (lf 15101288663)) (node (lf 3309873) (lf 972885281987035204) (lf 3309873) (lf 3309873))) (node (node (lf 6715398561535624495238) (lf 1080966172666970142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878649892996) (lf 8412679170193105797178) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404901) (lf 7010609501709550452748) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342681) (lf 7010591507102250238000) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7379454317793767374980) (lf 1080958477629521964) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 918828890037256236) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487312) (lf 9372026966613175435342) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 972862191840198676) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 1035941173053407310) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 8855446057362144362542) (lf 8120639541) (lf 8120639541)) (node (lf 123709622509721) (lf 9371972933313251541088) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 6936804516513626652694) (lf 3326217) (lf 3326217))) (node (node (lf 34636696838159) (lf 138547525812344) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 7896134305132256542774) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321697) (lf 7010429357724455305228) (lf 6510321697) (lf 6510321697)) (node (lf 3473723) (lf 8560036935707285307424) (lf 3473723) (lf 3473723))) (node (node (lf 11342766245) (lf 113257751363614) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1035930176930496570) (lf 1646665) (lf 1646665)) (node (lf 1974477) (lf 693635716005134350) (lf 1974477) (lf 1974477)) (node (lf 3424615) (lf 7969849224932702535736) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335435) (lf 3539315) (lf 8117504244514963456060) (lf 1335435)) (node (lf 11068316684945203691532) (lf 1144034160575987742) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638143177) (lf 8855401037858544992332) (lf 15638143177) (lf 15638143177)) (node (lf 7584161841) (lf 882790198889971726) (lf 7584161841) (lf 7584161841))) (node (node (lf 81605370651179753903570950) (lf 837768495663366196) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915996995749) (lf 8855446056262632734764) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 1144039658134208596) (lf 14698602707) (lf 14698602707)) (node (lf 2072701) (lf 6936804515414115024916) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 1035945568885194757) (lf 2214797335) (lf 2214797335)) (node (lf 104466222637234) (lf 9371783757939645825076) (lf 104466222637234) (lf 104466222637234)) (node (lf 68725987057755) (lf 1135039055815180400) (lf 68725987057755) (lf 68725987057755)) (node (lf 3359007) (lf 846764701211131936) (lf 3359007) (lf 3359007))) (node (node (lf 2885984291) (lf 981880382318559262) (lf 2885984291) (lf 2885984291)) (node (lf 516129) (lf 8855464076158700388406) (lf 516129) (lf 516129)) (node (lf 811043) (lf 990876589812842508) (lf 811043) (lf 811043)) (node (lf 3457357) (lf 7674701306558673305632) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169870) (lf 1144052852273938462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249052440094493409292) (lf 9371981929517390020684) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 111830139851395718072385586) (lf 8117360104038119899150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 963870384741597238) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 7527091332868290822190) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 9298185951520720978006) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817073) (lf 7969930269934786052116) (lf 8523817073) (lf 8523817073))) (node (node (lf 12416458905) (lf 1135026961791287386) (lf 12416458905) (lf 12416458905)) (node (lf 499765) (lf 9371927873127721943092) (lf 499765) (lf 499765)) (node (lf 8389369941) (lf 846767996055027750) (lf 8389369941) (lf 8389369941)) (node (lf 3375405) (lf 846777895350665272) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 100061195714590) (lf 1368103) (lf 1368103)) (node (lf 42336097181763) (lf 9371864826031473524794) (lf 42336097181763) (lf 42336097181763)) (node (lf 135255501365446) (lf 7231916387398939181068) (lf 135255501365446) (lf 135255501365446)) (node (lf 3539285) (lf 7231952429390097743908) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384583) (lf 9060679710) (lf 1384583) (lf 1384583)) (node (lf 7583703085) (lf 8412535047308448284716) (lf 7583703085) (lf 7583703085)) (node (lf 14027448463) (lf 8486484171881704013902) (lf 14027448463) (lf 14027448463)) (node (lf 7852564565) (lf 5903633724897170210836) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 1144016568860000314) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 9371864819434403758126) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650887) (lf 9371972930014716657754) (lf 16577650887) (lf 16577650887)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 6241624097) (lf 1135033558256893957) (lf 6241624097) (lf 6241624097)) (node (lf 138551150149804) (lf 7896044233139708969014) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114603735) (lf 5460875833932270125068) (lf 17114603735) (lf 17114603735)) (node (lf 3506485) (lf 1044949473094860880) (lf 3506485) (lf 3506485))) (node (node (lf 8486322024707295297670) (lf 927853678659469342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 9371909862027747311674) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 8117414146134136815628) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473755) (lf 8560118009296671146032) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10403029131) (lf 837765197128482862) (lf 10403029131) (lf 10403029131)) (node (lf 3691405331) (lf 981879282807242796) (lf 3691405331) (lf 3691405331)) (node (lf 132505178595533) (lf 1080981565829988436) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783927) (lf 6789122476433113088020) (lf 17114783927) (lf 17114783927))) (node (node (lf 98966046916740) (lf 1135020364721520718) (lf 98966046916740) (lf 98966046916740)) (node (lf 833265998702641304) (lf 9298185929530488422446) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311374549144) (lf 9372026976508780085344) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293453) (lf 8117396137233185439766) (lf 3293453) (lf 3293453))) (node (node (lf 1288063580368977934) (lf 1144052852877934716) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638307647519) (lf 1080963973643927606) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510223393) (lf 8117234002149041668108) (lf 6510223393) (lf 6510223393)) (node (lf 3440961) (lf 7231916398394055458848) (lf 3440961) (lf 3440961))) (node (node (lf 11879653541) (lf 119852807913502) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 9372026955618059157562) (lf 7047028807) (lf 7047028807)) (node (lf 1876141) (lf 8117234003248553295886) (lf 1876141) (lf 1876141)) (node (lf 3211625) (lf 8117450199120411656248) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 548875) (lf 3391851) (lf 8560280143281303289912) (lf 548875)) (node (lf 15637881001) (lf 8053751838) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 8855365009061525962828) (lf 7047094345) (lf 7047094345)) (node (lf 7584210991) (lf 6936651389728249266190) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167751181) (lf 981880385204600878) (lf 5167751181) (lf 5167751181)) (node (lf 12550856883) (lf 8265105209906579554348) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 119854821228628) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147497) (lf 7674566191972782178324) (lf 8121147497) (lf 8121147497))) (node (node (lf 47832447049751) (lf 123154228576340) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716906541208) (lf 1135002771931463726) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547454246994) (lf 9298194966416557129828) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 3326229) (lf 7674701301061115166742) (lf 3326229) (lf 3326229))) (node (node (lf 6509830175) (lf 94563637493790) (lf 6509830175) (lf 6509830175)) (node (lf 140200551866543) (lf 8855401025763917086774) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101272273) (lf 7010438364923710062604) (lf 15101272273) (lf 15101272273)) (node (lf 3260741) (lf 7231952427191074488352) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8117459209618201296958) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 125352379449374) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214667) (lf 8855419052257054507084) (lf 5302214667) (lf 5302214667)) (node (lf 132506789224625) (lf 6789122473134578204686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927837190414786694) (lf 1080962875541815348) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716973625493) (lf 8855464070661142249516) (lf 101716973625493) (lf 101716973625493)) (node (lf 981902380672499858) (lf 138546787582036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664395965) (lf 8117396136133673811988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5972893717) (lf 117656804851798) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 9371864822732938641460) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 846754801915494414) (lf 68725718605901) (lf 68725718605901)) (node (lf 3522847) (lf 972865490777735200) (lf 3522847) (lf 3522847))) (node (node (lf 55528894308389) (lf 1135002771930857502) (lf 55528894308389) (lf 55528894308389)) (node (lf 499761) (lf 1080963974181027894) (lf 499761) (lf 499761)) (node (lf 13134604253569890156580) (lf 7010483400919983849484) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490127) (lf 7969876233336327274528) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1630343) (lf 100064618266654) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 6862999537914772619308) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 1144026463994839116) (lf 14027432077) (lf 14027432077)) (node (lf 2023603) (lf 7674692289463813898254) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 100064484589622) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 819750797746552878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384979) (lf 1080981566367072342) (lf 14564384979) (lf 14564384979)) (node (lf 8389599345) (lf 720660612841209878) (lf 8389599345) (lf 8389599345))) (node (node (lf 102264984453258) (lf 1135030260326170720) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094074925) (lf 1026919679140855860) (lf 4094074925) (lf 4094074925)) (node (lf 139103322218701) (lf 972878682836893752) (lf 139103322218701) (lf 139103322218701)) (node (lf 3522861) (lf 936852086921494588) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 1135007169977434142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 963872580610719802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 7010591487311040937996) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 7010591501604692099110) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646725) (lf 783720902222528556) (lf 1646725) (lf 1646725)) (node (lf 797232803100295312) (lf 8412553061706957799468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 1008919574282502222) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 747682210471264276) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 112159112495180) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1135002771931168814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9372026973210245202010) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567))) (node (node (lf 1279072875734892564) (lf 1135039056419192944) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 8523341883) (lf 8043699250522946633782) (lf 8523341883) (lf 8523341883)) (node (lf 123159933796558) (lf 8117206980551277395980) (lf 123159933796558) (lf 123159933796558)) (node (lf 3473719) (lf 6789140497428692369440) (lf 3473719) (lf 3473719))) (node (node (lf 7046766631) (lf 1080976068271767582) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 8855446063959214129210) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 8117459182130410602508) (lf 909355) (lf 909355)) (node (lf 3514795) (lf 7674728336952530599984) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 8117423179721670639676) (lf 1204357)) (node (lf 3959775267) (lf 117655797940254) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 981896874993287244) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 7969669057857863204878) (lf 8523735119) (lf 8523735119))) (node (node (lf 7527046280383705464964) (lf 1080959577006932014) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 9371909854331165917228) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 123153356161108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8120901689) (lf 6936714443421567451156) (lf 8120901689) (lf 8120901689))) (node (node (lf 819738705199775878) (lf 8926462036) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104751533025091626) (lf 819754093865517108) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832853203) (lf 1135032458745413732) (lf 14832853203) (lf 14832853203)) (node (lf 3277079) (lf 7674728322658879438870) (lf 3277079) (lf 3277079))) (node (node (lf 123156108083344) (lf 1080958476085461022) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044462) (lf 8855419040162426601526) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 720660612170121228) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211591) (lf 7010609512704666730528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 3391869) (lf 8560280149878373056580) (lf 565253)) (node (lf 1433647) (lf 126451891093534) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 8855446073854818779212) (lf 51132727140421) (lf 51132727140421)) (node (lf 958515) (lf 7969714093854136991758) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 1144013269854748677) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 8855473077860397006892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 981902374564741206) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902529086) (lf 8117414150532183326740) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893333) (lf 1026940570734198874) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 98964100251700) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 846759199962005526) (lf 68725987057749) (lf 68725987057749)) (node (lf 3309861) (lf 990883187822133286) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 98961684070430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 466977) (lf 1144014369366933558) (lf 466977) (lf 466977)) (node (lf 128108474179749) (lf 8117288045344570212364) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260753) (lf 8117504229121800667168) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598033) (lf 117656804573214) (lf 598033) (lf 598033)) (node (lf 104465417232526) (lf 8264952087519248678956) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 1080977167783460942) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 7674701296663068655630) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 102263507550266) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 837765196256067630) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577667287) (lf 1144031961552978006) (lf 16577667287) (lf 16577667287)) (node (lf 1024113) (lf 855768601662570518) (lf 1024113) (lf 1024113))) (node (node (lf 981886983751221386) (lf 1080989263820882020) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399665325) (lf 9298239976024551850036) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135030266232520908) (lf 882808887701962812) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3457327) (lf 936853186433122366) (lf 3457327) (lf 3457327))) (node (node (lf 100617059377319) (lf 963872580610506782) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 1144016568389894202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 7969822179145682452492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227993) (lf 7969849215037097885734) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 1026915281966759980) (lf 1384601) (lf 1384601)) (node (lf 1080961229026295952) (lf 7896125292435443646508) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192781) (lf 9298194954321929224270) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 855768601528352788) (lf 8523800663) (lf 8523800663))) (node (node (lf 3556941843) (lf 981897977524863054) (lf 3556941843) (lf 3556941843)) (node (lf 66524279136309) (lf 8855419035764380090414) (lf 66524279136309) (lf 66524279136309)) (node (lf 103971162662587912732344344) (lf 8855464099248444571744) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 8117315072439892623382) (lf 3227913) (lf 3227913))) (node (node (lf 18144022421519) (lf 138546787581957) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 918834387595395126) (lf 4228243487) (lf 4228243487)) (node (lf 53332555800657) (lf 6493920523659648335884) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359035) (lf 6789149504627947126816) (lf 3359035) (lf 3359035))) (node (node (lf 3825606697) (lf 113255335444510) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1026922977675739194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355992208999971373098) (lf 8560262104693537964044) (lf 13355992208999971373098) (lf 13355992208999971373098)) (node (lf 3506533) (lf 8560280138883256778800) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 8560172059089269456956) (lf 1204359)) (node (lf 26941055082509) (lf 1080983764853276702) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1135019264605585484) (lf 15638012101) (lf 15638012101)) (node (lf 62129856913489) (lf 828747003361427470) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43432789794827) (lf 1135002772669693998) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593222676) (lf 9298140892434703007788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 1080989262411497556) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 7674638249566820237332) (lf 1040507) (lf 1040507))) (node (node (lf 963870385950048390) (lf 139646433132551) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105016045559963) (lf 9371765743541136310324) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 9298240003512342544486) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 747685509408800800) (lf 3473693) (lf 3473693))) (node (node (lf 123156108083344) (lf 927837185984806942) (lf 123156108083344) (lf 123156108083344)) (node (lf 516153) (lf 1008906380142968886) (lf 516153) (lf 516153)) (node (lf 827491) (lf 855768600991481868) (lf 827491) (lf 827491)) (node (lf 3375437) (lf 8560136014899087638560) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1613957) (lf 3506557) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 1144046255204073502) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493458500) (lf 1026932873280389196) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 811091) (lf 8117315068041846112270) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 918834388467810358) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 1144008871808794668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 9298167937122211463254) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523849841) (lf 8117450179329202356244) (lf 8523849841) (lf 8523849841))) (node (node (lf 10805780629) (lf 1080983766396960858) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 963869284357554228) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402717) (lf 972865487086747680) (lf 8389402717) (lf 8389402717)) (node (lf 3260711) (lf 936845489851727920) (lf 3260711) (lf 3260711))) (node (node (lf 8412526037914533249156) (lf 1144013269854748702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 8855355991966666555450) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 8117315066942334484492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424597) (lf 6936768495413189017636) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729566) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719405) (lf 9371756731943835041836) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758518798) (lf 8855401038958056620110) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389566565) (lf 8117450176030667472910) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 102263507845178) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 8855355985369596788782) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 9298167939321234718810) (lf 135804250415255) (lf 135804250415255)) (node (lf 991329) (lf 972862191974416406) (lf 991329) (lf 991329))) (node (node (lf 6241394709) (lf 1080990363466727526) (lf 6241394709) (lf 6241394709)) (node (lf 103916332548268) (lf 9372080995515052818484) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101288655) (lf 990895278759051324) (lf 15101288655) (lf 15101288655)) (node (lf 3375413) (lf 990899680496549956) (lf 3375413) (lf 3375413))) (node (node (lf 8486285992611741450374) (lf 102262634922014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 8855401027962940342330) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 7231970430594467725324) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359067) (lf 7231952435987167510576) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 94566926450732) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 9371864818334892130348) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 1135020364117508174) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 990876590349713428) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 1080977169327194190) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 1008901982096457774) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123159866687688) (lf 9298194964217533874272) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178765) (lf 7010591492808599076886) (lf 3178765) (lf 3178765))) (node (node (lf 1288063580436160534) (lf 139646903238776) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 34638576148511) (lf 8043708257722201391158) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 7231790286609372577804) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 6789194540624220913696) (lf 3506491) (lf 3506491))) (node (node (lf 11879653543) (lf 1135020364117164062) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 9298194943326812946490) (lf 4899528773) (lf 4899528773)) (node (lf 1974445) (lf 5903624714399380570126) (lf 1974445) (lf 1974445)) (node (lf 3457383) (lf 8117423177522647384120) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 8560226102284798001212) (lf 1597579)) (node (lf 103915728511141) (lf 1080987063388209182) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 963882478497087564) (lf 5302231115) (lf 5302231115)) (node (lf 7583965233) (lf 891797398144729102) (lf 7583965233) (lf 7583965233))) (node (node (lf 81605370723237347941498886) (lf 981883683739484212) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996995733) (lf 1008900882584829996) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134467) (lf 126451891093588) (lf 14430134467) (lf 14430134467)) (node (lf 8389566557) (lf 7010591491709087449108) (lf 8389566557) (lf 8389566557))) (node (node (lf 3825410071) (lf 1035945571099918422) (lf 3825410071) (lf 3825410071)) (node (lf 855787295844221082) (lf 8043699249423435006004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321755) (lf 1144046255204139120) (lf 6510321755) (lf 6510321755)) (node (lf 3408159) (lf 855771900465889312) (lf 3408159) (lf 3408159))) (node (node (lf 11208532131) (lf 1008901980485435422) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 1026920778652483638) (lf 4094107697) (lf 4094107697)) (node (lf 1876069) (lf 1044919785341386764) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7969849211738563002400) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 91277957943850287122137102) (lf 783720898799976492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 1080976068808933452) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 6936804512115580141582) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 963870384875814966) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 7600878309163263246382) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 9371972927815693402198) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817057) (lf 8117504222524730900500) (lf 8523817057) (lf 8523817057))) (node (node (lf 14563942553) (lf 1026943869269082208) (lf 14563942553) (lf 14563942553)) (node (lf 8389107765) (lf 8855446060660679245876) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 846773493613166640) (lf 8389369933) (lf 8389369933)) (node (lf 3391789) (lf 855785094605422648) (lf 3391789) (lf 3391789))) (node (node (lf 30239724216359) (lf 963870381587218462) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530236715075) (lf 8265069188806141919290) (lf 55530236715075) (lf 55530236715075)) (node (lf 135255501365414) (lf 7674638245168773726220) (lf 135255501365414) (lf 135255501365414)) (node (lf 3359063) (lf 7231970443788607258660) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646727) (lf 138547391594526) (lf 1646727) (lf 1646727)) (node (lf 91882494582086001678942224) (lf 819749698234925100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893165199) (lf 8855419053356566134862) (lf 13893165199) (lf 13893165199)) (node (lf 7852564533) (lf 6936651393026784149524) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 112159246417996) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 927837188803641390) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430036119) (lf 8855473103149164445786) (lf 14430036119) (lf 14430036119)) (node (lf 3326211) (lf 6789122477532624715798) (lf 3326211) (lf 3326211))) (node (node (lf 4093812749) (lf 1135033558995271782) (lf 4093812749) (lf 4093812749)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 17114603727) (lf 693632417335984140) (lf 17114603727) (lf 17114603727)) (node (lf 3522869) (lf 990910675612827736) (lf 3522869) (lf 3522869))) (node (node (lf 1384489) (lf 112155823800350) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8855419042361449857082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 8560136003903971360780) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490139) (lf 7010609521500759752752) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10403045515) (lf 918829990421299246) (lf 10403045515) (lf 10403045515)) (node (lf 12282405043) (lf 1026915279752036396) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595529) (lf 117655797940308) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577781975) (lf 6936696429023057936404) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966248267908) (lf 1135020364855738446) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717040857256) (lf 9298194936729743179822) (lf 101717040857256) (lf 101717040857256)) (node (lf 1008925627905540248) (lf 1135030259722158176) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326221) (lf 7010609507207108591638) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 783720896249823262) (lf 1318945) (lf 1318945)) (node (lf 69823216672799) (lf 100063611879478) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944727638820388896) (lf 8559955859918876213260) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3547567) (lf 7969786161343779700768) (lf 3547567) (lf 3547567))) (node (node (lf 12416524453) (lf 123151745450014) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 1135009369001230394) (lf 5436416069) (lf 5436416069)) (node (lf 2072781) (lf 693636815516778510) (lf 2072781) (lf 2072781)) (node (lf 3260777) (lf 8560172056890246201400) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 286739) (lf 3441003) (lf 7305766440476973973564) (lf 286739)) (node (lf 3154485291) (lf 138546787287070) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 927853681478058060) (lf 7047159881) (lf 7047159881)) (node (lf 8523735143) (lf 7010438366023221690382) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017446539126980612) (lf 1008901982968873006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 8412679162496524402732) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 1135026961187029076) (lf 132506252353681) (lf 132506252353681)) (node (lf 66528440164409) (lf 7969714097152671875092) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 84022336846697872777953286) (lf 126450682986501) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 1144009971320422446) (lf 1531963) (lf 1531963)) (node (lf 1558312547454246986) (lf 1080989262948466788) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 3162391) (lf 7969849206241004863510) (lf 3162391) (lf 3162391))) (node (node (lf 6509830175) (lf 981879282806915102) (lf 6509830175) (lf 6509830175)) (node (lf 140200551833775) (lf 963870383869182006) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101272225) (lf 7231799293808627335180) (lf 15101272225) (lf 15101272225)) (node (lf 3293509) (lf 7969822190140798730272) (lf 3293509) (lf 3293509)))) (node (node (node (lf 106501) (lf 3187075) (lf 8117504245614475083838) (lf 106501)) (node (lf 11611185293) (lf 1135032458745249822) (lf 11611185293) (lf 11611185293)) (node (lf 6107521091) (lf 981896877006602316) (lf 6107521091) (lf 6107521091)) (node (lf 132506722107568) (lf 6936696425724523053070) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 927837190347636870) (lf 98964972961844) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702591025301) (lf 1026915281094344748) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 139646433427540) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980353213) (lf 7010609506107596963860) (lf 16980353213) (lf 16980353213))) (node (node (lf 3825475609) (lf 1135024762902249558) (lf 3825475609) (lf 3825475609)) (node (lf 4094124085) (lf 8855364995867386429492) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 936826794463068174) (lf 6241869901) (lf 6241869901)) (node (lf 3178789) (lf 990879889287249952) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 1144009971319816222) (lf 55528894341157) (lf 55528894341157)) (node (lf 499745) (lf 9298239977124063477814) (lf 499745) (lf 499745)) (node (lf 15638241477) (lf 7231844329804901122060) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 8117450185926272122912) (lf 3539279) (lf 3539279)))) (node (node (node (lf 598023) (lf 102263507337246) (lf 598023) (lf 598023)) (node (lf 105015105872015) (lf 7527082324569524437036) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 8117414147233648443406) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1135007170581987382) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 9297978763947629002798) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 9298239994716249522262) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599329) (lf 792718206879268886) (lf 8389599329) (lf 8389599329))) (node (node (lf 119857170497674) (lf 1135030260460388448) (lf 119857170497674) (lf 119857170497674)) (node (lf 68723570810925) (lf 9371972909123995729972) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 990893079735795768) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3359023) (lf 972880883940524092) (lf 3359023) (lf 3359023))) (node (node (lf 88859811084653856798556166) (lf 1144014369366392862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1080966172667183162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 7231952416195958210572) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539287) (lf 8117396146029278461990) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1253521) (lf 94563637493767) (lf 1253521) (lf 1253521)) (node (lf 1080961229026328744) (lf 8855274919476792344620) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750412361) (lf 9298167932724164952142) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 792718206745051156) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 1135019265209892940) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8855401021365870575662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 1135026961187274842) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 8117288050842128351254) (lf 3383707) (lf 3383707))) (node (node (lf 1279072875734892556) (lf 1135039056553410672) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 4228309039) (lf 8265060179407863906358) (lf 4228309039) (lf 4228309039)) (node (lf 139653010899150) (lf 693635715870916620) (lf 139653010899150) (lf 139653010899150)) (node (lf 3506487) (lf 7010501426313609642016) (lf 3506487) (lf 3506487))) (node (node (lf 3288670245) (lf 112158239719454) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 1008908579166224442) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 8117504218126684389388) (lf 811083) (lf 811083)) (node (lf 3375461) (lf 8117450194722365145136) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7674728343549600366652) (lf 1335429)) (node (lf 3959775243) (lf 1135024762163740702) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 1008918473160163404) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 8117243010447808053262) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 1080959577141149742) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 8412697176895033917484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966672) (lf 1135030259721961556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 66527500640313) (lf 8117315071340380995604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963853893275631750) (lf 138547525812308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104750433446281258) (lf 8043600170231632674868) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853147) (lf 1144039658134372452) (lf 14832853147) (lf 14832853147)) (node (lf 3326231) (lf 8117450180428713984022) (lf 3326231) (lf 3326231))) (node (node (lf 15033704600) (lf 94566053412894) (lf 15033704600) (lf 15033704600)) (node (lf 139650796011694) (lf 981884782378696758) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709890896033) (lf 747682209934393356) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227975) (lf 7674692299359418548256) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155205) (lf 3416479) (lf 8560280150977884684358) (lf 1155205)) (node (lf 34637904994343) (lf 1135033558256893982) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1008918474770874444) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 8117288046444081840142) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 1080958476622889004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 9298140915524447191126) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783935) (lf 7231979442191768993812) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805780631) (lf 1035947767908483077) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 1144013269855010868) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321749) (lf 101165405331512) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 846773497304154160) (lf 3162407) (lf 3162407))) (node (node (lf 125905692598437) (lf 981883680853491742) (lf 125905692598437) (lf 125905692598437)) (node (lf 401441) (lf 9372080996614564446262) (lf 401441) (lf 401441)) (node (lf 1892455) (lf 8560009903114404757516) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 8117540257918819696672) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335897) (lf 119855827861534) (lf 335897) (lf 335897)) (node (lf 855780697969049742) (lf 8855247897879028072492) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523106831) (lf 113257751412814) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131109) (lf 7969849201842958352398) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 963872583764852794) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 9297996778346138517550) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384919) (lf 9372081014206750490710) (lf 14564384919) (lf 14564384919)) (node (lf 1024097) (lf 882790199426842646) (lf 1024097) (lf 1024097))) (node (node (lf 981886983751221386) (lf 125353252028516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021045) (lf 9372026952319524274228) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297944780) (lf 891816086956720188) (lf 138553297944780) (lf 138553297944780)) (node (lf 3506479) (lf 972881983452151870) (lf 3506479) (lf 3506479))) (node (node (lf 100617059360931) (lf 981886979388424222) (lf 100617059360931) (lf 100617059360931)) (node (lf 1026930679425286276) (lf 8043744288718243676218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487591464) (lf 8117396131735627300876) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277145) (lf 8117423167627042734118) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 1035922479140667397) (lf 1646745) (lf 1646745)) (node (lf 1080961228892078224) (lf 8265060173910305767468) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461298487368) (lf 1080977168320561230) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8523800631) (lf 882790199292624916) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556974613) (lf 1008919575154917454) (lf 3556974613) (lf 3556974613)) (node (lf 8120639543) (lf 981880384332185646) (lf 8120639543) (lf 8120639543)) (node (lf 103972048137830297584074776) (lf 1026943868396666976) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260681) (lf 6936768487716607623190) (lf 3260681) (lf 3260681))) (node (node (lf 34636831121431) (lf 138547391594616) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341871) (lf 9298077847537477845046) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 6789068428839538032652) (lf 6510321753) (lf 6510321753)) (node (lf 3391803) (lf 7010510433512864399392) (lf 3391803) (lf 3391803))) (node (node (lf 7046832169) (lf 981897974504865822) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 9298185936127558189114) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974501) (lf 8560280119092047478796) (lf 1974501) (lf 1974501)) (node (lf 3359079) (lf 7969840217733447778360) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 8117459208518689669180) (lf 1597575)) (node (lf 11068316686594672508964) (lf 119854821228574) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14564335817) (lf 1144026463994544204) (lf 14564335817) (lf 14564335817)) (node (lf 62129856716849) (lf 846761401870942222) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 43433863667727) (lf 1144009971790233646) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447603) (lf 9371927868729675431980) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107603027) (lf 125352379449428) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 8117360107336654782484) (lf 1007707) (lf 1007707))) (node (node (lf 1253401) (lf 981902375571374166) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 8264979113515059462196) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817045) (lf 1135033558257041510) (lf 53332555817045) (lf 53332555817045)) (node (lf 3490077) (lf 792721505682587680) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 95663149137950) (lf 1335331) (lf 1335331)) (node (lf 4228259873) (lf 9298167919530025418806) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 936833394284298252) (lf 843875) (lf 843875)) (node (lf 3391821) (lf 7231979448788838760480) (lf 3391821) (lf 3391821)))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 91276186993368266130636814) (lf 138546787581982) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249052440094493458444) (lf 9371972922318135263308) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 811059) (lf 6936768483318561112078) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 927841587856785462) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 9372080991117006307372) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 9371954913417183887446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523849825) (lf 8560172037099036901396) (lf 8523849825) (lf 8523849825))) (node (node (lf 12416393365) (lf 119855693889626) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 8855419039062914973748) (lf 8389107771) (lf 8389107771)) (node (lf 68725718556749) (lf 972865488697360416) (lf 68725718556749) (lf 68725718556749)) (node (lf 3309863) (lf 990888685380272176) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 837769590141796382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 918836586618650682) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 6789194529629104635916) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473749) (lf 8117360116132747804708) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1187975) (lf 131950455947294) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 819749695819005996) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920480632667160590) (lf 963883578008715342) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566549) (lf 8560280120191559106574) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 1135009369605242938) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 918829989548884014) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134471) (lf 1026940569861783642) (lf 14430134471) (lf 14430134471)) (node (lf 925793) (lf 990876590483931158) (lf 925793) (lf 925793))) (node (node (lf 4093911053) (lf 126451891093509) (lf 4093911053) (lf 4093911053)) (node (lf 138551150198964) (lf 7527109351664846848054) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114603739) (lf 1044938474623098940) (lf 17114603739) (lf 17114603739)) (node (lf 3424565) (lf 990900780008177734) (lf 3424565) (lf 3424565))) (node (node (lf 8486322021408760414342) (lf 1135009369000722462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 963872582892437562) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 7674692288364302270476) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391835) (lf 7969822198936891752496) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 1135001673023848492) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 8412643133699505373228) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 1144027563506466894) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114783975) (lf 1044919785878257684) (lf 17114783975) (lf 17114783975))) (node (node (lf 83572884127876) (lf 113258624122958) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107974313) (lf 9298167915131978907694) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 1080987063925211232) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195149) (lf 7305739397988488773654) (lf 3195149) (lf 3195149))) (node (node (lf 1288063580436160526) (lf 139647037456504) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 34638576082975) (lf 927841586850152502) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332287299617) (lf 7305577262904345001996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 6936768493214165762080) (lf 3522875) (lf 3522875))) (node (node (lf 12416524455) (lf 1144027563506122782) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1080966173204283450) (lf 5436416071) (lf 5436416071)) (node (lf 2072805) (lf 6936642382528994508814) (lf 2072805) (lf 2072805)) (node (lf 3539303) (lf 7674728341350577111096) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 8117540273311982485564) (lf 1335443)) (node (lf 97318390243469) (lf 123153356161054) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 9298122895628379537484) (lf 6107537483) (lf 6107537483)) (node (lf 16175145169) (lf 936833394418515982) (lf 16175145169) (lf 16175145169))) (node (node (lf 96216999387275) (lf 1008905281503756340) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 9298167914032467279916) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 131949449314388) (lf 14430134419) (lf 14430134419)) (node (lf 8389566525) (lf 7231952420594004721684) (lf 8389566525) (lf 8389566525))) (node (node (lf 5972893719) (lf 1080981567373705302) (lf 5972893719) (lf 5972893719)) (node (lf 104466222637210) (lf 8265060178308352278580) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398294605) (lf 9372081028500401651824) (lf 51133398294605) (lf 51133398294605)) (node (lf 3440927) (lf 882793498230161440) (lf 3440927) (lf 3440927))) (node (node (lf 12013838499) (lf 1035923578652311582) (lf 12013838499) (lf 12013838499)) (node (lf 4094107681) (lf 9298185933928534933558) (lf 4094107681) (lf 4094107681)) (node (lf 57731139018789) (lf 6493974566855176880140) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408207) (lf 8117423164328507850784) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 8264925065921484406828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432133) (lf 9298239989218691383372) (lf 14027432133) (lf 14027432133)) (node (lf 2007251) (lf 7010591488410552565774) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 981884783251111990) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 7896026214343152943150) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 8855473100950141190230) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040505) (lf 8560226080294565445652) (lf 1040505) (lf 1040505))) (node (node (lf 14564139161) (lf 1035951066443415557) (lf 14564139161) (lf 14564139161)) (node (lf 499757) (lf 1008905280631341108) (lf 499757) (lf 499757)) (node (lf 123709890977997) (lf 846777891659677752) (lf 123709890977997) (lf 123709890977997)) (node (lf 3440941) (lf 936849887898239032) (lf 3440941) (lf 3440941))) (node (node (lf 56628003282983) (lf 981884780365135902) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505150531) (lf 8855364999165921312826) (lf 55530505150531) (lf 55530505150531)) (node (lf 127558852591782) (lf 8117360102938608271372) (lf 127558852591782) (lf 127558852591782)) (node (lf 3408215) (lf 7674692301558441803812) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1187973) (lf 138547525812254) (lf 1187973) (lf 1187973)) (node (lf 132503030849709) (lf 9297978762848117375020) (lf 132503030849709) (lf 132503030849709)) (node (lf 114363102445710) (lf 981897976518230094) (lf 114363102445710) (lf 114363102445710)) (node (lf 7852433461) (lf 7010438369321756573716) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 963882479503720524) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9298086850338686091310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 9298194960918998990938) (lf 16577650839) (lf 16577650839)) (node (lf 3416479) (lf 6936696430122569564182) (lf 3416479) (lf 3416479))) (node (node (lf 6241296397) (lf 1144040757645852677) (lf 6241296397) (lf 6241296397)) (node (lf 4228341815) (lf 837769594302578742) (lf 4228341815) (lf 4228341815)) (node (lf 17114554583) (lf 5903597691702104670220) (lf 17114554583) (lf 17114554583)) (node (lf 3359031) (lf 1044953871141371992) (lf 3359031) (lf 3359031))) (node (node (lf 2751782949) (lf 963882476215304222) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 981886981401952314) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110232232) (lf 7231979437793722482700) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539291) (lf 8117414165925346115632) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155085) (lf 95666437783598) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 1080958476085788716) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353743) (lf 1135024762163740756) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781943) (lf 7010483405318030360596) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 117656670355540) (lf 1237015) (lf 1237015)) (node (lf 101717040857240) (lf 1080959576134516782) (lf 101717040857240) (lf 101717040857240)) (node (lf 123159866572952) (lf 1144037459111116896) (lf 123159866572952) (lf 123159866572952)) (node (lf 3162383) (lf 7674692293861860409366) (lf 3162383) (lf 3162383))) (node (node (lf 2214846489) (lf 810742494416699422) (lf 2214846489) (lf 2214846489)) (node (lf 69823216607263) (lf 1135007169977679926) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101305049) (lf 693636815382560780) (lf 15101305049) (lf 15101305049)) (node (lf 3178821) (lf 8117360113933724549152) (lf 3178821) (lf 3178821))) (node (node (lf 15637749925) (lf 125351037141022) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1144016568390189114) (lf 5973286981) (lf 5973286981)) (node (lf 2072749) (lf 5903633721598635327502) (lf 2072749) (lf 2072749)) (node (lf 3309929) (lf 8117459206319666413624) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p26333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5446cd51319b4a39fc0af8f9ea25f010402182e8a25b14e41e18f54a257004c00a8146a25314e42938c868edb060c0c48a208dcf1b9c3b64741901e1d0281dc423207540f6105903ca083082c820512787061ac23d1c80f0f454496018802f006a3abc7cb81511bbd448e78d912182a2364a88fc0351e3d1cfe0d3873ea23b09d414747eb851e1fac4078758a2370824194903c8e7f19742ca8255040e0ce42d182170fd2209439f51198e9a1dca82cd0590c75445e1228322a22b0e04128511380be018c13250df901e1faa376c81d0dda015223ac47521be0152888c3d508bd443e3f48825106144360988072a21709040ea51098856153a383c8270e0d428610590a0a20f1fd43ed50f5827643d2409c82f102618ea882c3ff09e1146e28d91049847320429b8c22a20b14942908c0ea207035c0845101a202440c618851f191d440e28b85191829440666a8c290a56321a87fc133021943f62438072a1f709d413b8b128ec720943b14a5386760cfc52950f98cba205641288150c751f3640e87cc8dff209c37f50a38ce212f485185b28f531ea437bc8290ded43de09e90f5819a01ca879c0cf00e543b627882b580aa0ad43e750dfa1be1bb2875c7cd21bf20743d550dd8e061cae40e872a829704fc0394149829600640a450c184120cd418650b9823a04ac25f47c1861a1e8428542e185d20b840708131021d1e863bb877d0fbd13063d084550aea15ec26081790f82209438f47a18f421e8c412880f0f821c84260857902f142c633b86b0a13f19d486e4503a1da2ce42818b5121be42c459f45038d9e2cfc3668b4b0bea42e42814b45a1821ac259ac7d909861f5641287c08a0743b459c909f16a6156c59a84990aba2ca421186970be62d14591882b21d620dc3ea8502a1db427c5a98557167e43b43678b50a1db427c8768b528f4b1f943d250f181a201ca831c6990a4e418a876c5f11696155c87650ef8efa1dda876c6d7167d1fd640787f4968b17cc2f78b23168a195435190eb8a4a14c459c8557167d43a612a823aa1cf1a6413b83750611439633d86b0a1c7123c415503d8d3240f2830c69906c6438418585eb20c143861b19038a1bf427c5a9855b166a12642ae8b2908461a5c2fe85f10bfe2c8c5a58a5108ca149c0429098a163147434b85fd0be217fc5918b4b14a2107c23690b0a14b165c85250d38186028a84fd0d3213d437608282c6a1b70f642d950538a66021482950d982aa39b286bc5d904020c1286ac085078610e2869c6c10be22d2a868ceb302a63e7a867c097030605da866c47b08bd432e1428320a193105403950c78932140a862c2b500a92016402882f0f3d430e24c84be8dcf1b9c39d50c18c8a0c6a404c8090bd920b60c18105012e05e236fc6df105942fe41b87d4a123050c190419187ce06423a3c0e1022913e627284be89eb13d403784f884d742443a3426784d601a413350bd820a0dec0e18eeaa177060c77050b98682294285bc5f506b516d62cb85b4a16b0e1435850b3870e1ac2401c6e7100617b2858c0852132125c59650af8bda08e4402882f0e911d0e3ce87e50e851f760fa824104c91b8e37187dca15b20bc3eb50ab8042051a3cdc80f0f3542a6232841d010a10da3a8c4970a3e140a372c6e50ea10e761ce82c08fe720943f950a7841608e217fc2ff0bd942961ec85b4a1471fd440787c28ddf1ab43778238a14317b43ed880f1011427e35c8b50a13b082c13b8310a137125425e50998a06425e21b90958faa20dc3ca4f31814e029403e80c31e61424e3ea9091906e20aa3a6c80f0e991bbe3a6880f10790ad640686ee85570aac32082b4a11f03340ca508d808607d412081d2a117037c06e8648a11309fc18d5087821a1a0408750858be602420c8c67f0321420e26284cd0c914206018813700e5136e2dc840f09b541fe0ce81b29ee73e641fd8fa09ed704fc20d907c9ec73d8c7b981df1ed53d8e0f281eb1ec5136e02184daa0fb010c0fb807281eb036c07a507b81b604dc07a44db83ae008c1f644d789b6135c32450798276062a205c40b08b2124283bc045081e01ca14fc29f05f541d606d82a501e941ce0448601011541c6063818a811300bc044472990521ca2836c04320d941be0f98043033a075a836c1d7001e01ca835c04303ea07623c5c8270f151dbe3b7882f0e3941a6349862b0a0e0c2c3ea862d0dce20ac351462b8d261db43ba86e70dc620ac3ee85050c561a8a833c37720cb025c0bb50518d32107c82886e70eda1f54831c30f20c318e428450518e221e5482881668dc3069c1a286e0a0bf1a54337837d0d59417620c8072a0b71a8c41586e70eda204418485e90c75416640a88250ee1411e06c80faa0871a541bc904b208e1ab2370c5390786196c04285950b4a1fa4370873f0f32410c82bc5eb0871415603384f6891f20dc3b64489891201ac247505388c6107421b503f8b2a197481f50518af610da827c27f056541363408648a0971a541bc833304120c32746c345034e03c47465049820a05d2823c839208b20bc3b75043810a086a820c275061140fe0d385a485ff20bc40242fd85fe01b417e503d84ee0c3a81dc697092e148428150398d2e0c3281bc5130c8e0c8281ac33f010a059a0c8c1d10b81063e0c7806703211766033806d04dd175e2eb80710bb1) (q (ReplayFast.packedGroup 6 0x8fc8dcc6e50bd946de19b862aa36b09dc31546598bce14221a3c659068d1ece25987b30f7d46ce57f8c6f19ee0dec0c2918aa36314542824cbf8c1a417a5a4c105097f139c25f4b338cea19ac66246738ce62c9c5998b49020a0f6426146738ce619d465f51af825a04328d6c27f064146ae3ef86e321de20fc18885e520bd1af635e8d1aa353070c11c4347868e1a8a35bc6b70d8e3472359d1a90d8e1acc67d51a99a3a1adc67b51a78b8616f28d2c37b2315468e63191a18ac632c2873c209066a439a11dc0970c2208ea8cfc64d0cae327a8cec0970c22114a5cdcb9b097d466e082867509f3125427c5199820a430a8cbc563232b126424b8c7aa327041433a84e52185464608286752185463e13b830a8c5718ac185518d8266044a565c37b06ea2b2a8c5c423012e141c8c4c1770ebb1c943ef463b8eba18ea8c3c1f703b1461631e86b0a30704ec181518184fe0aba8bfc315029145f6097810c897b125425e517b8bf20f3a8bcc275061d45de1948209061945d613f8648a2e720d48b8c71702cd0ede1db83caa18f437c2d04ba981e205925b5cb6b1751067e0cf81b096d72dac2ab90c6a1b70ed41f447b789ca196c24a852b078612c421a879b0f6d2dae5d28b6b21b52e6e3e2880a96d72e948b88b85171a17dc5cd85fd16d62dec327849909ce42728b8d0c70ab62ea204fc09f049918ce3d08632a0eb07e40e944bd89ce12f23f2c7e5103d2ea683a8ba8a18f431c5c9516f8dc6202a84ec3c3213945b603e80a0a2d703848b4c1310219459e09f84fe85f7080417d5165884612643eb87f0a2c712f43bbc7d50fb10de61bc87770c654586762915f9e4212ec792515d80fa029a8add08b01f145662e39084a13b147c84e8750a127424c3514f5f9e821a2c7af51578db61c028aac10b0e0e1b728a9c07d21a5454603e80a2a29f148c860514d8a32107c404514784160cdc35190e3061944ce06280a4a2431e8c3ed510b899613f2881c4990a4a43d620f8508a1b71b245d350c78daa2e92860c4972147108c284509d89621ed43ec5099883e141a842c3c30b4141d635f8ba4a0e7082c18843ed81860292081c3b507d90406080810320c71b6436e4751883e1d42828c52720a1416e01e9146905b0da441647c18d321f02377c6950ddd410634b9098906f1a4c82d482f8b2e428a414c41f20c50b8689782e0904f00bc8424825805e41ca411c67121b520760aa91329037054c89048198d32410240bc03922052046021910a901f080487a480d8d324302404c697218d1ff61b9909c8ea31a5c3a847ef826e41d214fc1fd053d0c3634c830c8b4316542d045b38b2e16ca0d5c02b035506b601581ac835300ac0d443c7805a0f1a1e2c02d07890f2601683c8810f009c043410b8072042a084c0390211041e01c810681e700a40794099806e026204ec0370139026e01b809a838f00ec0e341c9807607220e2c03b0389072e01d81ca87b700f41ed43dd807a0f721f0c03d07c10f7e01e83de8e7b20bc39e4797905e1e5a3d9c82f0f651bce41b86f28fcb20dc3f747bd906e1ef23afc8370ebd1c6e41b871a8f0b20343c24735901a1cd23d6c80d0ff91e3e40687ac8f0720743c14733903a1cca385c81d0e151df640e878e8ed31df43b4475d8efa1d723a2c77d0e891c963be87248e331df438c47c58fca1f123dcc7e50f711e763f2879c8e471f9439147178fca1c5a400c80f10111fa641288228eaf20943ab47b5904a1ed23c4c8250fd11de63bc87888fff1de440047d38ef21f4a3d7c7790f5d1e4e3bc87928fc31f843ff47538fc21d4a39bc7e10e6d1cb63f0872c8db720a436d478190521e0236cc8270db11cbe413872e8c77206c31d480b903218ea403c8170c751bce408863a8bdb202c2f646f1900e17b202ac6f300a91bae37880548dd31bac02a46dd8dd20152004c6dd00111b6e36d80088eef1ddc3be88410d5918ce1bc830b0c721a5418685eb0c66179435688390faf20bc3eb850a86131a6418443118d320c42185c69906150c3e34c830e8d471a4c35146ad8d2a1ab2283c6970a0d142e34b850a8a0b1a5c28245098d2e14222d1c5950b4516962ca85a4a1ff010487f50d3807e434a843c041210d1d1e0208746a0ff07cc83f507b806241ea26dc1f909b503d601880f483a7010c0e941d5808607520ebc04303ad076e02181da87db01141f643f1808a0fc21f5c04507d50fa602283e887df01141f741d9808607620d9c0330365023e017808e811700bc04540fb806203ea07bc03101ed029e01f80a6a08f00c4823410f8082043a088c0410221045602081148227010408940a5807e0292050c03f0141028e01f80a2811b00bc0464091805e024207cc03101f10436020810c81fb00c407e41b1806606c20dcc033037106d601981b4836f00cc0db43cd806a0f321e5c03507950f4601a83d0879f00d41e743d3806a0f4a402c8050bd9452e31590388db31b640045147817a451a8a4d119047d451e1fb8474a28b2b9c08289a0a287143c0a4449f960a096468d449d893a127c0125019a0323e3c2ba8f90a03315ec2bc9018a28345047c083ab1eed45061d683af1fa144fe01f8043049544f60d38216a2770eb47bf4453883a118c22951399f4e167c7b451379bc23acc0a88f9ea26b04f40ca5129a25230542918c28a267) (ReplayFast.packedGroup 6 0xb3c09883028207102408146bd833206a22bec3770416419c3b7830c8343068428786bd0a821f8c0c7857d167a0cec0c186a7231515f60d086bd0afa143c2a18c728f7712cc0b587190f7531ce3f185f70bfe1b0c639518b8fc62cf464580f11cfa46f407d504d850a4132832c13901f931ce6518c41169e342c3708ab08d7b0684287857d0d7a15542a98c730d7231c41b8818323b21c8c3e2918b23624194580518ba3162daa639cd1f18e633240c191c70e4647748d88b0306da41928eec18316d647161b49048a34b02140b546bd8afa469435c86bca3630a148d851bd85120c828d2c57d238946760638090a1c304bc0894cdd81820292593c07b028d1d7e3af8754834306842be8b2719c932ae03e814698bb02fc0484b278d7e3382576c37f0c1e1ab22bed1bd15da15042a1850f0ac2157c8938b6b0a2a1f8c2be87b38d4e2d122bec1830afa32c464591a5167a1c7c19d91f48afb438408286750afa31343d98b268fc70d3c8d6457d8cea04141b4857d18222b848ce882d0e4a1e9a2bec4e509f21f1c3ea87250fc605e42be809708c62b52576c1a1030647dc2c1855b0aba320c6558c5d224e2dac1b4810515da42c47708cdd02260f6403783ef1f312bb66558b6b0cea12541c28aed105a1c7c3ea91dca3ef068466886d519c147d63ab91f38cbe47c6175827323df03c414851bd834246f42ab85830ab6157462e8cab030647bc8588cdd07b2449c5b58369020a3e6477083f1004204528f7c1a1237a155c2ad855d18ba32ac1c1838516d62bb4416871f0faa320c5b58675092a47765a48ce0a33f0da48cf51bf86460a2408a51bda37a46fc67c51bda3ba143c8938b6b0abe15843678c71198e46f408286750e3e1f5427c8ca085c70a1417147b389ca125427c865f01e21eca8eec1a119c61b3c66851db8d861b5468e51d9907e06848e38ce31a3e0dc435e85550aa631c466391cd8c1a19b435651c7906a145435c83430c56328a8ded12716d620b458091b5870a42d48d9c64506454696631882d15e50d2e1a5862aa3172ccc6508cc71a362ea624a8b488c57195c351431d850a0e0c18e437984ea0c9c18541a18a020de45d485490b061f643da87db0f36068431585150d4e14040a485f723ba18c619581831e350de60d085152316476428385050bc618c424b8bc706560de25d4c5fd0c5519ce033826c834314545d491db0c562ea42a286730a2a1f6c3cd91a5034146c61c08322a34b17dc35f85ff193e30f45578d07010a0f0c8d1c41f08711ea607884b483431f7c38c818303420c941a787a8834317dc0d04ba9975218aa8cbd0bf0e212ea628085fd0a911ea66518ba9169d19ce31585150f52160c2ad855d224e19ca8a2c0e9094a00740a34673a34a1f7c39287d90faa46545b58369232e0d3c3399144a33f041433a91ea8ce72dac1b4838521620bf4339818305d63e0a8cbd1a50fbe1c948a28b45870a2d123d4d1270f52462e28a9196a21313a42728c9e8f531f7c3928b6b06d2060c0ba81050f52158c65890e18daa33123d4c5010aca19e40c18b6b0a2a42d48d186d5236518ae28a91cd0c561ea48d88bf90fb61f643ef874d0ec61c94877910906c6156c2ae8cc718e2108c8c58b6b21662c04105906721c20e8c11d518b86c609dc0828675061646f41cf82c28f5318ac3d491099a3e1afc68d47a98c56473428a855b0aba331c6388499084614243ed87d90fbe1d343b187d50e4a1ea45b590b316022f560c1918a8f530da4082867509860f541ec8d150cee170485a81bb16020b1404b861102f20ea411e462ba39a14548cf91b10dc620d43d486b917f62efc316862a977f0cb435147a9a39a467c8d887df0e321f643ea87630b0616042bf856b0a2a156c2ae8bbf16d642cc28085150292060c1a181671e463c9478d840306b208445ea9109016e11dc3d4808697ab01d403b80a71c212efe1b491b517aa2efc24c81050cea130c1ea83d917e219dc2e081bb058a0bbc5fb519fa33e1ae48e3519f8a021aac893919ea3db038408751eb85d609cc16151e986da081c11d51b586d246d28f3c20b21c118ae19683630c5547965df84631769449e33d9126a38b471468f518b86da462a8dac32d2369478e1428648a3c315d421a51df80ce03da8eecbc7176a2fac24b841f0cb60f0c25a843900fe057489151dba34a14142ac91948ddf183c37741a18fb21ed43ed90df1946342c62084970cb60f0c25a85a501d603c40d08b4f0cc6413a8ecc5152396328a8ebc67d07ce16ea8eac1a70cba168a8e9c273102947462f58310a36347442ac91952361474628a91a48d7b347c35e8cf8a16719ec85951cf86ee41ca8e6c5010a95465e8d291970a09472e24b8504a37b46f4283519fa33e471a8e4c3c30b49471e3648d1ca38b1b3c67d51c38846184422b51bf8d9233da8d2c5050a0e125c2118c4ca347318c8d28af2a3430c5c324519f96d646842ad855d06d214545b591950a0a1f7c392919f228b468c8a2519f8dc620d41c28b45233e0c943515145a28a46fa8d1d1a3238304148dfc18302e9468e62a81832349468628a854d06d2468c37191a1106a0e145a283250bf21a8c32686551a0d468e28285070932108c36791a2a3431f7c39286cf15e6060c8d2817518c604148d051ab84ee0dd48d551bd8eba05d28ddc097083a))) (q (q (ReplayFast.packedGroup 6 0x6740d8521f8b8241d42dd521d827203d237ac64f0de9486e24c850a837307f40dc5219a206149484948238b2e208a90bc1731c4d4856097810ea427191c2888322a4231864228520f8262044a888d111098540de2889036a41b42fc3a8520784b6085a88ec2f32239480e142831aa3fb1a2425851f990061cea892d0df0fb5437620a83d29ee709cc3794825882a0f323a9c67b0e5709f43244727833a074a37ec37d20911bee13f904f055a04dc07b46f58b961682339c13d0bb7033c0c945d381ca038c32445af80f202fc41245ab8182062a06ac13301a903ce06b80f28b4f0a1c19044f7826a03da268c44d23ed132e1e785f90795120e01380b70db911ee09d80c1219111be15280f8832f10542f98196887f177c205c5ef0bb90f963c9870e84bb1bac3a9825c87c701c40378302877b01b43394007820e001c0e243bb881e0fba14fc13b053d0b9e063913485bf01c413641038cfe07442de40e785ce191416f4049824a035c25d810a808f0fcc0238f79009203447cd83fd1f2e10147d083f71f320ed42d383ce8093011c7bc80491f2e10041fa83fd1f423e647cd8625081601247cb83fd1f360f8c2c28f9c8093011c7bc8103006a10fc7cd83f7080a3e647d0820320ed011e0248f9907ee3e6c0238da507ea3e5c22080cb01ce0f8c7ce83f30b0a187c24942d78882032c00e808a832f169c1e640e787e63e847b9840508023e6c7cb844108f5011e1f18f9d02060fcc0238fa11ee610142008f9b1f2e0ed41e584cb09ee11e41f44047808e3d9c01983e31f3a040c1f981ff01ce3e5c8ec83e7002e0ed4237807281cf0fd40248f9881a7039c32440478206011c2418e7e808f034c023821500fe040c1f980eb226205747c68f1d032e3dbc0cc83bb1f2e449416b8e2900ee08c41de907700e63e6400b83f7079610f47cd43bd87c63e74081804d00a60fcc10285ab1f063e6c14691fd0352437404e42d787c63e7408183f300fa16ac7cd83f71f320ed48fc82d6877701fc07585ae832f040c1f9804303f201cc901912481ab134c08740d39ee601261f18f9d02060fcc26584fa808f0f8c7ce810307e6011c7d08f73080a10047cd8f97076a0f941e5404789a239fc0698f9707fa3e6c0628e2900ee0fd47cc8069042a0f8c7ce8103009a0fcc02383c1010e1bec37a8753032e035c77084d309f5011e0698f9707fa3e6c0628e2900ee08540268049008e014c2e981ab077a1c9c39580d50db21be41dd80868ba7034c7cb83fd1f360fd47cc806907c63e7408183f303323dbc2dc84ff090e177a2d7d20322610ef61fe85af1f35065e1fa8f99009a0124023805307e616741de86d9032e06647b785b903aa176c116861304b91346081848381ee036c78e40d38206034c03a80771c523c740628f9b07ee3e6424184c781b603da241c3f3076a47e403f8e7f226205747c682d787e60ed41e583e31f3a040c27d84ff098e134429f8649062e039c0a742cb85ae0b2c324446f9f320fdc7cd83e5890613fa069c215009a034c21580870dfa1ebc1f2856b09063e6c8fe861d08dd034e1f983cb076a3e6406983f71c5203147cd45af80fe0f8c7ce810307e603dc89885ab8b1613fa069c25300fe024c069843f87c63e742c283e587c63e7408183f309fd0f8e20183f91f363e641f280c51c5210fc22c83e2887f100c7cd83ff087e3e5a1f3c5ad079d0f961ff8f9707f23e642018f9b080e3e841f9843f076a0f9c1e643e3880e3e841ff8f9707f23e641da83f3079a16b47b3859d08063e6c02983eb07ca16bc2dc80cb01a23dbc6d28f79033208c410a81c7240e06aa081c3e302063e741ff8f9707f23e641da84031f36101c7d0806707e60f3c22c83eb0ba61242279c07b01150f9e22c83e587d6174c24643e382063e741ff8f9707f23e641da84031f36101c7d0805307e60f2c1e784790b3a16b42d583e907d63d9c2d7867d0b723dbc0cc83e31cfe04b409b908b1dc23e0c15e81c90e621ca40d6828b01f50f8e0818f9d07fe3e5c2018f9b087a3e7c220815f1b49040e02983f3026604fc09c8ee11f0639fc1f183e709e63e6c1fb83fd080a3e647cb8fa102060f942dc85af1ede0af41e7859d0b5a3d9c1468199241706b4904c1c9240f1cbc39351ff857a06640e444f387c6161427a43e787c60fcc1f38f9b09e63e5c2008fa123fe019c90385850921481e24084f4a3ff04fc7c1806723fd13ce1f183e71f3604fc7c1806707e6436c7b984f323ff47fc24644f387c60f9c7cd8139240d0f9e1f983f707fa3e6486d8f9687c704fc03383f309e60f9c1f1848b1f360fdc1fe8f991f2e11ee1da83ca87cf04e41f38f9708f63e6c903c43d088244c223dc3f709963e621f3c4f3027e3e0c033806d07e610041fa83fd1f423e647cd83e723fe12421f3c3e708f6177a1f1cf8307e6481c1f18f9b23fe124a1f1c3f307ee0ff41f18f98a40f0fcc7d08f7308020f8e1f183cb1f2d47fe31291fea40b01dc04e520387ea3e641fe8f9b07fe3e74265858b09e948067c191ff87563de28fec3f3089a0fdc2018f991f3a0ed48fdc4cb07d147e62d583cea3ef01e405f80a2a3eb07f40d951dd84e60bac14750c9806a43228ecc5ad07a5471e24c8495190d298e531834117d146f63358669171111ce09b82a1060911be237804d08e5462e09b82b298e7) (ReplayFast.packedGroup 6 0x38495c4ff982ba057c7c94ea3a61612ac2578ff89d3f3a7c2548ea2a66b3fbc2558ff0a66704dc263533184fe0d34190532f869a4222996c06900ce0c0a589cb1316a20bac5d54b1385de2c4a995d07900d2460a994c385063d342668d8d090b8e3452993c5cb1a2d3ac62578eb0a64b28bc4e281c313494c8e1c28322a6431d84161531f85120a1407d82fd1d354c760a981571add4c5e28f9316a6370324048531984020c0a98bc65b0b96125c1e1841f0b42449428453159e6e399c0aa8f16a627391c7c9816d1e014c461c09202a1570074855513780aa1ebc238513180d601bc0c54d738a463cda5a9d137226205540ac8d72962b2c545a982eb17593ed619c8fb4a61f1764986c0cd03154c26101826e9efb4c241c883931ef935266a48d470de54c2e8018ea5095a3fea984cfd7072e3e1a58ac2f305de2c52869c24921a60942983c01d01450a1e14392d906454c16982836706d22692982c9c506da2b1a252c01d09494c0e34b849710252c4e1798b128b6b0c0c15844a1818609ba0e7c7f50b69009614291b10936050c25082e1039e00927f5cfeb1d2e12b47f35301883e17b440090ef0fb620a297fd2d923e94bf63b987750e821c5c10c83af02cd4bee03d808ea3eb09fc97d80db209e47d415752fb84fe1bec0d9806d03fa03dc15752f98e9a1d9297bc6c90d72329a97ad15d06414bce06c810ea5db184412a820725d94bc61298626a5df00cc031803100c20c0c155518ba3160ab21dcc02307720a0a976c423237346e411d45a7a5b2169a975c33904aa081c89e5207834e0824903440f881e0fa2962c60f012e4b1435652d98036007c0a351f984ae081c8fc8218a1fb121487e4c938b96324a8ddc6112375040601c81008ba31a242e843c587fe0f12939c13724e52d2633a8b48a083107c8204f31807e3cc2935c40725b140de2869036975319d45d451b78a5246da84ec65b21391e160208784816b02d49355271816249c2936c11f24d9021e058808688f7081423d443f883610fa35bc6cb0d6d4b7e09992dea5d3116c89943eb881e0faa0dac1ff036949e609e9278a53307e494c46bd83be1af2237c13708dd208e3048822a40b02ac902434b8a760d2a40bc119102d20460fa88108ffb1a643fe47ef80621fba611c07918451c9e0f98726a44b04d4263521f8812489286dc40921b541fe019907e850719dc90f428185060a02973c1511d3544763ba86e30a11194e329911ca5cb323c971c6c919194b8633f85c0829708040a546258832189410185e0a5bf135408852dd826e03f41539274a20b100c05e86dc8f5b032c04845d187fe18642ba85d1220a1eb43e752db833206aa1f5c5b907d54766062845b22a116b620a91d8836b16b40da52d983e204ac37652d781924afa96ac0c322d94b4e065844309e54ad62c88672a4ff032c95a505d840641728fdc0cb24fd0a061408024876b0ed48fd50f3818a122a3c2c12f21e50f163c283c48b6719e435844518bd617943d187f508a218642d952d1883a10d2967c13503154b365bc855d172d4b2e35d8cf8a5931bf439288419082417a962d2c502ed4b1e0609150a58b1c8c41f40df826a03dc26380df0a254b0e00e80210942051428952c1818e4afe03d8088a577147495d4c81990214ec66a4c0f8a7a14ec60752bd8c0202242254fb5834e3ed2417c3d90b8e20ba95dc5290a46323a95cc131059e043295bd0c50f9e13ba95ac4410119034e07480d2a56701b4034818a89a313441ed52b18f260152957c50f0a914ab62b5818ea557160c0c752a988b64a9e06280a2a54b161c0c752a38b1a04f427f52a187ca0f7294fc50f0a954a7600c80888f0b1e14276529b8b76075a94cc5b903ad4a5e287854ea52b031c949c447011504fe09f841b09f54a46063808aa51f1e2c1ee84b902254a361da840907954a2e220848aa51342cc858922304914a1e1028072a50b01dc055809aa507174c0875281827e0c0a16cc2d905ba192293fc44101150b2616882c90c9141de0ff9076a4fb315c3648c58a4f71b246705279882e164427e526381b6498a93bc00b002601ca93ad08b01ed47ee20b845923f549ce07c8299054e192283dc2a120f50f9e20a83e6a44307cc9105271889e026a937c06900e2023400e83ca810f01dc2178086a20304cc8f64c23817e022240cc02f018e01ca298c32706c2206228dc51b2202308c29685311819146e28d9100a25344a429d85290a7a3032936c4bb021149ae10a8086a4d304cc267810ea4cf1364072810ea4cb038487f5263827203da930c45d07d141560359054a4bf006c050525d83be06640d6525b88ba454292cc40908ba436a82ec0d120b9495e01683ff21894956208843d0795206e40d8d669927172464952538232035c0835251817e493e03c80a0a49b04b406c80f6a3170bf48c58302a497004c02b808aa49301a40338304a48f01bc0388304a48b04bc0c55243826a03f2920c30b02ca1c5c3ba4c9d992e171464e523f81b603ea91ec0ab21892c461778b10a477123c3aa52398d7e30ca91bc5eb0a1148d624c8504a4671f8437543cd88220f328edc6d723b548c609b80fca45f19742cf828ea0b7113c82d522d8fbe43bc185522b8846141a914c6c119fd0ad615a84eca44f103c2ee5225876a0f3a3c2c7850f9d488e0fb81d6a443)) (q (ReplayFast.packedGroup 6 0x30644f182ef09ce4f3266ac27f0cc61922579ccd515e533ce3a6938295e72bcc9ed4af7981e14e46184af3a7ae298c579855115a633cc27a8dd9274e1b246188af704aa14e49ad4dd984fe0bf45889335263d33ce2af854695e7063c2a88a6f153e262429b81831f252b4e531854715a62bcc19f93b10cc630cc18e867b27192bce531912715e630ce35f8aa095e74f5c5318547050a4244893808f15e61afc6194a0b89ea02146ec8da309ce060c5054c3389ea30cc65b808509ce3762579d3d70a8e298c569912709361a043308af318cf1afc6198cf30dc22d0a569cc6719aa2b4a633c6c9153d2b4e53193d727b64c4418e838325f615446338ad30a724daa569cad306da278a633c18f0aa240347c68c0f0ed9298e35f8a6298c74cb40484af389361a045794b41806600c41594af38cc61caa531c6d316821b4c5318af318c617dc369854727ae194434c85f115362e4c6168ced04ee446c1e18685092a157c6584af394c61b4c859899d15e6318e2f88be495e7151c2b085f70da64f5c2f88ac98d322a6c6168ced143a2bcc6318209083a165412a8ac894c71b242a393d70ca2298c6188be9153e1a64104855f09ea32d424a84e71aa64ddc5cb90b3159e288457b856104aa319c20e8ac98c2246e24cec99d159138e609692f28a8f1afc2a34b1fa7ae194458f93ad16cd351e7bc8ef102da38e266ac33f27a5151e369854716834f6c32cc5f119f5151e2a393d90da64d6418385f10cb1151e9ec86c927524d649eb86510a36151c66a8b41224e1a5c24b82f305fa2e5c6a391d327c31f643a853d9a6b24f649efc34f0fc6198c97fc5f70bfe4bfa9ecc6c927524d649eb851b0a8e4f3c66a85f50d92449c5cb827f27ae2a7c9ec8af7070a4c8c0c792fb010a36b41cd8de0a7b309541038a210ea21f6c3ec874d0faa4e0c5d48c670ac632d28f4c25523d142be2cb860b038642ba9e9c343153d4ea69eb86d30d9230b42f88c308d0b16543b9877121be205434285a0a6cf170c3485359a6b217c49e985ff0be24f5c3698a9b19a24ea46165359a6b24f6c9b386c9172e33549df8be8a6cf0c949b34a3f947e2a6c12a8af2a6b34d649ed5367a7ae1b248598c3119aa2fa457b8acf26cd4d669ac93cea7ab0d0c1958be8a6b34d642fa8a63a7b2298a9acd3d70a3619449ea86c9172e33545f4849726b14f5633d935127ae151c28d900d070e1b246188cd517d24d9c57b53bf8656194424b93d4a7771a6482293baa3c7063c0c180f1277d198633091e2a7bb0cb41938b40a7b71afc3648d0084cb07d413253d9865a0ca454f4ac995920db44e84f738d922fa259ec6c919690b7e03582de8cb3194459e8cd117ca0cec34b84970a46449c5c991f10eaa42fc32c8f72a7af1b242f986d30bfa33e29eac52326b14f4e3698be4a7a316549bb53cf8d921b4c67c53cd820a060c0c793bd9dca483c7c3535186ba1ac267ac66906c61a645a08af718ce0bcc13a93bd041614c430880970e9220843b8823f0d224d440dd85c30b7a33d29e5d1f1092a139c3aa8d431a8a3dca3aec52323961d7486753c98a46472a9e3c1831e314f160c1857ca787082c99e53c18abe282a9dfcf8724623a1a9ded0450d320c9c13a836327774e4c409499d86c20d8c4ce53b98f42472a99dd33b04754ede7288f0902da3e7a99ed14f276a4cf43ef83a30e4a419a9dac42306c61f029d9c41107a528fe12d8259147d4ec619f833b14994e7e1a7939ea6b31a64335835f04ee4d649b653af82ba36329d6c66b04e618ec8f853ab86a20c6a9d4c5390ea21f6c3ef87410e3243bc9b74aad954a171c55653a7870a0c6a7b9c66b1ee54e9628b90c0a747104c1e9511d84120ca41b1911ca743420c27a539f870a4222588c2f31621427624b909ca69b12549a644bf892a12fa4d3c361134d376e2178ddaa73b165c304842310014e6e0dd85bca733081c12a9344a72f060c0b3483784ee195c41b5395880e4ada9a4d349061d4e4e2f48637061120de24a8836863f0c8c18f827f06b54e4629091caa71f1014376538ba7163e7a9c6c51123c54e2e18a8f92a7130f0c968538781e222ba9c2c611100120de33a88368e6b010c02285c0838b071439a870ca7070db411d4165830605929c0c383265d4dfe014802d09694d462cb9350a6fb422c07d537b8f721d6a9bcc46525a14dde34c8277223619d482c46158786196c2ca841f0a3e437c3cd8801210a185421a537586c24dce105830ca6e312b47d7536f865608249a2832b010a45dc1cb8166a6db0d7c8c7536b810a376a9b4c32b06c24d9e105911ca6cb12c43dc880aa6c7126c32451a38a3e468a9b0d20d0fcd4d6e042935a8deb0f0c37a4653864e194a6e5cdcb085a371a9afc06f00da1782984c0c926110b4616892dca6bb1d448cb8168a6b73f7c98d8ddaa6b34c2c9abc7710a124d562f38814a6a7176498c53518ce220528d3c1bb234d4d3e33b85bca69b139c259530b8d321f643ef881521de17a41884ea3a2ca208a74fcea31d3e4c2a252c4a5029d447624b851f083e447481c534b803a00840a244bf8cd212fa567cacf13ae0d844d24acf86c60db456753498c6e20028e9c66b23a54d1e9249078a68b021410c534380da019c13253419d5a376c0a88f92a67f139c667533d8476453c99dd0ad0e914ce61008264a66f) (ReplayFast.packedGroup 6 0x170c2e385bb1a312bce03485e08fd747540d387ea85831b241604adf95d62bf41ec8ade8ecf4dec5b342c1a28e0b042ab87668f8b154c66742c18d7e1f1457985f10582344429c832b0bf62d2455b42c18d7e1f142f882c122362c7e2fa8ab695e71f1457986bf0be2311a3e2c76715e61afc33582770d3243ec8b886d50a72151c2fb87c5100e12542a986d319911d9e364914723522c7c9df855b0ecd46e617782c2a35317c49df90f506564efc57986d3184a14e47eb8b49841202145a44ce58ab6451a58fc6bf163e4efc2f88cea96934bf488d4b1f8d7e4efc65847c58da6342a3b8c5210a6e30923b3ccaf05de28646788375092a19ac13b82c30ece1f145a446858da6331a160c6bf15e6311c1e1835f05de194433582770d321dcc3b8868521be1d8c24a908515920b0466785c3163e3462658c6d319c9201e328859519620f0c40351718da631025a7c6d3169d456624b85211fe52086822903c901719dc2dd44b1892e19442ca930310161bcc41087b90eaa1a4491784b0a1f71b4c68f4af3a28e1b242fe8af30ca219ac13b855b277e155c50c8caf19e20dd4177832b092a43ea579c6bf0bfa194451d837504ee19ac5798ceb0aa6333c24a81050cd609dc177832b21f520563ec87df102a43bc2f4830ea28f1b542a350fba7764c8287ac6d319c5439e3698a32963b14e42918b1ca1c714e459250c78a7614e460f504d80de4132861c373134141661e19058a123019c245505988c64b42826c06709190c2e13b83750615201620e88048f4b16f42dd81bb07aa08fc22a87a50e9d393e7ce816d1c9d3fce1ba8b989faf17fc5484f738656463a6a2d045215a35126ecc4e918fd35663c983da9a8b47442854d438d3208244004d019a02058c0ad8da49a033e7c0ab8de095e71a64328849715e533d60828a8a99e328640828cae887f081421f4ced8a8e322a66ac5c9104532de29390f4900f201c34490c6996b45c43ba46e78dce4d12658c59507864d92633ce7f02b63a9a631c345040e095c9a24c338a76451a569c523092e19ac2738ad28433082c199808504ae0c24373821895e7148c9858af2944719445114c198cd6139c8cc4b9984ee1a5c54f8af3a6ae2bca19ac33521ce438c3514b8186961db44154b678ca24d3259ec27f0566036c37d4b318d664b2c6804b1f8cfa4e6a148c52305212c5e00f814495ef174c08a41cf839e1f0a41bc53b066e20da359c6c50d651a1e105868695e748dc1884ad3820a430c3bb8504959319448ac41d983f20762550c37504ee1a6424b8a9f0a16179e2f585e720b20c4254fc37504ee4c2a542c33304124d22537c07b2521296613a8209034e0c3c91d8292887702141e190df0f361d04842843b268a170c23092f0949b126c8264a23878647f484249d18cc61aa2073d07f01cd267604982508f771a648e7930b0ee24d5428546878c22107440144b388464e12148c49701e2194413a8331052214242f585e720b20c3a148c2750ca21f643ef86e30f6a1d5c87784b305220c3c34385e910151db685f91ca8cb3123c18745478cb217fc3b687bb16220bf4364854727ae2bcc27a8cb509ce154457b90028f7719643dd85ff224e4f6a3ddc7bb18c62f44273876d162e0bcc27a91e313a11eee32c87bb0bfe4f6a3ddc6c918c61eec4ce85ff0cb126763b68b110ca24f745cb90fb237a32d41af849527761d84161810514411eee63186590a8e19ec85985610bfe1eea4c4c32b27891eee364876d0ca232d4510849509ce33d23b6c6590bfe19642a393d70eda0d340c7855115ee2bcc27a8b3d09ce407c1d38fae8edb3dcc9eb8af727aa15443b686510d321eec27a86c9172e46f465a8277092a139c6ac88150ee24db23ddcaf30a8d1db632c85ff27b619642ff86592702151c9eb85fb0aa24b0c1e886c9031e15446188cf10eda14e4330c3c31f4d19663dd899d0cc22c4417e8659064a19444c484f50d7e2d0c65b93cb173126264ce865906b6151c36986bf16cd1eee4ce86610cb20c942a393d70ca21eec5378a59149a14e48f880f10eb61ee42af934d15091eee4ce866116220bf432c83250a8e4f5c328855f09ea1eec24a84e71a8a350c58f80851b9a4c6c8ce8fd7075e3e1a3ddcb8118322cc4042853923e203c43ad93c10e2e060c0b546618cb226741aa86610d7e449c5504661953e19844ce8659064a19445648989010a14e424a84e70d7e2d0c51180f103061eea564d3d724712a7e32c899d224e0d52330c5470abe30cc2a38659133a0d6c1aa855f0d02126c33093d718cd2a6e97d8512933b19443698c63153e19641a7899d0bee17c46588a9b17ca2e4c676849527a126769eb85470da61afc54f8659069e17dc2f88cfb17ca42cc2b0899d15912a7e63184f50d9219649eb835927b615446188a9f196a449c042853909ce2e5c6f582ef15a5318e35f86d30a8e2bcc5b3c5f10abe33ea579c55f27b52b4e631900294c719e4324480da1c62032505cf7d1fe5278e10382552351262635f8cb68cb32bcc4c486d30d7e19624c4caf315a6298c2a389e32762282c27a8989067e278a505c49b0cf233524f1c54715a64f5c2af8b67031e278c6ec82fd22824c6c5054dd995a6278c0c78af314c64f5c3f192fb14152d9e2a38ad30abe13d44c4ca59150a0bbc27393cd1311278e27a93d716ce)))) (q (q (ReplayFast.packedGroup 6 0x2c142028d21194a32742ae8cfc993b125c28b85050fbe43bc19591e69897198c6738b3b12e22c1440084051a423294625855b19fa32742b18c74993b061c04b91892749312e59d866312e22c1440084051a42329431e8ccb0d620e0c5d58105189633f42ae8c75012e060c0bc871d215a453a625c51723261efc85691ca9677198c51b49718cc625c451b4aa18cea2a824b8c66312e22ff440084051a42329451385950c962cec2ab855f19fa332c27a8185092a13945cd8bab070e063c7ce4b3b97fa32946738523092e14143ef90ef21663dcc5d549718cc61014690896d8c7a42d2400c663080a348431e93508ebb125c1e1851f096910163318c4b0d2a329419a8a270b2a192c64e8c430786101467385391002155463a860d083a200c3ca8439010a1d72400c6c319f910166528c4312e225b4309841f0a3e125c1e186950b2a2c6c3a8909d0fb61f6486f879b10021ed48428439086a181c25a81eb080a02dc0928b3a993b17cc19a4c6b8be6310a625c663194a0cd4513875d146e17ac2f98c4303060cfc1e18539010a059c21c879b0e292efe2fa83348ebb17d455941cf839e130a296c4e519950cd619a86b9066a198c3608d1a866b1d7419a8c4b0eba14b45df8bef8d9a33da5dfc55d18d51ede2ae856119a514b6367875c866b0cd465e8a30866b1d74635864b0c7a0cd465e8c9f17ee14b4670852120761f7c3718725106a42d43518aff012e46141ae83a702ed14b665e875d18d6155c5f743358eba192c65d83350a4240ec3718835177d0cd665d8c9d0eba1edc635864b197a2dac67085570c0233dc557852d066932ee65d875c993b289c3ae869318d6165464e8cbd193e33dc2ab90b319c22bfc81d84230c22428265ec6cd0eb932763ae8c9d0d96327a64ec75d0c9632743658aff06ee30ca64ed0b318d52e6e34c8277020a19d45cd4b998ac231d23aec66317321d746734b998cc6346c635855717311d763318ca51a3628dc6358c9d160a0db465e875d18e932f62ae8b98993b198c652864b0c7a42d48598bfd17562a8433a8ccb0ab62e623dbcc6b144e198c64e8ca51a36310c1e18cbd18ea119420e87b719ce147c3a8909526f11ede2af855719961edc67e4cbd997a107c2b08ce6997b346c2ae856319fa332c23687b6993b327465dc6cd193d32763668c9d144e31ac61e8ce10a6e32ec419879b0ac231bc82c855719ed32ee29b864b19730d0c3514c9d944e192c24b85210d9a30f41e187510fb61f64371879b0f6a20d48d184b502ba1a8a64cc55d180d324e29b9085221e1a8a635c6631a3a1b346904c4b8d9a31ba5f7c6cf19ed2e6636b8cfc944f19945138bef1732335c35c86cf1a1e155c677480d901a0d2a5ccc66517de289c5cc8b9d8d72343a5c0c52117012e66513866517de2e64634855d0d9e33ba5ccca270cca2fbc64b8521092e192c31e84230d620d7481d87db0dc61d343d188350d9e33bc2ad8cb9144a312c57c8387216a2e745f686751731312e5f78a270cca192c31e8611012e115c1ea83d91a0617040dd823d074a1a8a5f7c6c9144d2e7e3ed87a323852bee29f8512944f19943318d0d1932451c33286631a1a289c35f8d10944f198c3328c990c7a15746358b9f17de42d457d8a270aae33648a787df0e4a30ae1b690ce973f198c3328a270cc6199464c8d0d05822e7c8598afb0aba31ac10583770ab6155c65d8cd9092a4cf25facc9319392fce6268c4f0b96312a5f8ca9f0a1517262e485c51a192f8e5f18bf50d922fca5f1cbe30be22fc25f1c6d317e5084e109843897b7118c20e87b6969f1d443ed879b083e0f0c8f0909c967748cc2e74b1b8ea244948d4426f819a09ba54bc419250d2a3629380852081201e29491d28e671e8c22b40078e161ccc00347eb80ee02623b3c21d24411d6e8e48cfd0d7233fa379c13501e918ee047809125f64c6c8ce801900ce03e498a44b19b42057c73d4271820a3bd20b5c16b163617c45a7416b84e62c6c1388651056e0bf41778b490cd61b542a38767096205ac2fb832523de1d5431d84970a46352231dc3250de61fac31d8351100e2f6a379ccdb0aa632f231dca8d0aa62a5a0b5c273064a14542a2854101e247bc3aa875b0e2e18ec5f18c2b06a22a5c042816b0306286a31dc697092e18ec379923f1a5d12c658d85f70d1209c43b386d50a8e1b4c139832505de19ac59d8cc91a16154c65886970a4612c259dc5f116351d9e1398271064a19441778b3b01e21d9c8f74b3b963614e42fe85f122e12c6e138835b0d9217d487d463b892e1a5c07892371a5218ea403c55317c509c613882b705fa0bbc5a486c918022d5419d80f11d36037607d923f01ba0c82138cb4923fa2c6c917842b056e0bf4177880704e217fc52a91e3067e4742403d1fd245e0adc17e82ef0cd6201c19f85ff14a9201e21590e31fe235047f785470a8217dc59d8b47092e201a7f7c56b09d606247f78f81226a01ac9515237867647ba8fec2b705fa47f2917c2b705fa47f42fe8b24a3fb0bbc19d80f11d3648fc79d51f1869e27428f1d2fb064145be34b914d093245ba8e9c499214547460428dc2a133149c84c4b498d7e0b048e88b491951474616092f6969317c45a451c98daa4f6a8dec33f27313fe60a88ff8a353196c8e450858cb6421223dc03f08f52d263698ca295fb) (q (ReplayFast.packedGroup 6 0x198c3bb8c388f7b289c19a84b70546198c4df855d097e2b7432588070be63022325d0e70c961b4c638464b892a139c3e387bd0c951f1e304882e8f7b108c85990b1224e0d743698bf91602082c3c483a70f81192e3698d14897f0cd436482a30c7a157419a84b7137e198c3698a23216a192c5b590e718e22c0408284bf0f8e1c94416464b8cc60a8c31e90b5260a157425b8335144e155c57e880715b20cd433182ef0c9617cc4f4464b8c7a0cd44df8669096e139c51386630c9604148c887c70f7a1da440f82c50d2206ec2e185c70be616f461c4afd8cc64c1425b89bf092a0cd433484e70972289c325863d143231845788b9119e22ea430882ef0f8e1ef44178769103e337c16291a70d21288e19a82a3096e26fc24a84e7144e1654331864b0aae288c50c8be117362e42511c6d3100a201c5118ad98be62dba511c2c10be62ee24dfc3350cc626fc56e8685066a12dc33189bf15ba0a8c36a8547144e155c65788070be6307a4dfc2a3096e339419a496d939e0b044df47b98f722e22402cba705822fe23dcc2c117b11af60cc92090d791e761b692ec896f2b7425b46878d0e142a259c42309661dcc3ed87998f72473a25bc6630f3a2b9425b8bcb140e0ddc10587990546155c2ad8c8718fe15748e38c51276a108c3c4850b07464cea3cec7990546155c33182a30f3212dc19a864b100a31443ce866b190e108c5e58a070ab631fc8e38bf0900b0a8c2ae87988fdb0ddc0c387888f33198c3cc47c58b2a201422947b98c72142a3ced0b316fd1e2621190670e3a42b4822850b0c7241ca25bc2a3066a198c25b8add0aae1e223ccc3350f131b5464744b7866a1b2425b46878fbe15f6392817a896f0a8c19a8663190e12dc57286d5191e156c2ae8a0718fe314461591c708461f5c38e44b792da0a8e151857d0cc64bdc65442a3866a1b2415142a7812e2e7c86042a38afa198c1538c79054633ac2aa84b68547198c2be82a3066a289c87d85f3188e12f69b09084854f198c2be84bd1a3e289c19a82a719d6201c2f98c46854f198c2be84bd1a3e17cc331857d097a347c1518a27188e42143f382a71802198c2be848f14762c7c1b191768ccb1a6434342a78546289c2be8663188e42143f6879d083a14e486a82a7156e143c99844bd8afa198c19a861321f512de19a8663239112d636c80830db90a8e56e82a2894f19a425e42a3866a15f43318ca90546151c21cc6d506690a8e2be8663066a289c2e58d1f195217cc623863d094e199457e921f08720a8a253ca270afa198c19a85cb1a3e12046238ca90a72289c2be866319521204623847f18f211849c487990f6a1e2419a8a230afa198c6548497092a1f1467544398cc615f42fa833f156d0a8e51383350b96170c1e1842b0afa198c56e8d1f0c4e17d455b931b010a3754151868b1b8d0a9e3258a27066a0f0c84287ed0f3a4de49c4841d08721ee4215866515b2437486a84a70d1a0a9c7fd84b50546057480944a78c96289c84287ed0f720f0c2be8663096e05746498b1f1a3d0a9e19a868d094e3fec1538eb495b31134816921f07a20f4c817801d00d6113c0518e568eef15f43bb83350cc61b24623477795ba1ddc19a8663182a2ee48a382c116de156c60f8557216642c42ae849518522b641ae8c09278627a23bbc57d066a198c56e8c47182a2e645df8c291866156c60f91270aba27a45b78c0918321ddc8604c338cc62b7419a914718292efe2be866315ba305419a91470aae311a5ccc57d0cc62b746238c15066a2e642978b3a9733198c8944b3b8aae151a56ec6c9066906060c0808302cd25c60c19034906f13ac2a348078ea242743ed868921be4212390c6bb194115f635f833489f30ddc18644058b06144a109c5eb04250cd620286b909f2101419a83430afa289c20284f9194e14ec32586a310661e6c19a83c30bea2ad421d808520ad15f62f98c4489f3101439086cf0afa13e4400ccd30ac23192390c4f9144e101419a864b0e4220042f98c2f0a6e0f0c20e83430d4620cc3cd84390bea021454e48018d9e1012259c20b096515f62be84f9080a2efc3678a9c8e4313e439084048afb13e4202857d0e431b3c646457d9702101227cc64b080a155c2ae857d030613e236fd03b0a42424a2beca0513e6285c81d85210dc620d465c44f98c7a1ac41ae855d0aae156c202864b09f242d485987210afa313c62b8bc115422dda2bec7210dbe1c74856857d100e31f2390ccad190a2f7c41b8b8e8dbf108c36f8529066e41a236fcbd720922d7a27cc63d0d620d742ae85570ab6101432584f90dbe2b8c5748aef207614843ef86e30e4a20d40ba86a3020a0cdc562912715991b7e04b863d0d620d742ab855b080a192c36f8c7d0afa1c7486746df82ee1c74856857d100e32122bec6df0a7632e227ccc4f18be315c56e84970a422e04619850514f22f043ef93810e4a41245bb44058cc610146908c4b0aae198c2be8bfd18962cec4b88b05100210146908ca50c7a33f40c3872119961ac41c18bab0cea041427c87c70e4a05e404b8b988e43198c62584050abe34822bec66312e22c146258b3b1002101469085610aae31d467e81870416419c2be87210e9a0e9411d4c4b8cc6339c59d8c4b17fa25c4582820b194a125c4008c9d267a31d264ec66318962ff46738b3b12e2) (ReplayFast.packedGroup 6 0x8f668e839f17ee1d146629127174a2ccc11e8aff01ea28c48938ba5020a0e1410c8ce1093242c42ae8d1318de108c1ec8b350a1508f65188745198a03d468e839f17ee449c5d2810516660a9c3bb823c854f03d468e839f17ee449c5d28c9f045a28c410c8ce10376070c68986770aba170463783d50c220ca415385211a3508f6518836d224e2e9411e823704aa2abc2f287d90fbe1d8c3928179858a0ea40bc45e5993e03d410c8ce10bfe4e4468d423d94621d2c3a787630e460b141d68178846f08f42f282368eef025c2ae8c6e8e8b03d42ad8d1c873f347451880f5043233841b1839f174a43941c38aff0aba31bc0c1878887470d8c3c4842304164ed428583a319e61f6a1cfca3106c603d410c8ce11a3a09dc2ad855d198a2ccc6378499020a108c6a2871d0ec2142c0ba82c30fbe0e7c877918e8473182c11c432995fe17dc68385fd187a0ca410c8ce1083e165434b85ed840e17b43a291bc84331ddc2a082191a351dde2ab8d1d14620dc410c8d1b0bfe155c68e8553198a155463791cd107a2abc51882191a3619b430687b717ee47c45a585f71a0e19740d3834510761d5c3a092eb23ba2bfc5d291b10702050c3bb47b7a0860ca23bbcaaf0aae34742aa8c6f0c1a154c662866d21be1fd48ea85c30206344c85281bb21a51bc60788eb48433155c10c43298bfe2aba184c42323a6448422b42198d72347207ac9bf0c9633f44e692290de233dc194830915ea18143258cfd01ea2f9c34c85fd0bfe30bc54e8219010a18dc40091f88653192c67e80f517ce0ccc19446f18c9617c467e4309903e334c2af8cb321662e5418487232382287a325c64b172a1ddc57a90b30de11dde50f80f517ce207c18487230de21edc632818320cd192e50f864b103e334c18487230eee33fc2af91c11965288e3388a2295bb0cc48bc482d841608ec88c9038903f0c2437193c9191913e610584f88f7712643dd430986122b7467e4309903e33dc184922886e70d8c1bc43298bfe2a72184c3730eea03d45f385ff153a0824194830886e703d45f3832b01ea2f9c1b980f517ce09dc5ca882d19fe1dd4859937315e9200620f841d100120b6416881f8bea207a56ec0f517ce1dd41968add26ea2bd256ec0f517ce0cb434d875b21662e541858a1e944f195429286a2903f1dd454e80f517ce446c5ca881f15ea42cc67f904b143d207e3ba80f517ce0ca49ba437386c6287a11cc373207a070c88c82388603081418047bd83fe06ca1a5d34301f903d61a58b9501ea289c59f40f58f7a063c50f80f5103e2a7413f932315ea060c12a8f1704ce17cc07a881f153a30bc98d80851b19289e17e82eb031e287c07a93c68f7b289c67f434b903e2a7407a91b115ea095450f89bf031e060c1a58cf704ce3de41c192288a0f107c283434b81ea0a1419183830be21d6a07ac81f153a287c07a8315031e060c19f834b172a0e0456e8af486970d2c669881f153a0cfc50f8183031e26fc15b87bd19fe143c9c586c119ee17cc2f88c2f0a7a33f23dec34b19a6207c54e833f031e03d418a8141070a1ef25ccce5d02da37da59dd173068d03d659d8cff143e26fc40f8a9d031e060c19f8f8d0d7233f41a785f101e91c5e38b883496770d2c6698a1f137e157c6599127172a1d1c0828a1f031e42ea07ac34b19a6207c54e8b3f068a33dc50f89bf031e060c12d8f8d1ef20d6c96b85d91b4a03d40428b530a8630ba58fce431f1a05b477e4afd85460acc15781fd23051ef654e8af504aa287c3de8afd22da4b54996914095fb2bf495c810d2686450257ec3ad15b24cb499c8eef02da38da56cce3d02da3bca3deca9d15ea09545ca8a1f1eee4d0c96a810d1c4e3b7c04b87bc86972b6467f881f153a0cfc1a58315070a287c0c78af503062b7612a8f7704ce4b5c6d180850be630ba1a5c34b19fa17c456c8cff15ba19ec5ca834b19fa207c54e833f137e33dc12d8afd1fba0d3c59f82fd05d63f4a57ecad919fe2b7433d8b95069633f44df881f04ce4b5c2ec9353273e03d48478b3f05d6371474e81511f052b7656c86b119fd0d2e56c8cff0d62207c54e8add0dc620d41a58c8c95bb19e465984990a52141256cc6ab144f1d6c36089cd8be233da4dfc9bf19fe0dc450f45078a4e141c8cb9034937f26fc57a90b31399288e30490a4939b2e541b48a1e937f0db450f49bd810a069c6d9482f8cbe03c4149464b86e233fc1b683690c9520b63608cf6903f17d42ff8bef19f91ef663281050ac632ca3bbc6ab0de31a6c3ad430986121bc41af8b948de342cc1b08af48cc718241ec85970de20bfc3f9879f2422208a325caf521662e522dac2a3006600c415844b78546018c019803100c216d221cc9cd058226f219ac2a3055a4b7415942a3854612dc19a864b228d0a8e25b83350546198c21c8add0eee31842ae91468eef12dc19a82a30daa2cea21ccadd08711af675584af202112fe71681731dc910e635e84b7066a0a8c33184390a8e12fc2ab912717c11af619a84b7228e0cd425b89bf0546289c331863d051612fc3bb86b106ba1af23bbc55721e91af685982c10d32139c24a85950aae286457880970c22082c3e385f31852107433291bb05fe1f9c3a491a9210a43a40f586bc8c972b7415184bf0aba12dc4df8495066a139c51386630c96201c3de87c70be6))) (q (q (ReplayFast.packedGroup 6 0x226644c88a705d6231244cc2ef05e6226245cd22d0a0922d67d393711d1122ce1e180851b75218689c8fb082d705ac425c9750a861b4c2f8896883270bcc74f416b82d6064c006800b0289064e0b58193119a212c48286d51219212e85988b904ee24343358061001a01942ad811109f623fc4258375020a155c48184991daa35143469320832742cc0c9886111aa231407a855b1246216433a88b312de195c8ac8557126d22ce2fb8557129e24dc32d8aa090c3064c8598061006200d403285470ab613ec45982c11176139c3648861118e155c45f909d1ea639cc45a84af0a8a3d72459c061001a044445988cf108e139c0828ed483270184032856b09fe1b542b5806100be00c401a819310b2061c78f88af9e4a12b4731486190c20b0446885f711ad218646085f7118d16d613e85b482d705ac8da816b224e0e14030805f00c60194858906d04a2017c006800b19561584051416b82d64c44430834f0a8521864ba891300c2018c4578305270e0bcc030805f006221840c581831cf505ae48988cb12ea05ac4ba88cb096e2d2413f88da966b1654401873b22792cce34082a304fa4d8a598c14723612bfe151827d16812bd6013803724792b461b8836315a12bb683282a324e914d629a92bb19012abe35c86bf16a12a762c4818e85db4a8440b41998332013402587370e5a1f840e4925d05da17320e2c1c5020d28c61fb90c48fe7030c3f94a1f840a43224e6c40308e243ac27649bf840a42024cec68905fd176e2c485da92c7161c89a496192c230242948c0292c3149c29e8c60908304bc8f6483f80de03da41dc52513f514de28f85371431207e09c841709f920265f18bd707b22f02400c57501e9176e09a85da8887110c3d647f789da20dc27747f3848a45b23f8c0c720f11f3606090788f6f02dc37447a5826a4c323cfc03f008609423bec36906be27623bbd11706b11db606092ce8ed30c541ab466f86860cec5aa4005800a15ac33746b38d6632a23add27701111d2e3648c448e8b1b245ff473d94761cd63648a388e4304ec98646fd83f20752377c6d301e91b960fd81b28c1f183c07a46b78d6e15ec2bc90308da31b5436b82fe8d6f3ebc2ba8fac8d671b346514005800a43ec69040058d9a1b2400246ad8e423292337c66f0d661ab4598466f8cde03d2356c6d11a3d19be35b8d208c671db4388460f8a8e3242303c75b0d8647243678d208a6b14d495d852f190d17962a380f48bc71cf43a445d58a8e24122a1c9750d9225e2295c6bf0d7225ba285c25504b62232278c045007e4332260c6770e6911ae02c805d09f5119e01990768137455c04d445399da0bfa214c6d505fd109e36482fe86ff0dfc96244258bea0242210c2bd03910e7606c91ae86fb184413b835f0cea070c51187f10fee41143728769207a0e7485342ff800a476c1be8ce105fe00142b5818f0312157c662842109ea44247d74421800a14bc64f42ff800a0df467081bf084e30f20dfc219085606fc5fb80050a66062417f919d146206841cfd2fb1e4d0bfe0028219155e02142998005031206fc5fb856b1462063c0d08dac843317fc10c423f8666021465a9176838314ac82c41bf800a02748ed4101a13e4be411f409d800a28c41be8ce1013a2bfc2af8cc521662e940828375030e05d438e90451ee502765188377041608b434c837d19c200142b581011a2619dc2b0855f18de184404b809d187a122420e84630f8a114c3d28d070f3e1e9c2ea86e5047e06ec2e083e9003a029c69382fe813b00142fe809c820328c41bb820b06fa338400289610c1615846378097073e06fc0e08429198a13c433883d90f861e8c22a845708ce11ac212842102021302278c37d19c215846378cc50ce20f640028c9f2212426a214c37d0abe33821cfca3106fa33842b08c6f012e182c11f874b0fe6288c1cf44278a8602721cfc55f19890df6002809d0bfe2abc1be85fd18790df600281890a0d0ca60dd899c858f108c404910714450a9e09891ec84f3404c75684ad203d0866002809d8d9e346a002c279013a346c0028b4b193e28c407a821919c209ee3ef8719015909e664f80f504324f2467040ad8a460cec0788164800b00145d2827d054603d410c80ad17ee0d3c97f8320815b327c07a821919c228c411e8523065618cc8e5409d8d7208f2002cc9f047a28c40028c6f197e20e485680f50432453c6704005800a33142ac80f4800b28c408280f50432338424c823d06fa00140bd86870e4a178c420400584f228c408280f50432338424c844d047a19bc1be809304f6142c3ed87d90fbe1b8c8d5879b0faa1c9441f8bf72332130c37e86ad09c604a41ea817d015a181c1538c3d000a11840d08592800b0fe400283db0f161df43e4870309e2481428f8436800b0fe400283b3013a10d4381851f0f9a13c2153c47908bd09ee518810501ea08646708499047a19bc2f1841f20be30f441d84790faa444213cca31020a03d410c8ce10932113411e866f06fa258c4b0860f15da20ec41c883f0faa42b4391919909860fe413c81c3037a4b24285817b015a04a42138d5900a909e611e8a3101ea0864670896312c20df4082866f15da20ec3b182c704f609e424c87d5058a42e4261919907f220fc3918839215a183c964850b02f602b42f5842708521bbc36c81ed0db9) (ReplayFast.packedGroup 6 0x2e005810300622242005c00d00161b2401780110bf6002c349894f0b2a1b3c07a85570aba216449b84b311ed00be017887500631b24005402f801a00bc00586c90d9e09541a0801101ea21642ae855711ee20b449b400d80161b2400688d4805f00341b68361108d0046295884a801b14ac425800d07060044358400d85c20032008c00d04fe19ec25b400b8016064c473800d00220a8c0188033209e0d3443b80850206224c12a814f00c2017c017885d0316060c6cf40639afe05b46ae40118016235c34c800b12de0044005896f00c61b4c4b240638016018c43b852b12f2040c44986670aae157449d885d0f3a23ea031c00b00c617d44b2414f8016040c449852b12f200341298195029e251445d8325069a235c1b0855d0aae217447d882d127506560819112829f002c0a741938016018c2f98964829f1b544b740638016018a006c00d0016053c2138964829f002c3668062829b0b349a7410f8d961b1c17f406582e205cc76d40638da625ba007c6cd084d003600688a70016003436488a8801b002c29585430206018c0308305001e1b24448833d0bde253c0068065113220ac2478531224e235204ec6cf0c95003608186c9112200342fa887480cb1b3c4a185f30aae23945138936801f002c2f2800b12de0bcc0318061060a003a008c6d51289003e0058103112600342fa8876801b040c019821104aa069c8898fb28017040c02f806310e2002c11e8103006600342f8850b00223ed445d800e806b1b5c37740118be2095a007c89f0dae2292006c00b005e00cc115823d10d61b5443a400b801617dc031806510fd002e361803502060d4c88985f1001e018c04e81d5047a0d3c006800b00220534005810300be0284030819510aa060c0818f151c223c5c3688231110d0276081800f00c642c49a781d3059a16d2008c6c3047a0184008806509fe02742b086770b76157c1f4409d801e018c08181d50bfa08f4030805f006a06541a99113069e1b0c018800d001600cc03281450ac2122c2af8627021e21540c18ec51ec63ca488f8f131cc63c8c08c8f25115e167c2e840358d4e027401a8325047a018403284ff032617540a785188f7717fc1aa414f8d86158c0318061060a0034005814f0fda225c44645198d8619ec2fe86b110da0d7428c45d58d321b0c11e85fd0ac217c42ff8863111a1f1436885d48a3308f42fb8519128624f444f892b10a2246432782750cd21eea28cc6d5114e248c49b88e504ea126428c88b890db08f42fb81031112221c448887910f62204442887d0b2a193c13a886c912f017c11e800b0206028436a889f10a223bc17980971c291fb611e81031122235407a88f710b21fb449b47c5847a17dc4a780f511ee21644728611012e1f1204ec5f10139223611e8103110e1b544484239841608e204ec0350d862234469809d11860b04485488d847a086636986d101e900d63619127047a018402f819502060d448898063060a17dc34d802f006600d4032888d0bba226444b889d1eea3d946d08f85042a167c10c489d80c60184182810306a2444c44c83af006200bc74881511b6d225e7c583af1fb522360318103001e074c36185f700ca19dc2de887f8be21782174c28505d1215642886d710a9218e081820b0412218a436c66922dd1b0e295823d12921b544ba41c1838242549d2423d8be208f412bc5f7129e17dc369894c847b040c11e889104ae17f443e4257820617c4446852b112e155c442931710fd08f62f885ff10da14ac4ba8557126e15ac11e890d0a46018c03285f70bc2040c02f8033006a09a443a8257113a23942a286c31fce167c7db489d805e00d4459486d820621b402f806310e317c4136486d90da096412a887091371a5c98048718be217fc438486d90da151444d85f10da6242c1e188e2913721b42a0800d001600d444d88bb069e0534799489b806a018402f8063060a3f541d6818b1ef521b62fb85f10a56004403180650bc21b4c4b486c30b8e254c40588698aba156c1f446c3806200bc6e08e9902be3fb2295c52b0d2b1afc36085f105fd199e2ca85e58bde25422e5c4311fc910ee151904e8327018c0308305006200d446a889b03262332155c0f116cd0a4613988c0843321dc2fb886c82d7195490c410382d614ac08188c70bfa23920dfd3b922ed040e46785f702d6040c35f894e820705ac463810310ea17d436082188207231c08182910786018c030830302d600cc01a81bf0556226445381a71f750aae08188c50522196c018803305c20aac46a8325223608243b985390875040e0818291918e2432081c06300ca17940b586c311b617dc01880350206227449680f10dc20f0c43485f50b96178475b410382d6199c2fb8695001a002c08188a105222cc446841038ea21f643da87db21be19441e18ac90b421d742e180f10206228a46dc5f7129e229c49b865b0786125c3a8851f0fb21ed43d446c395fe0c941a9834f0d7e24dc43a88d5092e107c10483650f8117962f2853911b517960b585410d86179246dc5f7006200bc01a88c7129e0f0c75a8de302ba03c40429013114e0d4c43a46f187861bc20dfc6c1037d233e295816a919700e48aa42e184fe12da0c8d1b1050a06440e8867f05c1231e35f816a8b9724cc2e5892c9183165487c48bf86d2470245dcaff25dd)) (q (ReplayFast.packedGroup 6 0x37f2236cdc10c3236f2234c46d08d2276a461c8c31c55231622f8564918713947cd48979d32186474a4891912e22446f848c183f6080415848938822224a45dc6d70d9a251a454c8a912e61aec4bd48b38dae03d2449c0cb112522a635c86c512ed229e1d29140914b37cc731816d1cb1228e2ef84c100e52286022840900e5227e70f816d1da5227601b8e089133035c085489782da05c472f486582da05c4785425984b609644324893a4ee49fa448c16f1bf1124e0658492911b18746f448898c3a3afa443c19d21191d6626c875887cb07c49c743df897649b41f283de903722040ab881a910b0bfc2368469180d138633e84e09103448c735487f9d9a3c740b68e18800708c4001487d886210bc72a410183860f6408047a98932458c8e947658cbe1ea2399c2a30cfe1caa170c13b019e0b82080c0970c22427c08087650bd61cca43dc0c124c211749834879888e13ca43bc0cb08224a2a43ace131e2e05b4763487188ca2a32437c66d2085198e7368f1d02a23652228c4510cc5192e793816d1c41185e7d184331b550b1e0e182c6886f0214104841f0ea21f6c3ef879b0e8243bc21b93450c2e192a436c04303f201ca030c06123ca2f92030c061176611a45d8486390c6187430d8f5a90c73cd430c8f38829f2cbc541814f1799204e92f81d28e3f06ec2e046ab9f42167c7cb449b81de418a197c08514910b0e078832e82f305e455586bf154d061e24d8a6282f321b45438aa702f22a3c2ab881282f31aac0c38a990aba0b0c0bc8a7715462aa48b28aa719aa17c455241879316218c52d8369030e1c7a436c55b10da2a62188c1c30c160dec105827722920c42436c6d5154d21ae05380a5003601a40e9486390d62a9c8598a410daa2a642ab855b14fa2a3c4318a8690271b5454c42c39556262c33b855d216229dc2ad835d08462a1c24c881314b604141618a410d0f025c34348138ab62a1c24c855d14ee42c4859838314820e8c53242c38cea041424c90b5154e29941778277058619366a2876082f3262c53b864d1482025c30884990846204c3ed87d90fbe1d343d187630e4a115c1ea83d9154619dc2e081bb10da296c1bd81050cea05e411b486d874621ae8938a649027204c53b464d94ee262c32688139026474a326caa70c9a21ac3ec87d5154e19a424c8105153e130c53283d9070a42c4551486ba166296a431c8630aba29da431c4950746262a38fc10502ea1c7c3ea919314f9204e2918a7c866b0cd4151806d03fa49d4157427386d209cc34b8499020a204c3b091ea90bb025c63b485982ba36820e8c08501e214e46bd4191870207448d8819121a601f412841ff83fe0814158485588820f2a428c0c124b5212e30e80bd08ed0c361048d430ee60c320e2c25b04aa2b52003c27d0559000e0f080070e060264000800303890016002882d8d7e20b2423c1fb055920de04780910032477a418c07b028920b636082fe82d3255c0b486bf12bd05a60b4892f105a256c2ab893f0bee17f44708561129623c42af890717b6246a0b4c1690a46241a32dc02b005a19742d2416982d2196c19f886e8cb720b42ff895a82d320b44ad8169120e196c2fb894a82d3009c01481690e261ed4483849726fd20b63648956804b036c0a2400b80160092407c00b21f91e1600587848503002c140414b8016052a3f6c00b20b91276005849c8fd7002c87b47c58016203a3cec00b20f91e260058f6a80e7002c03945cb8f12172c7f4842f1fcd172e21985ca8f1336fc6de842d1b751d9e3b3853d0a4e0954578477d885e362a3b3c53d0a4e2a523aec5ef0365195632a86a28eb3190c31f8af6835f002c20b90f0820f0474083407180e2110493781af07a51d4e08f84bb089e273237dc349167513a601e84e88d5b1ae435646df86ee20b2365c3770f1119ae33591b88a2f145c5a746c78cae1b7a1b5c36b0ef916d632d875c865f0cbc2da419187020642361c0ab0fd5199e15191808cb30a8c8ba465385461d4a156c2a305590ace15182b2855f0a8c157464b8d322a1230ac2a323e91796293935c8bab1a5c3ce45d185462cf22dac65d14b1150e19593968a771a5c30a453185461bea295c00b0836080c87b42a985521d9a28cc2d322d1142e10f92d689d302ec51844e582e205cc77144b78c7a18fc27044b39b5a3eb42178fa68923361c2188f0c89170d641ad831705630a8c1584455899e46321a3c347106e03d42728a0c868f27f44fc84e914090b2e09892670596043408984df0ba50d0604b860508ae11542f5861d04750c3e24885f309150b860058a9684af003467385271885003629e800c847b035c9364233804e02dc375422f804e02ac36e422b93f614ec50c421ba04a39442279026842f04e45764195846608c47e741939c7638d41178e50829f326c13a8209065e053c8ea86590fcd053e1978c9b034e053c0c987590e82481c2f88ca28327194c653414f865e082413a8c9b034e19746548193068e053c149830f0ee61d040af821a829f0cbc10481a70eb21d0410b861b029e328a0c9c32f041209d432c882a829f0cbc10481a70eb21d5c86f8741106240fc10d8347086617cc60b4103823e0422030c46d08ca2ef202fd0bf091e4182019cf730f4232da018c00b00824432017c2bb24a500468138de1085e408a006c529184d) (ReplayFast.packedGroup 6 0x4e4c3324bdb86ce182c5ed4bef893219a41ec90a30f521f6c3fa868910452f9e9e780f497b746f42f189e28cbf125432f48158d3220525dfc1bb14452e4e1778b92927f24fc78c4bbd893200ca5dcc8811f512cc673b81531e512bc607a86d315e123c609c88f08cbf197c5984bb3875644ea5d8cdb1085e3ef2001c0af0005296652c901c97530f643d44ba599a2149c61644a58d9e129255cc2a30e562bda296c2f305d6270a275c36d06c60da455c44a5974a13ac29640e981d212925d2cdd919492e7e01480271ae11af635e8f2295a33d44234cad11c41118e2348462955715e45554b9b88220eda5cac1711e4d2d0613e82ae9417282c7be8f9d07523f8225fcb41097d2aae2ba8f228d7b3d340b78ed2820f0aec08342798d7a09e24b2caab12ca4eda5b1cc0f186214e464746bd8d7a12a42558ea896ab3ac48104b51823e04ac76e4b4f824e046c77c4b4b819613ca579c06b15e52d2667a8a5e8e570a8c3954b4182de05c4706443993f210e45064b3f823a3b92497c6bf1885183e497860e967b05647c64b3b9dce3ea425d8fae966309d419393ba964f0d8c5b1492f8d6e24bc21446b78be2181a2b9c5730d6d256e195895a962f01bc84845738ae215cc2b78faa961715bc2b98f90926724cc773490b921638ba57fcdb51d1e05447b84af18d7e33ea28ec51d0a663092187c0c5061d28863648a2095db1b3c36a8a3695a305cc76b4ac99d9238540b68f1895532aa47934aab955605bc0b68e5095573c240b88e0e95533b5c0b78f50954f106c20b86269483104c5204aa585de0bcc5854aa384c2098c039499390ea0eac1d78f1886df0d941b789928623025c1884aa19846192a54cc01b162d118e4f2846313e12a5e2af854a9137082c44d4a8f87ee0bb24b7c3af12dd2a361d983f507b92a1e7908e1d02da3b42542c0e1164d22460aa889093fb03d42a389fc94fb14e486a4a778d2e4e72012c07d004908be01b822e94d7077c8ff4a65867647ca079c11901e5226608c889885c719ec171485588222152531c1df25b528c6321821680170e0400549db9ec2186c79b40659a8e0194700816f1c4525e68d0814892a30db4568494f86a6308a497c6d70c1f03d435f860e925736040af8e5a9113357c0af8df485730aec15c8eec88db2524444815f08d9220649588808967185c259492d9b9610c42198ff68c2f28c430b429b925a39d414d8e62925b24b44ed81531e4d24b64968e7d05363ab2496c9db1e9124364a7895112f10c6618c838a914f4b5c48c4393885a10c46d38dc70726377a440cd7702b23ae240ec881103a36340af8e628b1b16344978e848b1b24b40a881551bcd018e0ac8062845708ac2918529140d08961ac8357044a0ac21d3c8a7074d0b9e2c682e6920b24347d889051d15296e29e852717211eee3dd835694b340542178ddc949331b42118cde948b054403143a7874e45024a9ce7112a63c8a520c417089528c6218842d1b4d21f643e8d6483ab075c85981d4944f332c0828baa894b1444252410186f604024edc16105363c6a4e6c8530386211240ec81d110205646b349c782be05846c949b786760cfc522489f913e3c8a4c5c1e31f910e9e1d383a11ee9091612283ec92f336ac0b18f8e92eb24dc793488d8da6279a236c46d0c36223244bc6d30d9a28da444c8970c3622224a4c97912e9238e4718f1e907721d44c5889f129106560ca8f228443088498d45378a6e281c41d89dc8a6f14dc4f085370a4227a24bcc61d12f106560ca8f589317187443a49798c323fb24bacfe90c3640ca4a4c61d1e4522064408f26832b05547384193832a064c4a48fe292e70c7c1ac496f87360eb47e9496982de05c4702429b82aa056c735419f8536067a4b2cee702e638ba4a6c96512d2056c4a649699b3e058c7bf49659fbe3ddc0ac8db880070474001493b889600748bd4937926e24ec7a4495f82c6363249bc15b126d24364868ec302a237ba4adc343067e29aa4a8c15b02b2375a483c90712a205640aa8d6c92af39dc0a88d9c92a705446cb490b921637ea4a8cdbf02a23a5a4a7cfad2036055c6f3494d82ae36fa4a5c31506b1252611a8fc2928f143c2a6494585020aba001c2bd0005227601c889c928701ac03384fa8c97192c76b4881903a39d240dc81b11024ebc731493f9b220544734493d86560d0c4eb493b82b2364a49bc1571b3524ce6c581511cc124be6d5815f1f5906560ca8192925b35e40ac8ebc925705440aa8de4920f3dfc4838e7892474af4045491ba492194c99649199246246448d8d6902c63a22491c92302ae054c0ad8d7a92474d040aa81591ae1246e0b08ff91b5924666d18ff91cf9244e1758b76921b05540ac8d7c921705440aa8d64920f057c6cf490582be36ba481c36b136e0d944e342e387060b8a47fcfbf203a167c8074885910a03d22e4c5c9264e341247dc029005a009c6ba48f782de05b4726489d807a2272477ce3111de3ba2478c40d221523be0b98fa091cf396c73f81731be9239615d82bf1f8d236e15d82bf1ed921fe43f88da91c7386c0b68ece89cb382c2728f0491c31b244f948db9e3a38440b98ec491af0ae476c48cd80722332355c6ab1ecd235602181f500e5234e71f816f1c05234601b8e0e919f12647f948cd806e37fa463c3fd079121fe43f817102de))))) (q (q (q (ReplayFast.packedGroup 6 0x49d458b857291cb116c24445718ae603d20c2c965030a15c4461486592ca30cc3458864888b11145658b6a88c72dac1ba8462879b17bc83f41978bde17cc0cb83cd0c4d2166841881e8d4b30647fa444596d6430c4e9435394463cf218ec50d0a950a260ab835319dd055e14486a51256055c22288590bfe23940c7831d05fa2df42f88cb092571a94144815706a2239442c86a502ae111489385f11256055c6728035034124ae17e818f185d216642c86a5851233bc4728cef14a624ac22281570c0e0c7417e818f16fa14b46688b0e8c8317cc5f3444585122a945f38289069717d466d4317888a2d2a144c31702ae0a240c7834b062e055c3208be70bfe2bc418e932905fa32d2320c64106960c5c0ab894713660e0c55586a513512aae17e818f196230c24d9c34b15e1251e1a58be68c830c5c1a5818f103a206c3538be68697063c35b831702ae449c8da82fd128e19042968c31161628842ff86a513520d2c0c782fd0b6641941a38a0a93531abc9be452d8a5a26a417789b28c8317c44a381570d6e449c17e818f062e17d42f9835b126e2c2c19090650a9a2c3c3208aab0ac233da4a3c18f062e206c4a3881c9617323479d4a239d9205bc78c42898512063c18b8a2305fa198a511c31702ae0a14191428981f60a2419149478d4e42da483c68d1ebd21662f88af0862f0c5c0c78157128e241c89382fd247e32c442c4907928e2bc218bc9070d4e0c5a4a3c3171217143c2f98548920f2f9c18b85f3128d0c5e0c78a2302ae242c4958315062e4eac0c7923f13c60e5448390d7096124ae5f3890b8be242da444c16f096517662218b5302e205cc49589648887242c588888882af33d458581570bb2063c1aa88e50536110c6368cb30c3a18645a79309166117662f88be719ea055c1aa8b0b031e239414d85798be615420abccf506aa26dc585818f103641940ab8cf317ce03f491885d91e5e17dc65f861b26be15e47ca4cf38be233d41aa818f161624dc2a58cf506aa063c5858cf3103533de8238b1701f2456c00c86af254e21fa576cf83057a3dba510caed144203d267ac5ff19dd33ce83284a582ae181c2af84a519c133b63698cec99df17d45f34ce58da227f24cec01901f5200656488011e49186e30d899c996732cc17f4b0b99ca2c2c1aa8149031e2f9c2fe923f25f63362672cb0b06aa05240c7923f19b2336e2f992fa96172c2c2ff8be6961705240c78cdb228617c43038b190abe13d45858ce181ea151c9724b0b9616129480f4cdb8bfe0d5a555caab02ad2b6656c8f8090cb394c4328fa099b3206c287891899af3b2c0b68e1699ab05846fa440b8816189a231c4631439200634688009773271c7354b51a02e406c2278e4691032ee44408e8302be36a25a7cf2f1e2e054c7334b3f96a22d3c59f8f8699a707b40f38fb899a3061478d4cc583aa0942630ca1d13a628544c68c6113c9055e7a38f2502ae36622b2c5650b66159a65fc0f50d1a3cea172c68105c932f60a480f50d1a32ee4318f5c9973218c346856f01e9218e6cc81591e49114e2b9886308a5255e3448956996b099c1d34c2f996230ba659c6d119d932c63688b0e96fb2df479d4c9f862a0d52578c6d115e12f9e3688be689df1a342774c9d88824a3263ecc7d1e49255e4ab8f28931707c44c546fd8b721bf2649d0d12019239607e80fb00ce4a7215cc8e505723bea648ce9b1b86057c7f84b1182b205546ad400380063d0a0b1c1631acd2c3e58880f490b32c3c98e8858991b3c640ab8d9096fb39a40a98f1890b321647c04b2985e6309a586d0311d7a12b481540039dae388479b80031e5925d65be8b0d1659257e7a18d9102be39a249bc975126e257c78d4aa58bfe17f497d491396522a944894c818d1e4e5263ece7302a23662636cc6d1e892d460948b5098df01bc07c4ba5880611c48758ba494a70d0c52948d791ae3b7242cc8591cf531b679181531ce12c6619d8b1898cb3fc47c081551d352cc65988f4a900b20146504c6388060ad25d2c40309dd26de19589b6961b0bbc586451d8a3a2e92594caa51651198e49f83950cc52df617582f316f92c6619583431631208e7608faf02a237aa3f2c0fb0946144a348c66910461f943484c618666082404290509137181444d4c4b8e86328a61ec82d187332c46744c3396a641ec60c4c319e863c640ac8d90985f3c647a181551cd130666e281591f0512c62588ea51f1205446e744b1896205540ac8d6e920f241c1cc89e2961f370c9738f80944748fc48c49e3903a0c545a947f598322c3c1778b38852319d414846098d9a49ea228c3d908a10d9e1b3860b13c5115e304832987b21e8c3fa84570652288a60cc2f318310c263048308905308249a2873b217e123c4144c2d8da63112614c6d3156110de291843698332ce41758b8e981f1b046744c098bfe298241cc6d31569197e33683650cbe47323a1c6d3194d10de19984368cbf197c41c462f98c61d0c85446298c5218ba3dccccb0f7231fa601c27d056124be4978c468b9317246844bbf96121b04580403386be00ca5dec35f177920563648bd686130f6424c90a306121f6c04987f5177e094231bc6bf19cd18be31a862f0c6e20542844bf78d9233a25f8c6bf18e91d1635c87448d0b1ae43648c768ccb1a1466542c78a520b1a1b0c48f06c2) (q (ReplayFast.packedGroup 6 0x13f47d546a5900a0bfa315c4f50cd6450c28a854f251a154c366818306861ae435986a517f618ac07f836310561c6c0ba46a583061b3435c9161199119ae36681a08c7301bc1e541cf8c72073a331c1711de9191e71f8e33057a381a27ac4f50b67155c2a744f58b6613d2320cab512e231122f6cc7517aa2c1227ac5ed09e918861a18a368bdb153c28a850f0aaa17b430fc73d0d7e1ae451b45ed8bda18462fa835912b6184435f86b917fa2acc6658c750c1a21ba308c61103063e4436484fc8c232ad45ff8ca71a420d8c40645ed8bea17bc18f835d0bda1afc2b8c6b91566310c6658c75194a15c468645ed830617b41a186c90af117b662384fd195234441e18fa48af32ad46538c771a42311468785790c5509ae2f6834304d517b663c8c47156e13f4584841d030634dc69a86110bd909ae3648ab5160e329c63b8d210c5609ac8f446199472311467485a91569177635c87348b67154c2a74571a39a10742b8883c8b53060c283458d914a12b44714579883a20cc2b8c79b14f915be1b4866a8acb1b4c673451d9e3e3c8c2178d8c8947147425144518ce211422a6c1051d8915264f389df16ce2772122c89f048a1af229ac95718f9027e98d809e8a3b1ae451986bb146d027e047809f0121146e111931a89fb348499f8ca889eb153c2ab8004894b0b641c544a394761b3451a400b8c86002a139c67504e5073e33881ce891302c43a9400b8946002a239c8a705350f7e1fc83de88c7034420b814a88a70804239443b92ce1b3c4a0434b98221dc461f433389ba044a18ec33310510a26012815701d21adc144831d00c2449c3a3428982ae009435b80e905120c7615185f1249a0b2c14d82af0c8a191c54b8ab885130d2c144429981c220c2144d143249a2462074c0e9069600942f985f10aa20a6c2fa8836830b005402c80f681d3009435b85f101d224dc2a5855f09ea1292074c90b08a6055c1518025087617c448c8299063a157c2b09153051228840c28965103e03a2144c5f119c103a614480e888a7055c01282991232036c23185f108a62882231c07d21120512229c94d12ca0e64074431da112052214cc02502ae0a8c18e890b08760a6435785f10c46338410b857285330c7401281570546253421d86af08a60524288864905320e9a229c1570546009421d85f114420c7406d85f30d5e196428883a50a3632ac989443b8d52181a18ec02502ae246466c91430b4e199c18e843a868f17bc372431d83fa0a762fa875c851325942b784be822b0af46c740e99a022cf46e94025831e009201ac511228900960128157022a03a44a78035249a1a9c40e4035822a17f401a4219843232ca01ac157022a03a44a7834f0c1e009414483470abe15242f8881d063a00d414e4347822a03a427a86a7063b17c44728573052f33b407a4035842e00d4357851d155103a608a85fd02ae04541a7860f004a0a24074855f052e17c4047822101220064033829d063a1364329810c863b21d44c9932d0da242cc51f429d8432318214bc60f01d219e401281570abe04541a782970542085c2a4831d18610a5e2a4881c81d3055c08a834f0c1e0094144829705420a7441b924d02ae0a8c22993a10a92055c151850d0c921abc43f834701d23d02229c157054630c418e8a3110b223c428988c4863b17c49268cb90c960c743688cbc863b055c1518561125627f214bc115004a0a2435385f70be2207411080910f5a41545798452822b0a241ac860f004a055c08a827f063a19643578322822b0a240128973004a0a2414b8c2302ae04541508c310c1e2f9c357821708c6188431189070ae1118e6188cb917650a5e32081150c1e0094926815705420a241ac8a2110fe2b243578659042e0c743258837197104560ab828906b2183c012811500c2157c2a58535103a2a8451041158c82183c012828906b2449c0ab82a3052e0b2c089811500ce174c04886af0cc50a5e307802505120d648938a2117ce0a5c62e857910390a5e0ab887f0d5e196414b850d0a990a5e452881d0c9602443d6815520aa4cb4400819481d30e547a7406189be136432c4025804a183c2af856322fe1592012c28900c2131c03392bf249a055c14e82a30c1e0a5c1a7914301d200942fb85f10c924d7c23142978c1e0a2403084c700ce4afc926929f052d118e35786d101ea1b4c50e8be506c6219214bcbe70512252c0ab806105420d6417180db0be60a5c144894b02ae018414e82a1054628840c18463091215cc0c2915309f9122607a86c9172e0da417786a488c7476442c86230c3e259450588ef0ade1a2407a42978ac232ac28d896514410186030850f02ae4a7c1a7814880c30a5c30790b102ae16a41a785f70bfa17c40a48aa50bae14442b08b53120a194c244858d00c2186423145a9851216a432092fa8b530a241ac815704fe0a5c30790b116a62f9c51091270d6216cc32187470bb216a4245891b22da454492d8561050e42ac2f792232512230498c8621250201bc48285f30a3624cc57f816f057e2cec5c183cb227116a68ec912704fe42c483785a91182454c2b082870eb916a631382490b5207fc8b6806b0bb90a5e1448157054645fc4a585fd0a222a6c2f88af10d5e194c2b0864909120a5c2c684b1110a1b443698b9289fb04e4553908309f924ae28986431462) (ReplayFast.packedGroup 6 0x13562e984d523191d06070917c8223036408892df0e811d7e152922080330064637475388b60c3a3a0c4c924e5106620c886c8e7b116486d41b587ce008c0da4735970e0da4506471b91f2249475189388e33192c18a93128deb32242868a088ddf296447f859f17611b2e125838e8d8b404c6ed901a8d7b24c4479885311161b2c5f146bb80b2015c0c540498092164a354c13b05f51a9e25584ec8d3327cc16089ec8cd728b41608a008cbf19d446745d38ba643fa326c4990c8308ec21187d70e9118e621187988a8f03d42a3862a85a3160c2bf82d08c67063c144462b8c561bbc645462ba5c617c46474327864e1a64104825b1669152612d85488c5319342b746218c42307c2f88c1b0da63072310c6c9183906fe2c181be8c3325bc30c839507323dd230cc96f240118463608a388bdb0eb461845e5905a31022d9cbbf0d722c0c3628b068ae307dc124454f8afe037229fcadb164a30dc9758a748a6b0a8c8c544f58b2a197413944a599062f7417f82c1171910de3648c12876320b462540dd85a203741d885f1037d0d862ff8a68837f06fc2a0854506c230943698c2686c306fc2a08515086e28544e789fb065613d42ae90b313de266c23283610f2a4e2425244f58a8205d60ba89fa886f14540c184f506c608fc2a08363037e151428a84370da60ca227ac1bf0a822f743698bde837f151427a81bf111a27920dfc5450a6a14fc2a283630a2a17fc0df8a710a931b4c539453f976a1b4c5db45358a8a14d227ac51509ea14fc24b854926d21d4401987db0fbe1d0438c90ef26de17fc4c090b312f9152627a89d30da6275229fc41f1406272c19586290a7e226c4cb453fa166156c4dd8bbd13f113d62a081490306141c2ff84f50d4e18c227aca670da629a21d8c2d101ba17c41d844a794ca1d7c8cf43b18a8215142ff8477094e13d41d889e1130e26bc37084a58bee284a1d8c5410a8a17fc23b84a709ea449c28a853f030612942a4854f184a2d9412d836914ca0bac3ab877b0761153e07885ff08ee129437091a50e261d5c53285f71715152659b86d3167114fe54886d3152513d64fd8515190629ec6068183094a02140b387150f3642a42ae8c48894f15042a285ff08ee145429f854f094e13d44d585490fb2472a2a4c0f10f6a156c2a444f5867e021427a85710fb61d422b8c41f0f3629f42fb89b0894f17fc23b898327c225fc07884a71305153e50186d3140914fe2a085450bfe11dc28a853f0306153c28385710af318cc056457196421b4c591454f8bfe11dc2a78a47015a1c4485f92350ab629b22a7c5ff08ee1d443ef8719015a293c3698a508a7f15142ff81830746141c29acc1109fb1b4c60943a394fe1b4c54041a18306068206ec3a301b913d607885e4894f1ed42da85f702f10e8e2f882d08557060c3a887df0e3240d41d140dd85a2037441682aa886f060c6128bdd047e3f5a155c5410a8a0aac6168c40855714541558c390306312c3a887df0e3240d42ff8c290c810aae50d8a09146a276421b85ff132106861b1823e81bb0b4415585450a8203742a281a10d82279223bc34f0b4e11da06ec6a7182e169c2fb85ff186e29d423b8b25036e037474644a586760cfc52542ab905a0aaa23bc5f708ed068636081a085570b442a082ab18710e8e0568a54855715142a08515094a1d0c24b87510fb21ed4253834f06a20e8c4da861913220aac4388a110ab227da253c7510fb6437c2d385f7094e28e437a8a28894f17fc2fb83a308ef18543f143a38ea21f7c38c80ad0b522952194c5ff15250b462c0804884d7275c51b8a0705822712049c0c522a10126049804909fa09ac29f855b228615e46438a19195e060c79284e719cd05d64b68a168127012427e826b0a7e024c50c8c870ab632bc0c18ce709ce449c5c88cf105de4ef2049c04904d614fc04986c9142d024e2b8826a809309ac0248093146e17cc8734093809213f42ae88e10a2a0124049903b0dc620d436684270bde1b2431086551449024e3648a04809313f4135853f085614542bc832909ea052415b856b0aba42cc2f685350fb21f7c3ea872503062b3c7918f251e3a05dc0ba84030da61a3404980b101fe3c6423b82d10f56229438580491132129c8e38bcb18a20e8c57244f589fa09ac2bc91270653145429f83290292060c792855b0aba1ee429a87df0e4a16cc8e284e717550ca628a856b0aba156c29a854f0fb61f7c21187250c220e1485885f3030613d43018665238a0ca45d14611830618446158aeb238a2b1a308cc59238a4b322d9cc7f238a2dfa2bcc26b0be6003a2b8c5f30cd5153e63a8c5918a22b4c9664535a456472c628450d80be2f3227ec26b0be6001227ac1a1146512960d08a3484d716cc13543659a2e0f64665426b8c3e0d94135854f0aa61554308426b86ca13d42a785530aaa17d42a7850f04d612942f783d121ba0074047831f0a6a0d742b8426b8a9e143c28a84fd236209aa27ec54f0a1e145425285ef07a243741e9801d00d60f8c949893f0a6a0e842bc44a58bde0f441e98021107d03ee07d80fd004218e21b2c4f50c561aa40c191430a9e4a342a9850d0aaa13f46508bf91a3e331c638865f06ca457c5a68f1d1d8a0a8c25244fd8a9e15542a9818309f91aa631581830342153c2a9855509fb1b046238c7908ca))) (q (q (ReplayFast.packedGroup 6 0x2ff43cb905306c10e261bf80f521662d7c0e087bf23362f221bfc1c121662d7c4ea837f0e3a22fa1bfc55717be12648568cb685c31a6c162809d8aae0272162c2c506fe070424c90b305c22d844eb85270a0a1f7c39288be85c31b24162c2e1038212e48598b5f17fa2f7c5e086750a4a12648e987d90ec61f544ea810509860f544048677216217041ae81bb213e0b1431683a124310b860e082e117fa2f7c88187df0e4a275485988bf16bd0b8636a82e086ff1b245f042e18d9215745f441c185c20dfc1c4855f071a158c2a385f70daa07021c6cbfd0daa2fa20e0cbdf17822f240e08bec87132f5c1bf86d517a10dfe170855b17b22f142ad8557179e0dfc1088c0886ff125c65b87db0f36107c5308a7d0bee2f4a170c09d0ab62052163c61307610a061838951134d09b67a890d91e3909a60698830800f0b34003425f8d021caa12cc4fd182210dc2f88c14837f096464285f1037d096664386c9190906fe3698c82835f022c20540f9826603e2009c0130cbd06360098462830b004c170414b80262a8a0a2c0131289043e0098a1e81f3004c0d740f7802614aa074c013137d002e009800a8117004c407408980260a02039c01302950176009881880b7004c3f640598026432202bc0130939010e00987ea8083004c3e2403f8026420200bc01300e5005600a88db15d9005646b8ee08027004c02188570da6216a009c0e901161e7c02c8057002e0634021803f0082016c07b826900260964032401380ae004c07b8089011603a402c8017031a0054357805d2256144418a865901f2336207bc017008617fc21d40e9802a004c0a2805d80b2015c00b818d0086016c02e80250116130445181850a8e206c598810f24961d6c2fd85fd0b91022e00b804315e1005e07486bb00ae004c00b805d011603dc895850f0aaa17dc0df8585030a0f3c491837e837f010c02b805d037e164a07bc08b01d209b425c86bb00b2015c00a8013007e01043bd846b0fc617fc07c8089058d022e074826d09721aec02c8057002a004c235838d0b26097c23c808b01ee0e221c6c6bb01d20054009814500ae005c02e854501160f2c0c2883c87130054009881d06fe0512074c0e900860e32163c8a518fa291425d8ec484db03a4136804307121234136c26d007e1aec02082c70c9615fc2c080570026005c02e854501160f2c0c28c7d114a1634522851d11b90b1e021805700ba44ac28785530aaa119449381bf058d119689580430aa6247c07486b5125109b61368465091b03a445444658086247c4b385530a5224d21c6c8a9071320a44b5437f807e0104195c81d12320c542ec426d8a2a09b416386bb00b2015c02d805d030a20d440e42c78d76010c02b8015002600fc02081452256154c2aa88eb123e17f404588df08ca0cac18a890c84db097c2aa855908f2245c29388de84bf010c02b805d037f17f424640e98d760054009803f008213042ab855b0aba051c3bd881f01d2192c29182c7120103a62ad84c10aba1aec00980150aae051c3bd825f01d200fc020804300ae016c2c081bf10761e7c13642c78ab613042ae86bb002600542ab81470ef6097c074881f0a4617dc474890917ea3a8a074c4c10aae156c2ae86bb002600540a3877b103e00fc02080e90b02192c294883284bf010c48f879911e903a60098015028e00fc02084c1113e004c00a81470ef6010c01f880d03061e5470886cd089e23d2022c3d91f95010e02188010089010e07484c1008a155c2ad855d0086214c4268849109e14a45f7885a80870b1c00980150aae051c2ae855b0982011402c805704be062c3bd81830d92010c35e85b10e35097e1638013002a155c0a380450d36016402b825f031602241ac80f710350b1e2ab855d0ab6130402287b90f3e0dfc4228853109a212442182c7109d0dfe02b80590316004c00a81470082060c021880506fe153445b437f802600540a380430ef600fc1ec888b0fae3842022c04501d1010e0218f14808b17c400a8013007e01041bf88d90d76051442f877b10fe18c41ac825f07120e34022855b10b10dfe02c8057031617c4021803f09e2217c89581830aaa23f42a98557124e25ec336837f0c1a2254964883e89e317c442f85f100b2015c01f804100b601742788185121e2074452875b01e24cc44554859924e15743ca483fa22a2322278c041007e16042bf889f0be2060c3bd80570026005c01f804100ba061448788a501e222ac99880891c2231f4227858d11fa13c41e5483d8ad600fc020877b114a238c2c0857f148a254c28e8f25115e38442448ec481d3015c02c818b008203a241ac5ff0eb520ce3ca892684b309644398255111d097e12f913e8f2b1e5447e48298d821ae44b3479f870a1e7a40fc81f122d10ee45d843a903f24c41ec88ec901b247c36689268f7319ec1c187b8900b22f444181c312391c6e38d895890031a6c35c8800813b1b2404e480192ee1b244bd47d7812e27323dcc285225d191e04b837b0c8d1eae77b844f1c051e661ec89548f2b0f644ae4045808a010c970477b808a00fc0208a868ee31ae43a5476f9886332c8a68ce685d70bbc17585028d3f1b24544408d8196023232fc2a3050219222e9c49904ee0dd432f869f117113962c1854e896f411c25b432b918623dc272430b8656060c185876f2389) (ReplayFast.packedGroup 6 0x16408e8d53082603dc02181111aae262c0fd8d3b1a72463406ac02b0b2e165406a80e103321e4208ec0cd025e043c69f8d51009e166c2cb8403023a235400b8d3b03ba080c0fd803b1aae34e4093802b0ff21ffc3f080550e5e08cc05881c71a463494116924e823b100c09780590b32165c20a84091aae353c093928f0ff1046e1ce8d2a821f04c402c82fb01b30a8c1654059823634ec0958131036a353406c8d2b021e07740f281e11aae34f402c80cd019234cc0a88d22821f03646958029036a35340958131023634ec01d811d1aa60adc027859b0b32165c0e487390e5e1cdc3c9810f03fa072c69e80311aa2100c24186eb1a4602a405888a11a4a13446a740318822034401841cb8256043c0fe82b70b36165c08d8d3b03921cbc06c8d2b005206d46a682cf1a9600ec08e8d53009e44146a884110f0a0e5c699410f856e166c2cb811b1a7607243988729036a35340958131023a354c2ca8d3914c608440878403080e35446ab805b040a34f444982151a45043e15b859b0b2e046c69d81c90b2a04ac06c87390ffe1cdc6958029036a3534098803b023a354c02786eb0152043c6ab86890b990366095811b1a760adc2cd85970b2a0364823846f051634e40ef920a836b06d49268d2a836b04746a983ff02560b3c6a5811b1a760adc2cd859702421e1c39b81c90396078411682351a7a3494061916d1a6104ae08d8d3b023a354c15b859b0b2e34fc0f181c90e621e049268d2b025635340d6c3ff024104ae15b8d3f023634ec0f1859b0b2e0724398811d1aa61ce43ff81271aae49346958b410e5204a40da8d388253166c2ca828d0359049e2cb85950d1e07c420385cc824316642ca84ad0791047e69f813f1aad047626791011a61046e16982db1a7e0e546a5411183ea010a070c4d31a9e00f402780d507f64ac206ac5990b2e12e42698d4f07f60f72028c1e103ca34f407b8d56809f166c2cb804f00a234cc0908127023634ac69f8d2d01c20adc16990471a76482406a40e180a234cc08d8d2d024234ac0938d3f0252354c08b811080a3014469887411a5a04649128d2a81ab166c2ca80d480a3013c2cd85970b2a0adc0288d53024a047c0958d2b1a5a34fc1698d3b03921cc4394904701ab0a2c15280d480a30adc027859b0b2e01446968119023a34ac69f82751a76072439887291a62166c2ca86f30fde038213ac0511a5a047469f81191a560b5410b40e1851603560d68d3880a301440708d3080a30adc028804f022e166c2cc8597242a035484384b90992353c39583dd0f221cdc0e48d3b05a634fc82381231a55099e633815502c23e32107c1e91ece07b40f18f7905523dba106cf491b36057473a41898312151a0a7c14f1935073e32c872b07150406080810507b2073a103c0dd0b2506a62c780dc834b343c2fb8d208337059c2f980ee83034194921804882cf00142fe80ee829f03bc2f98c4a81df053c12c850101de2f340ab8ca9034a066a0a7c14f0786066c0b387d90f6a081a0b3c751029f053c0b385c30336148c4f5827b218248d46058c210bea475c61d85c5188103be0b3819b01de167c0c087b10352305c103c4970a461d920d4c1810f62059c077859f033606a424b851f0ec906a6504826706e50606103819b030206a2103c19b241a06a624790bf182e2b742f5820c81df06a42f580ef217e081c60b820d892e148c284420781de066c58d8181860e140429383310de903be0d4820d041e066c13a81670cba1f9c3888755040e169432d91a907820efc48a852706622824149828f01de03b40f886d903021b720d4c19b0352125c12c8add04cf1dd43719098835306a40cd8207196e1e8456e42078eaa09d460b8331105d06a60cd848f15b9053e0cd859d0352053c1038a7504270b0c5dd42078352066c2ce8207029d06a60cd85010352149c1038a8302ae28240428ca903061bea103c5270dc20aac4c841a98cba305c53a89eb01e20d140d380ad0e261d5c14a82f31889069632e81a482cf066c32e81a904b2059c65481a58a4a0cf4351882b217e42620b3c1a904b2066c280815714122f34198852704ea244448a865d0a1a060c1b187e70e2249042d085a302ce03bc07683c1077e068c0d28081096906a60cd84bd13d61d2c62380ad0e2a437c8ea85ff14e9066e59282070ad62cbc28f83c3083e22b44588751097a427458d87db0fb207ac203879b0f6a10d48d185b5016e049437480550e521ffc0cd853b08ea29dc40385ce8337066c10981a8840f2d0c59785171649055e9ef820702ae17c44168ca282af081c0df82670bee0d440ab85f11656325453f859514060b145bd84f50ab631ea162ca032166157457085d518990a5e9a1930c84cf449c17e8975168a081c2ff85f116562b841338a7f04aa0cec7e842078bfe081c2fb86d3192d081e36087430dae18ac2ce8613037e11dc1038385236a42cc85884e505fa25d42eb8bf50bfa027c8558dd1200a09641e884331ff9081e2ce85950c261a5c3698a8115c62cb414b8605040e1cfc39d8803084615745f9429795c64bac59641c186c20b840e082c50daa155c5f441c186c2070485985f10da62f1c5b589d315a62f742ab86d5052d0d860e090b316be0d845e089d50aba158407a8bdf229a1f643ea919317910d861b0838913a90d861bf80f505c2)) (q (ReplayFast.packedGroup 6 0x3552029c0511a6635442bd8546809701446998d310002353402580bf10f235540048d5324c60554695404b9a6201446998d51007634b4692816d00a634ac06b80bb00ee348c02d80091aa635440008d4d007634b42238879251a353c02584b90afe4152029c00924c6354a028c0011a9a00246a98413027a161c27f404b8b32165c5474009807634b40258d330012035c0544009809634cc05c80bd1aa2100c01d8d2d0072166c2cc8053008634ac69880091a4a02c42ba80b30f921f3c36c878f012a01dc2388d23085629ba004c04b1a664ab46a8804b1a66014c698804f008634ac2d78d23258e113405b80bd080600046a6803b1a5a00e42cd859900e61c3c0048055113202045d282f100a101ce20180011a9a00ec69687af0f2611c4039842b251a353a05ec0290151014e0258d331aa200046a6803b1a5a12e425d80531a9e349486d844d1a624aac6aa80c3005202f469540c38ada02c4201803b1a5a00e402792251a56057c6918a6f25821fc42158227044644dc6698d3c8173354402580b91a6502f60258d33004e348c063802b1a7204d40008d4d007634b425d8d4f1142119c0fd8d570c4e186c69e40bb816200046a6803b1a5a00e4027859b0b321b6c04d8709089a113c0848d4f0972436a05cc0a90002353401d8d2d007200a406b80b9097212ec0298d4f1a4a436c058844d013601dc6918d3114de1804960409b8b36166404d40b9807634b406b8029080600046a680390b3616642cb881705da1c243878d4f0db61f4c03a80b30ada355494a8d2300ee34944288d308167013c3fb86a70b063552028c6891a7e11ec6ab404b9aa215dc0288d2b09c605f40aa804b1aa9014e0008d4d007634b425c84bb24b2353a028cd5100a2138c02940738b32165c25d83dc80a705f406e8d5502b2348c69880db247e4ccc69f88310a62142c02940518aee151a000cd31000201446a981ad1a5601cc09a85950b320ffc1e484a91aaa0f1c215808781ba4aba039c0511aa600040d680871a55016622683df08b2353a028c0511aa2105c02c8d33027a02f202cc0511aa200bc69580590b16016e0aa8d54805b00ec0168d2c80b301446a88417075a459c69f4053875234f2028c5990b2a00041fe83c7085e348c0178d2b118e12bc6aa805105ce34ca028c5990b2a00041fe83c7085e348c215805109e634c2028c0c901f100b60b68d3123b23492000c03b1a5a1e1c3bf87370dfe0144699800107e6014c1ff83fd08020fd46a98d511aae353c0168d3d01ee34ac02c80c501963494691816d0d864a141168231089a34ec1f580230df9016601d8d2d0b36165c09c80e910da34fc2108d3a805b00042008d5707fa35441ff8d5300a234cc02d813901a900060008d53005a34ac017d2631a6100b6016877900a234cc02c80011aa61dfc383878b007634b401c804f0b3616642cb80d70db2205c25c80b900aa02cc0578d251a7a01dc69180c9005e34fc0c680731aa210346a7844f07b500be01d8d2d24a60adc0f481e3005e34e469d88871a9502e60288d3301760382059c03b1a5a016440b84b90072013c02a80af1a7a02cc6a587f31a6102ce061803b1a5a494c15b80d7020e0afc69f8d3b04861e243938d5703d634e2057c1ed03de047a02cc03b1a5a00e4027816d02de34c46928d4b0fe634f405c805503da07840f781e71a7e34ec6ab8d39033a0b3412390748003014469984e3000234ac07b81551aa235542bb804b81ba151a000c597007634b43bf878b00b2353c016877900a234cc69887070dfe1e1c3f0872d0072013c0438067026e34fc0938d57009601540f481e303da34e469d8d3d033a16e437e8811045a090c6a58d2502de041c000809880b312ec546404b8b36165402580b9016634f469192bf0a1608440d58d3880a31e1c39b80af00b201446a984ad0153010c6954087898e34c2028c7870e6e02bc3c186f90ef21dfc016803b1a5a00e4027859b0b324ad46a889630152033406080c700aa34f46928d2300a207b40f3808700ee34ec69f8d3904221b643af80d71a5502f62c884fe815f00ec696859707fe0ff420083f51aa635446ab8d4f027a033c20c818508ce34ec69f8a6b1a7101663bf878b005a00ec69680390b3616642cb80431a56035c36c8d3100b2348c03b8d25258e030422683db24b6353a02cc0430ef21c1401d8d2d1a5600b401c80f31a62013c2d792c11a4a41c409d8d3f051a34e410f8d3d03da02bc02a404389ee036c698403b81a234cc02c8043017a01641ce8d2b0076353402783ff095a04843c087cb09da12e43a38d30817b01641ce8d2b017a038607b8d50817b01642bb804388aa354a01dcd3100b20e746958029008634f40708d51017a013c3a0916b24ca1d1c6998d3f1aa612e42bb81ed0806043c3e887cf0e5a1f8427490c50252049c6a7803b1a72355c69d819d253103e61d78d3c81c303446998059073a035607b8d2a81a301643a08d30808701640218411006234fc06a8d33025e1e1402d81dd03f6355c69c80d11aa6049c3fd87290252046a068c05901a2463206ac0430062038469f40d181a204cc07c805b11aa07740fd8d571a76035469c4031840200c2087c4e3009e1fdc35380dd1aa903860be80e081ef05440aa8d231a624b4c6aa4043821e34fc02180e1875a34ca021c10f1a7e) (ReplayFast.packedGroup 6 0x149c18e8d9b0122031c1d78f2680f3310451a8527034101de03a80730be217fc34a80771562155c7eb40778d2a01d42f885fd00f2309450a818306c601da03cc07500e617c42fe85571882328c51a8539034101de11f8539037d01d636085ff0bee01dc03a80730be227441a7807902921b4c4c783290306149c79392b322624c3c2f089da80f3155c41c407780ea01cc4e8834f0bfa096c3698085064a01dc0438557147201e45ff4087942e2f7c03cc36304121b9c8bb40778a02149c0a48d9b04423cda03ac0750bfa17c44168c2c80eb17f42ff854900e6274403a86d30aae0c941a78ad7184e2edc4f386df193101d603985fd13a20d3c859855b0c421b4c5b68bb70616279a039c02513a101c615182c91681016e35686b280b31ae431b405584ce324a029c9e3123101461b8836e809f139494f402d857200b2026cbb91e91010e10689c702c62ee2001c5af00061db4021404b84860fb2021c003126e010c1508f43075a3c9a021c003133a24dc95480430b260092021d065000500b67e782b91e120af47fa4003903a03040c5881d031e045c40e812f1dae39d46cd800301ae0134085870f0fa604f47ae813b12be05747a4804b005a010a026c81d027a3d740978ed700de12e425d887b1ead00b603681ed03d23cdc0168f2a809715ac02684ee8087045c40e812f1dae39d46cd800301ae042c3868039027a3d7401388cb24ae0fe47aa8f57243e17e4946403787563cda016c21d033e12849a185f10eed000e075807f005a000a014c0c12489008610291828007000c15b80eb00fe4cac40e400380fe03ac4af881d0096000c9228ed7057a3cb4710802b056e44c4959818b031e04f47ae80210e06162402a4021857a3cb4055803700560adc014870b24d6205c11e804e800701fc075895f024620740ae8f490096388403b80ab006e00ac15b802900d601a406680cf00a23cdc7ac856b0086014c79680030462438436184b90e0600843768f5d07ee134c7ab405381d601fc0ae8f4900960adc0218f59024638840558037005600a402a87030dfe1bb41f28053220a0fdc7b08ed71eba3d5c26984da80ab3d64710807701560264938822d1eae074c1c7802310d1014e09180ab006e00ac15b80290e161bb41f2881707ee013e0278f6080a301fc07580528097012c03f80eb1ea2207409d818b00fe207406683991e6d012e03f80eb1ea220744af804b019a0e4479b404b81d601fc40e895f0576491476b402b80963884055802a809703ac03f802d903a030415b92b3031641e4097895f1dae0af415d8f2d1ea2091c409402b81d601fc40e80530056161c7ae402b81d601fc15b80530ad6388403b8037103a014402a80211dae16247ac804b007e3cda010c0eb00fe20749599131024a00a4097802d021a1e14986895f00423d6479b81ed190200ac6318f610dee12b47aa83cb07ce10ac05a8f2a80ab0da47a84053831e2072028c4b9056e04148708ed6809703ac03f8e21006e02dc0ae8f49103a00a4066930d20f2063c08b812f027a257c2b58ed715a23d74201868d00a24adc082804a80a3078c0f48f2d1e56090410e8264809700dc0148af521da1dac07882f4807f01fc0758e2101fe2b4420180b7007e3cb40258051059a0eac4af4051807e3cb403f80eb0c3a094c40e815d1e92063c2b580b708c2035c08c802916d6010c313905b1196013e7ab84b909b5012e03f80eb103a05747a4818f0ad64acc08c802900720adc0828043256e1a348c1895e808720740f681e712be0a7c795403f80fe03ac055881d02320eac4af823103c200a401c818f20f215ac06785871eb23d7430e840300aa09743d78085109500ee03c893a805f0b2c151863d05a607dc28c83330602007c94d402d98e601a483c402b824a00a420187b680130b5c42a400180120004025802d031e34ca000c0431aa600fc01d8d2d005e34ac06b802b001200046a680390b36166402881030e121b6c027807523f6348a028c009005a1624699404f808600bc695800902be06a46aa404b807634b40178d2b01ae010c6a9803f02061c24004859700b216642cd803b1a5a00bc69580d7005600e436d80011a9a002420888771a46057c03b8d551a4a10f48794043805e34ac004804301ee34ca021c04b008634940008d4d001210442c8830e80970024021845b1a49010e2cc859b007634b40178d2b01ae00ac01c80431a4601dc36d87090e021b640258d4f0012013c0288053102e494c36184b907ae0adc116822f037a34ec3938d39015e07a469e818d1a7d014e0048585005a19cc69940518b32166c01d8d2d005e34ac06b802b0072010c69180770db61e34055804b1a9e00242cb809b07c200b425c92791a65012e0048001076a3532021c0011a9a002420884410196010c2c2800880871094249402f805e00240008d4d0096348c0218d55087a495401084f7010e34c2025c009000235342208b4b1a61010e0ac80431a6500fe25c80090002353401d8d2d09761cf46a7402b8002353400480291a5600ac69c80271a46012c6a980cb0882165c0b48411007634b464e8071173616b46a7803f09c2355c25d8d3f0d1e2482025c0cb082204e40388016801300046a685970012354c209804b005205a46958139042e19f427d404b8096348c0288d330012354c029857f02b2)))) (q (q (ReplayFast.packedGroup 6 0x1b2435240fb975a1ae45d540f994be0d7c13b855b0aae2a2c5a48a95093218a207bc27706ea12642f3921b09322a7a079d0db104a16ea078c8d302da198a077d24d054e122a076c5291e4d03ae264825e81d314cc297825881cf039c60140358a5248aa003c00701d200d4553827f000e189c15180eb055e420c09f40eb8272420c27d4035806a09fc0759263064103ae00380e9840e0a2201ac27f055e03ac01a93a7224e0c0c067c5f5268500d613f8321211217c40038035012a17cc94b4035806a09fc1519082806b09fc15780eb0546033c01a82c92501033e00382070c1d001e31180cf0be2001c13f83a721120c8407681370c0e11fc2438485012603a43ce86ca81db0e9c159860708fe121c242809301d20e3c2fa83cd0495033e06790790bb6199a003c0070d5e4222003c2a304fe192481b82a304fe192400391450641005e0d98534800f09fc15180070cf20c840c385f50ba209fc2d383350eb9001e00384870d6d001e076827f000e0a8c3408a4d066a022c00b847d0acd03b6311827f064242241c791d9049603b40788534800f422407980ef071e001c2fa83cc81df09fc037806701ee03bc079838f211103de13f832121124cdc096866681e709fc190806d262214d407891d90c46092a078c19d053903be07482e481db07dc0f982ac81d7080442340e985ee0be400b402f826200ba06bc0d70d1a1a246e840d79b9a1a2c6f6405d8be2122a007d30d2262063c959818b00ba003c07e80c101aa139406785fd0bee0044579846d0bc903562f880c1831e139406040d181a21ae4364885d160d034606886bf160a025c63a40d19612025c63c40c1a61a03540c591312566017400780fd018200141d083ab216e0342060c18f018213946db8d6f12be373c0b08c910ed20e646e240c1819e001495585f30182035c75284310175035e4af815d02be32447ec876907323fd2060d00102be3a8203cc559199901de02c8bf719d5003e898818f01aa4c3427285870aae003c2fe80770bee00441e982591d3e01e401b8b1d0a462ca203cd131031e139400785fd0b0e01dc2fb83d301aa004412c8e9f0ab6155c986814923da0b8c3fa852300f1003e0c7855d0ab6155c2c384e50316033c06091312566017406a930d01fa035c0a490ab23da0b8c43480e901d62c4c3fa897517020bac00786c90bea2972075cefb1ffe40047209003089e12ec93e40e9a15644a4070d17b0895035e06b895f224e14b458987f5022614a47ac8f37007e3d72068c0d11fbd03764a8828113b1035e1ab8b19009900fe6cd8e75007e3b5a06ad2b3060903466dc815f1d25032e6fb8d6102be391a064c1490aaa4b1a061c66b17c502fe2728288817b2abc33740bb8ee224ba05cc0ef186d02de8068f0102e6391a01cc03911a102d680584ab1d4d02ce05984a9015d02ce7818e4902da3e5a057ce4f1e0d02a66b18d8502da369204dd2130cb102667ce8ee109763e62048d1892435020e2e0840f0b79020600885fd04b100462ff801080f30eac7f540739eba12b473a40118856017c0088073075e18ea039c01102fa01e4215807300be17dc1d684b103720204041809127664e8c04ac5730b26151a048c09102f21bc44bf4091810a07446f183c31361020e4c289ad137a27fa040c53902aa05644c289ad13fe069c6b5407980f200440be805f246217b203cc05f247d01ce0c1801080c705f4031864a802317c400885390a6610ac29380730c5606fc2ab805f00f2164c2a987ad0aaa413407e8cd9103a327c8ec91ed0bb2280c3608a0880f3004429c8533085601cc31585f7274601e42c2861680f3017c83285f708564e8c2938539037e16bc97d87ad012218ec54d819500ce1874933842d11c6280a039c18f0a4e14e40df85570be20ec2008c42b0bee01cc042817900f2004489885f107a644b41d1401180f201cc040842b010a01fc2fb818f22620f4c04183150b1200442f8930f0732172a041c42b0bee017c89883d325661bcc2f885e1261e063c2c48587129229fc527833b04f1020603c85f700e602140bc807f0856017c9a58a9907a206dc0c792b322620d544db85f1202616242f086ee80f301cc042808100f2020c03f805f0bee48fc029809506da0da41b88a3d14ae42cc541409582f210ac1e18fa7072a0f4c9238f888107017c4bf898501e248fc744407980e601fc215805f103a03ec02f8073010a01fc001881d208e192c2fb807902f10206793805f0bee01cc042817900fe10ac9a58a99036e3da41e884b31f4e21841e083c3077e18947bf81e7010a02040418027065e48fc43381a31d1203b424d40798cc22612039c5f100e501de02f80fc80e710ac039805f233a4c3c6df93470756373a039c39f1b59017e4e885ff0bfa0d3c2f8807500be299c5da808513a6060c0398bdd0292149c6cd919d1e4d01ce2f889d1069e017c03a89d3030617fc53385fd176a02142fb8beb25860f445e383c30a723e9c8ce8de280bf1a5403b85f10bfe17f403a807314e2149c558850113a20c941a785f7029226340c1836300be3c9c7a88711256644c4987854302ca0bfc2f08f3700563d841d58b6b155a05347a1407380ee140403a80730be22744192834f0bfa17fc0a48079012a279404c90b30aba071456a86df180902664f28b6b0ab60c2c3104095810a) (q (ReplayFast.packedGroup 6 0x242ad855905a2154c25c856b0bea01640608039007a052496c92c125660174988932b002e03541a181b10de6045c723901b1fe2407c7e08b9f01621a3420181e9256d005e98885f504fe17bc00b405da2624b642fa917f049a052c3908135068e017201ec01105a2156400985530ab6016c2c38059018216242fa80090bba2b442348f5d1c423d6406c835b06b20c4c15191b109ae00f47ab8f43089e1a3435c8c7681b30d0c7a440c1a58e000a02cc529005d004e008805b0012156c2ac82d10aa6001402c8529017a47dc00190ab006201f42fa84c5099a085c009835b123102f600880590a5217744b2864b22fe05240039313069202f2049c0030c95016e008805b0d7e156c002861f0306154c03b85f51566141c635408b904e013203fc43f0c4d016e00285f50022156c30f81830aa601dc55b8507188e17cc0024049a582324201ec01105a20bf499682a304fe41e48418049000e1204150834d0f5a014a002c0110ab60012018d1d9258e164a004d24d001100be008807680130044004855b0aa601da004c009007a00ba004c01105a200bc26e80310aa62a1403f84cf097215ac024846100b63c9c7ae8f571cea05fc0048f55095a0ecc1e2841f212e426202dc0110ab6187a018c02f006200f609790708063004429185290aa6133c2ad8049225232a424086ac805f00442a982d1018220740a48053022600442a982d101822074855814900a601842ac84cf0092024c221891922fe1374440803d09be156c25c8131005e03644118aff07f208d401888fb0736049c6d688b5024a02ac02d40318022104401883cb049e17cc2d9405b802215ac15a81dd0116016a06cc0110a52148c096822a8183030406c934681830044060812f261a156c168895f02220eac6b940c1802204bc2a980c1029104b60088371195104ae0088181025313dc151908a8183018406041279d1212dc9be41238022297c3648a5c82430044088411f8022001208ec01117e103760388afc80230374008821882370d8c275836903822d5a08cc36b12060dc459340dd802218ca028c05101b9044e1ca84b082132e7468640f1866e0ddc1058529229502e60a4831512f213644b240ad81e23b7471281731f0500462f8801080e701cc7aa408193921a644dc405f8cf61292008c05f0102155c00084e5002217f4612405f8002017c2fe80810aae055c12c8bc7015a17fc53f405f8bfa1394291805f00222c842bc89e4815b020418e825515c2156c859919500662daa040c695021202042fb819b029e2d1c51480ad0e2217f485f8751017102062f88c3d0be220b42ff85410bee0204008805f0bfa2c9453a8c37042617dc2a080110bfa30dc04085530a8200442fe85550c4215040088c0b092a150400889eb00be17dc08c81131876311427387c6823329d456d853f0bc647a2089c1910bfa27ac5b884a7164903fe07f88b51f4a12ac7404111a5ee044202cc05917ed044665286bf195103f600080fc821f274c1608a02821b0eec1f784850c4d042e3388ba8820f1ff43d0921a8207457400140918a52424c91a4087a2ba38a418a8e2680f30f6404b8e4a80eb44c495985de80031b4c08186c10dae03d408580910dae03d4360807500f2040c0008c0f0306141c2fe8c448003021c08480010bee096c08385950bd2165c31a8d030cee42c485a835d0c822be2083c1090baa140c0c185070bfa2b5c61a90b30ab619745b682730c410006281833904220d542fb8001020d021e12d833f021a17f461393df010d043612d8503021a17f461380110a2a1ecc3178aee821b0cfc04385fd184d024636b80f50d8201d403c810301220ca436b80f50d82040c085c5570a8217f40088c4481230244084c4e500bd024608485f70a06024408590b30ab617fc52e8a8909ea05e2085c5ff148502462ff836d012e108c0c180910ab62a22083c4230672180c2ea81072166156c08583630619042e5af8bed09ea2f5a083cacd064e2be203ac611116601e4081855709ca156c50685f7144a285c24c80750a06108c34b8a050a4643043ed87d90fbe114414890ef145a270c858912706ba0de44ea407980f2041c36b80f50aba27ca083c61100f3184c03c810715e2303c2aa86c118ed041e03c88b30aae157462f4079820e1b0436b80f500f22f042ae8bfe80f31b5c07a810300f2042c2ae85ff14f1042e2ae8c4f223a17f4603407986c61b5c07a86c118ee042c3ba86e30bfa311420f921b00f1042e8bb81098bfe2ad2083c1030d36184c36086d701ea139403a85f70a06041c0b381a4820f15742ad8c6918ae13d48938b7682071b3408140f78cea1a4c2e9869d01ed040e36988970c262f9c00281090ab642cc6658107175619d40858c75021a42d41c285570cee040c1b28d170932108c26184570f8504365d5830b17f9042e30980050aba2f9a084c61317ce0014084855d18e904263098be7000a04242ad8cca8213225c582809706da184c24f800517ce12e40848107021604343a7872302f5043604b8341046e0f541b281bb0cee1702085c09706da15f43d34109912e2c141b68613093e12e4002855d0cf631d408487730fb6184c002855d18ea449c2ab8bfd0c72040a084c0970e9a1e8c1a0823707aa1c7c1b241078da6289a081c6130c12159207fc8b5095212bc74340fd85fe) (ReplayFast.packedGroup 6 0x17cc0dd86210326030c03c819f034e095407c40c38d921494656400d801a030c067930c8187156c00690e521c242c483580c30aba0fb400082df008208d40f640c3822203c487280c281e3071c0d840c3a162156c2ae803f81861b245168a0d13aa00fc4f940c382f606b40de817906fa06d204bc999133e06c44cd8995134614a45f7400d801a155c27290e5022242c42ad855d02ce025c0618abf157a2b0c5608185158a2fbc29285f31575030e088816706d215742ad90e509ca155c1f681770351025e83583ed04a601e4080820b06ee03c40618097047639443a486a11041030e1bb810718a6030c11c86a11f9d041e1bb80f7020a317c62d81c3044103c6129810701e22dd2083c3770416025c11d8e510e921a8482284f882032f8c0808b5b16ba2d645af8bef0a4a17cc5ab410186f6070c7b78e3302da025c1108bc080f301e45f181c5037204040cf407984160ddc03c81bf030219340e0407980f2055c18881b680f30ddc03c81050442070c0fe81070329059e8728111043a059c0e3c6c91345059e872811104a642c43648a2d1386059c4ea403f8d920df44e1400d800215741f6800d16d6071c0e9887f007d074e2ab81110291071e2ab81110292156c71c84e502220ef493386530f760a6a006c001022242c42ad855d056e11142a78557001a05de3a38e3904d9003612982b7001a05dc1f681a9829221fa0bbc693056e11144e989a1142a28ac4f8820b084642ba0b3c32d0471044604f86b0801b003409f409f8d5e002201fc00105fe1b240b1402580020092004c0092365009617f86c9001b2dac0b18131026e040408840098cf219ec3a38645004a15740ea82110cee00348c38001013e190c48d82fd265e4ce400486c905fe17cc2ab84e520f207940c989651345002617e932f26720f8c1f78747230e074c01f907900120ebc7148f6f1f3208c40f0407982d205dc0d28167020206a2016cac517422e3c5bb81230b2e1752006c0250cf6027c0ea86790e8e08d427285570c8a15741088677050e42ac0ed83f1008a1b2400689c303ea285a006c6c9004a155c0ea855d0cf600345628b8f007a2dda006c6c9004a13942ab802d0be60032022c1d3007e01e41198168807f05e401f8045036901e611b8185038e01e40c0423785de09c211ac00105fe2dac36482ef03a609c40b141f58a5200b20eac0250aba19dc32293230aae07d403e915121a601a414381d483eb00942ab82870cee093412881f503a908ce0bb81a5217a059a0c3c6c9030d08867758455241e3f343468fc4804b151c67a82190cf619dc33c86cf0daa05a40bb81ab046600940b383670e9217cc8568220804b191401242338daa19dc36781770cf605a404f86450ac206a4032810102ce009601293a68187314c0e18b72813f027c33c82330d3e030a119c6790bea089a108d15d064507b65c28c550c8e2b9a04fc67b0cee19e404f82270be618840f681bb17b6055c3648cc083db2e1c36481be837706ec3648ae8813f08cc33d8211070a027c33c86210c8a4c8c9d381ed004a155c0428235037a16a40cc42358a7a1b2439a8de0846719e42f982268203070c3058100845f38e440e422d8b960e94362422b9e221df4787422780020bfc36482268213045c13b813a8023004408440ef802203ba07ec01101f9089e008866481f3004407c40fb802203ea05dc0110175089600886a484470044115422180221dba10fc01116250876008826a842b00442514213802224f2106c011069508260088a52840b004458c420380222d8a0fec011149107ee0088a5a83ef004429b41f3802208920f8c01112e507be008895a83db004494b41eb8022252a0f4c0110915079e008876683cb004412b41e3802225820f0c01115bd077e00890c683bb004418f41d380224c120e8c0112251072e0088d10839300441ac41c780222e8a0e2c01116c107060088b90837f00445c441bd8022283a0ddc01115d506e60088bc2836f004462c41b5802227d20d8c011134906b600889c48357004455941a9802231d20d3c011199506960088a36834700445fe41a1802233e20cfc01117b10676008854a8337004450c4199802232ba0cac01119bd06360088a06830f00445cb418580222b1a0c0c01116f105fe0088bae82fb00445f4417b8022275a0bcc011145d05de0088d1682d300445d5416780222c120b2c0111a41058e0088a3282bb004458441578022330a0a8c011199d053e0088c00829b004468c413f8022331a09dc011174d04de0088c7082630044580412d802231e2093c0111a3d04960088ab6822f00445fc41138022338a088c0111a29040e008835a81b300442a840d5802227a2068c01116dd030e0088a8a8183004463f40bd817a030481184ab1d5d030625684a91d6502f65aa902881630a6c134891880ef3bfc80481731c89013e008804e80cb0044510405d8022187a02dc0c3138100fe0089324806b1c644b240139be6055470840099e620192002c011000a004c02d80090ab61564168855300ee17742948103017a05f434280350fbe1c9402c817706ba00fa02cc01101a100fe008855900260b4402d85530ab6001403b85290206394400480bd007e0e54720403f9ca21c841cc8e3a807b14a45ea4039807e3d6200bd13319ba164a009c0050022004c2c3858900b6))) (q (q (ReplayFast.packedGroup 6 0x22744b280a9004e17640ac820f1c52011c7ce809901564ada089c033159216bc6184111806a38bc087c1531bf5021e019808702aa056c5cc408799aa021a080c04b005d03ae00080ce81931c8498681350ccd023e15180eb09a9016e58f801992d20402007c08f031e006404787bb040a003c9a581490aae0004062805a80ef4a94097818f0ad644c49a581490066143c2c480050aaa032403b83e90116002c721900b200e3bf405a844f0976122429e81b6821b056c0b088e682170524287803319b2015414c85af01162244080d2171dbd023e0008019020201ec06780c5011d040600c81490f76336491f8018807705646c1816d1ac1004e0098e20802f005c01940198f7604041028033021613942a3803b1036411c832802520321d4c00c92a88077040401d410b8202081401989370536411c2d78024821304bc0074107800202e2080c7bb020103f607e804c8203063c10284e5001e019c09a804d000203f606780d4812f3d247a3868d03c901762b380050ad100ee2d78033040a0094823829b09ca062478d403380761b3436780330a8d00ee01d805c807f087c4ba803f01fa1fd4040855d012e1b1c48940fd807e155c040403f843e1ae458a401b807e006a019c033003503e6319801a80eb184c03a4007800e006a05fc0bf003503de0d7801a81eb065c00d40f18816006a076c289003503a6309826e81af109400d40d5904e006a067c5f5003503162f9801a818717bc00d40b98902006a05bc47f0035028e243801a813b189c00d40978686087a048c0e90405022e8068f01016e05bc9638f92810318cc10c4065840215c2015c15f0055006e2138065000a006a032c4290341006e00d813b105a049c36881a1007a002408b83870aba04c40b18989026d006e4168127056e08642ae8137027e2dac0b1801b0aae044a00dc00906ba041424c842300360e143438130803712640828117021235143b0856f05fd004649b923f08e5002e005860f0d62027c33d808080170e541cd800900ca0d8c1b8836d06d2017c046801102ba022c004811f0bea006c0c8814d2622059408182a3012229340a1800b0be64bec0a885ef234202ec0e580850c9e171c2aa807f21a60f6434882d5039a3724271922701ad0246004811f0bea006c2f98009005e141c05d40118012047c2fa801b0d92047c2f985ef0176004429e90350e2e1952046c0fb0d9205fa045c14f02ba46c40bf408181021b5436781a306be05a2040c0f5030e1b241af817c80830104126407f8d0a0474096406f80de08aa03ccaa7023d01be2488433085a3622032c0330429006e00d812480bf1d140a786bf0345016e09a813d00de13941e5805784f20482025c527017500fe14b80068067017401986c9007e017401986c90ab600341a185f30bde279c0b58a24807f155c50b403b806600040b1403380ca156c0de818d034a19a427386510066449c2ae8557035a00ec0cd822305de474c08587a90fb205e41ea87e926ce202a019c5f30066157401d403381aa01942ab855b037a10740bd819b093200fc8598033035900fe2ad81bd03361264004835d02f606c410582130f8100f61c18008807723840da402599ae3c6a00dc01b013a00ea00dc0250076006c01e86c9007e156c00d83431502003432b8090807f14a40c18343031e06747c98f9f03d603b201ec03b003614a4012818306860d741b480090246063c0ce867b1f2603b401892d90c7e451402b807d017100ee36486b9156900c60e4865902050096364898e803702743648a92801b003400d80f5141a069c0128ae90aba155c62b803d1959009600d80f500120d740d38015070e2f5c5c38277236e155c656401b8d9e069a006c00d199900561c28008801b1ae40d34009801a1ac400490b301fa006c00a84852262081a00dc00d004a09842ae90b30d62002400a85f5029600c400d84e50ab600fc2c48481011a00ec3a3822e807715742ad90b1001a42cc2ab86b1001206a401d403f801a1ac400480150bea00940a5826309ca155c1038135029207240f7808a80370034858801b198900c627291f70c4600c41038135005b07240f7804c804b00342ae824d005a0314051858900364a2430c4015801a42cc85880150ab646342c384e30d6200242ab855d035205d402d843901020874294810a802b009400686b1001242cc2ab90b10ab615742f98015007705d402d8439010207dc1844015804a00ec00690b3154e0f8c2ae806b0146006c2fa85850bde1b9402591510826106c27285f323ee156c8c685870d6200241228aa906a6046c1d68393002a1aac5b4403b801a15748fb85850b0e13940169153029604e440e402d801a42c4205862703f20922012c00d216600045b582ff0ab646342c285870d62002427285570aba0894087894300be00944b28521178e03dc63d4025a3ee028c8a88aa90a4a0834520803a801b43940064017972a3882006d0b10ab615740068025044d0036016800d0c3215742ad90b10aae1ac4004803f005a1394006920f0352005c899807e808b14a45b2402d8d6200242ab90b10ab61574016803f807e025a016c00d0b12189c01090b103b217d42ad90e10aba337435880090aae04342758079008a1b2401681051de20eac77a40798aba156c8588cdd0d62002400685890c4e076427285570bea) (ReplayFast.packedGroup 6 0x40c0e48013007a46c4012801900b2005c054826d011e081a012c01109ca00cc0498019802203ac272801b053607248d8803d103a308c00980190065006e00884e5000a03ac0198e39003607240f789371846009200dc011006613940028e39012600f48d8801b25d2081c033802e8037006c01e8011006613940028e39012603ac000802f106e2bec05c8a31040d00be000802e803700448d8803d006613940028e390126018c70880198002011c02c4011800200c401e801925b242ac2728005001203ac01980c500a200449018103009e006c65580c301b6039c0e883d10f9a24cc02988890175006e075800500324b64018803d00ba002427280112406013c1928051018a42ac00d92b32262161c01a80f108be027433f85b905d100d68988033019a4b3c2658036803700cc0808034802303ac018803d0012139400c8051018a42ac18a83810022006c07a805b0176079c116405b8b9602ea027d1ed01de01b4025c0c30365006602585550062050428884e5001200f414280eb0066006408181eb0e66013c10392690002015c02885d922a601e40784051818a4bea027c51101d6006408187330096139400492b32582017c06280e900ea11b200cc04b0aaa14442728031007a0a14075803326224bd400c92c100b20c6c0388209019500662aa803126220a1497a804b02821394004803d0066081c93480590032021c08840318062012e004922500d100c600780eb03920524599804b0aaa143c2ab851104fa07bc0188033055e01c417c82d50116042c98685ab049e161c02880b50241012e153924d168100c6018800e805b00b404040478aaa00ba01dc00315a100be01780c5009500c60a485110e55009e0c78001017d0066019835d1232494400c810d12c9002e3a391be8013002400580010155002e2c484e5001601bc48c400b8002493401991d90b12139400a80a30172013c05d802700164c4a013c53d001600ec6d18085019e00c2005c0cf0412001c0f74009806647642c2858909ca002c013800900aa24645a5844100d602e2013c58923b2002c019924d00b64ccc1d080ac801700cc00291d90b0a1624272856b0016493483d80ad008e1a3418b8395004d002e005806f820e2d2a005c3250b1213940058b5280d70b1c07f827902b605c4087406989ca498c2c9404f81d64afa008c01500ba004407582088023003c06280b709ca0c548558011019e4bec02786f3254a03d413c81d10d8a0962027c00f018a02dc06792fb09ca0d74029921d040d00460078315009203ac96b804f00210126034806b001e01bc14286a9031e01a4035800f00de0a1437984e5007e03ac024406f8636003a035c069019a4c3496780c900ed01a60669079259e063c0348667055e2d040a48557063101a60c784e5001e033496790790fe603ac96087dd052e445401f8c9080cf154c2aa89430149017e00080418046160c2c385890aae037c898805f0242010405d405f876e1012020c0af00e610b425484af1d75008e28892250aaa4b1c2c385890b06154c2ab805f01d64acc898802300d201fc05d81210a7201041048b508083019c13f8041043501a62aa85570aa616242c38583226229bc4209225258e00cc055803701860f4a01bc121017a02ec037853902e621f4586402381d6489486d83e907de00dc01180c30e6618540d9918303d1017e2c192c30a2248942aa92c70b12160c01985530aae048403f80bb00be44c4007853907d2019c1b1821a808344c401982af00820c6c4a84067839e191405580dc80af23040ff809c806f040c10480568063049435f81aa805b000400a401d811a1afc07d40158ab602cc00a803d0cf6139400e803700621fc40164037802a02cc2ad803d0cf6139400e8129001d00b60a480cf005900c6007827d01320aba00ec00f029200742c980a30172019c06b822e803b003c1518217013202c200ac037002a01a404f84e501d600741ce875900620a6a00ec0c5006e005403484e5003a00cc05981d10c9500de00a8069003a03ac019855b001202cc8bf8747000e0824071401580d203ac00a80b30b1244c4959829701e200dc96c90ab10d20a0a01bc06901d6005414b80c5233a44c49598589018603c401085870ab6438404f84e5003a157401980b300d600c41dc80f310d2020c01b81e505de01160fd804501a1020e7a18f3f125a07940f186210f560414063406b81d60c84041827f041101a62ad800901661394357806b00d1020e04b8f3a80d705242c480210132033c0f7806b019a4c3409a80fc80d707bc0a48f3b07563cba010c72100420272034c149001e0a8c57b8033013224dc2d78025019e07ba033c0330126164c05180b901ae079440e893710c61a341508112803b157400a803d0ab602941f6886b014e01ac0348067003a020c07b40e3807e0bf456c40c78d920342059c55701f102be7378f5309563d52041c677010502ae06781ea805300a4959812f261a43848be838f003e038c072824b01d60c840eb867d0061023e09982a3011e135416e92828153183c00080b68087438490a80e505462104021933105b20772021c12f0316031c4208e390b06010c0008099819e0722023c4bf015d009e43f85d920f602b459f896501520264013815908b2436c7148047119a3e7410780b3015643b204cc0ad167e)) (q (ReplayFast.packedGroup 5 0x1400a80b3247e06740758012800f002c0028009013e002c0018001000e0c54358400b8012000c0058315001a03ac00792250ccd002e0c7800900160034075800f153a000413f80570562004406280408023000400480eb050e012a007c00f0006040c1048048801f063c006800b0022000c07592c1001e040c104803f09ca3242007c00901d6063c54e8001013a0034005800304fe0ac400787bd018a008c96c400f8002030a006c0112655002e91280028013000c00492250012000c00080112286063c959913102924d2c2c49183001e03840114009805a001600080ed09ca000c002800900d100160068003000200440758013000a4cb495f891903d6002c8a8807d014202dc0329281012900160068017000603ac009866703d607a415180010022002c0028019003e0504069805d0d06117406187bd20fe16fa00cc0050006002403e827f000200440a385550136454c1088683013a16dc124400b8066004419580610015005e075800300020142009c01105fa00fc081820918c90036008838b023201545a982290391000e07580130032005c0e4802d03e2004c0068001002202042c484e5004200a41c7895f003a000c120801b004a057c73282bd1cb1009608a8d7e803700cc0068d9b005639d2001c001003603140014013801a0004009802d1846005c08181c904fe07c4006800100220e3c06a80c50a36092c99682b1018641fa00bc025235a0034013881b031e07bc00b4025804a009e00c800d0536153c22480d88033000400c4025801a206c104818f002f13940264013817e2072006c00d09ca009c006c00d000203ac0628836801b0004062800d01220034008839d0066063c049400d80220e74006801300070014000801500660044049803b0006162404e804100ba117c26d86ca802700140008011073a00cc00b85890b0e010400981e51daa00441ce80250d1a3b22012c0010022008200bc00500220e740198937002e004c0178cbb004a044c15087e4804b004401281050d1a2db429e8168805f28c42894025800a18840ef853d018100360028001002a00441ce80330f4a24dc0498453002e30c400e810505de003200bcec502b235fa009c011008a041431085270a7a0662007c07b001e4d2c04481f30289004604080010022004c2c48025002e04d49869131256603c433f812a804b03ac08190cb001d005e00980170037000400a80c500be040200bc0eb0022004c01280170b12161c272803300063d7400d80391e6d009613e8721052e0abc8d881c88037004c00080eb003303148ce40178026001402181088027004427280eb0066006c40e829b1846) (ReplayFast.packedGroup 0 0x4001800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26333 : (runProg 6 (evenMask 217) (s26333,get4 s26333 0) p26333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h14 h32 h64 h78 h79 h96 h106 h111 h118 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26333 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3800,Z7719,(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R (R Z5016 u79 79) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5586,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u118 (R u117 Z2789 117) 118),Z6905,(R u118 (R u117 Z2789 117) 118),(R u118 (R u117 Z2789 117) 118)⟩⟩,⟨⟨(R u14 Z237 14),Z4218,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u121 Z1270 121),(R (R Z5154 u106 106) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,(R Z5761 u106 106),Z2070,Z2070⟩,⟨(R u121 Z3041 121),Z7074,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z500,(R Z4556 u106 106),Z500,Z500⟩,⟨(R Z1444 u124 124),Z5308,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨Z3384,Z7253,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z760 14),(R Z4906 u79 79),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨Z1590,Z5474,Z1590,Z1590⟩,⟨(R u111 Z2482 111),Z6749,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3633,Z7434,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7771,(R u65 Z32 65)⟩,⟨Z1116,(R Z5040 u79 79),Z1116,Z1116⟩,⟨(R u53 Z1883 53),Z5679,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u118 Z2898 118),(R Z6928 u13 13),(R u118 Z2898 118),(R u118 Z2898 118)⟩⟩,⟨⟨(R Z328 u79 79),Z4290,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1326,Z5177,Z1326,Z1326⟩,⟨(R u121 Z2126 121),(R Z5784 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3174 64),Z7122,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4609 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1498 u85 85) u125 125),Z5359,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨Z2354,(R Z5872 u124 124),Z2354,Z2354⟩,⟨Z3464,(R Z7300 u13 13),Z3464,Z3464⟩⟩,⟨⟨Z864,(R Z4933 u79 79),Z864,Z864⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5500 u124 124),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R Z2581 u54 54),Z6782,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3683,Z7459,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z5067,Z1160,Z1160⟩,⟨Z1963,Z5704,Z1963,Z1963⟩,⟨(R u121 Z2934 121),Z6988,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4346,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,Z5214,Z1363,Z1363⟩,⟨(R Z2214 u47 47),(R Z5808 u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7163,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨Z644,Z4660,Z644,Z644⟩,⟨(R u32 Z1515 32),Z5401,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2377,Z6495,Z2377,Z2377⟩,⟨Z3531,(R Z7348 u13 13),Z3531,Z3531⟩⟩,⟨⟨Z930,(R Z4961 u79 79),Z930,Z930⟩,⟨Z1724,(R Z5539 u124 124),Z1724,Z1724⟩,⟨(R (R Z2665 u113 113) u119 119),Z6827,(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩,⟨Z3719,Z7527,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4118 u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1215,Z5106,Z1215,Z1215⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R u121 Z2977 121),Z7049,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4493,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5273 u106 106),Z1389,Z1389⟩,⟨Z2239,(R Z5832 u124 124),Z2239,Z2239⟩,⟨Z3333,Z7193,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z671 14),(R Z4709 u124 124),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u32 Z1555 32),Z5429,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2441 111),Z6721,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3574,(R Z7393 u13 13),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z976 4),(R Z4994 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1791,Z5564,Z1791,Z1791⟩,⟨(R Z2718 u124 124),Z6852,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3756,Z7655,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7735,(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R (R Z5020 u79 79) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5661,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),Z6910,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4230,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5162 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,(R Z5767 u106 106),Z2077,Z2077⟩,⟨(R u64 Z3069 64),Z7078,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z515,(R Z4572 u106 106),Z515,Z515⟩,⟨Z1469,Z5312,Z1469,Z1469⟩,⟨(R Z2320 u13 13),Z5858,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3424,Z7261,Z3424,Z3424⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z4914 u79 79),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5479,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u111 Z2489 111),Z6758,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3641,Z7440,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,Z7787,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u118 Z1122 118),(R Z5046 u79 79),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u53 Z1891 53),Z5685,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2916 57),Z6937,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨Z1331,Z5181,Z1331,Z1331⟩,⟨Z2147,(R Z5788 u106 106),Z2147,Z2147⟩,⟨(R (R Z3207 u125 125) u128 128),Z7129,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4620,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1502 32),(R Z5370 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u14 Z2358 14),Z6125,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3489,(R Z7305 u13 13),Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z4937 u79 79),Z885,Z885⟩,⟨(R u32 Z1623 32),Z5505,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u118 Z2599 118),Z6786,(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨Z3690,Z7470,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4080 u79 79),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R (R Z1177 u85 85) u119 119),(R Z5078 u106 106),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨(R u118 Z1970 118),(R Z5709 u106 106),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),Z7001,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩,⟨⟨(R u68 Z372 68),Z4364,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1368,Z5228,Z1368,Z1368⟩,⟨Z2219,Z5813,Z2219,Z2219⟩,⟨(R u64 (R u32 Z3277 32) 64),(R Z7177 u13 13),(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4670,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u14 Z1519 14),Z5408,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6519,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3538,(R Z7358 u13 13),Z3538,Z3538⟩⟩,⟨⟨Z941,(R Z4968 u79 79),Z941,Z941⟩,⟨Z1736,(R (R Z5548 u106 106) u124 124),Z1736,Z1736⟩,⟨Z2671,Z6832,Z2671,Z2671⟩,⟨Z3725,Z7595,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4158,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1231,(R Z5112 u124 124),Z1231,Z1231⟩,⟨Z2038,(R Z5740 u124 124),Z2038,Z2038⟩,⟨(R u57 Z3002 57),(R Z7057 u13 13),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4516 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5282 u124 124),Z1393,Z1393⟩,⟨Z2248,(R Z5836 u124 124),Z2248,Z2248⟩,⟨Z3351,Z7200,Z3351,Z3351⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),Z4718,(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨(R u32 Z1559 32),Z5448,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6733,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3579,Z7407,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z984 4),(R Z5000 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z5570,Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z6872,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3778,Z7674,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7743,(R u65 Z23 65)⟩,⟨Z1076,(R Z5028 u79 79),Z1076,Z1076⟩,⟨(R u68 Z1857 68),(R Z5668 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2822 53),(R Z6917 u13 13),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4242 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1311,Z5168,Z1311,Z1311⟩,⟨Z2081,(R Z5773 u106 106),Z2081,Z2081⟩,⟨Z3076,Z7107,Z3076,Z3076⟩⟩,⟨⟨Z543,(R Z4585 u106 106),Z543,Z543⟩,⟨(R Z1473 u13 13),Z5320,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u111 Z2334 111),Z5862,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3451,Z7279,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4920 u79 79),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1611 32),Z5486,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2498,(R Z6768 u13 13),Z2498,Z2498⟩,⟨Z3649,Z7448,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,Z7833,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R Z5051 u79 79) u124 124),Z1135,Z1135⟩,⟨Z1939,Z5691,Z1939,Z1939⟩,⟨(R u57 Z2921 57),Z6944,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4311,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,Z5189,Z1338,Z1338⟩,⟨Z2157,Z5798,Z2157,Z2157⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7140,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4632,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1506 14),Z5383,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2362,(R Z6253 u13 13),Z2362,Z2362⟩,⟨Z3500,(R Z7334 u13 13),Z3500,Z3500⟩⟩,⟨⟨Z911,(R Z4946 u79 79),Z911,Z911⟩,⟨(R u32 Z1627 32),Z5521,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2623,Z6796,Z2623,Z2623⟩,⟨Z3707,Z7484,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4094 u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1181 u85 85) u119 119),(R Z5085 u124 124),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R Z1998 u47 47),(R Z5715 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2949 57),Z7005,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4398,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1374,Z5234,Z1374,Z1374⟩,⟨Z2223,Z5819,Z2223,Z2223⟩,⟨(R u64 Z3281 64),(R Z7181 u13 13),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4686,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1535,(R Z5415 u124 124),Z1535,Z1535⟩,⟨(R (R Z2400 u78 78) u106 106),Z6545,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3543,(R Z7366 u13 13),Z3543,Z3543⟩⟩,⟨⟨Z961,(R Z4972 u79 79),Z961,Z961⟩,⟨(R Z1763 u106 106),Z5552,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2692,Z6837,Z2692,Z2692⟩,⟨Z3730,Z7633,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4174,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z5134,Z1235,Z1235⟩,⟨Z2052,Z5748,Z2052,Z2052⟩,⟨(R u57 Z3013 57),(R Z7062 u13 13),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4533,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1403,Z5290,Z1403,Z1403⟩,⟨Z2268,Z5841,Z2268,Z2268⟩,⟨Z3357,Z7229,Z3357,Z3357⟩⟩,⟨⟨Z713,(R Z4723 u124 124),Z713,Z713⟩,⟨(R u32 Z1563 32),Z5453,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u64 Z2468 64),Z6738,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3593,Z7419,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z990 4),(R Z5008 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,Z5577,Z1817,Z1817⟩,⟨(R u118 (R u117 Z2781 117) 118),Z6884,(R u118 (R u117 Z2781 117) 118),(R u118 (R u117 Z2781 117) 118)⟩,⟨Z3786,Z7693,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,Z7754,(R u65 Z28 65)⟩,⟨(R Z1100 u54 54),(R Z5034 u79 79),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u68 Z1863 68),Z5673,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2876 64),(R Z6923 u13 13),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z302,Z4254,Z302,Z302⟩,⟨Z1317,Z5172,Z1317,Z1317⟩,⟨(R u57 Z2095 57),(R Z5777 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7116,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4594,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,Z5338,Z1485,Z1485⟩,⟨Z2350,Z5868,Z2350,Z2350⟩,⟨Z3458,(R Z7296 u13 13),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),(R Z4928 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5493,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6774 u13 13),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3674,Z7454,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R (R Z5055 u79 79) u124 124),Z1151,Z1151⟩,⟨(R Z1949 u54 54),Z5700,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2928 57),Z6973,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4330 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z5208,Z1346,Z1346⟩,⟨Z2189,(R Z5804 u124 124),Z2189,Z2189⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7154,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4640 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),(R Z5394 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u14 Z2366 14),Z6361,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3506,(R Z7341 u13 13),Z3506,Z3506⟩⟩,⟨⟨Z916,(R Z4955 u79 79),Z916,Z916⟩,⟨(R u65 Z1700 65),Z5530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6819,Z2649,Z2649⟩,⟨Z3713,Z7512,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4110 u79 79) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1191 32),Z5095,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2008 111),Z5723,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2953 57),(R Z7037 u13 13),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5256,Z1379,Z1379⟩,⟨(R u111 Z2228 111),Z5826,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3317,Z7189,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z667 14),(R Z4700 u124 124),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5420,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2432 111),Z6673,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3568,(R Z7384 u13 13),Z3568,Z3568⟩⟩,⟨⟨Z968,(R Z4978 u79 79),Z968,Z968⟩,⟨Z1782,Z5557,Z1782,Z1782⟩,⟨(R Z2714 u124 124),Z6843,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3737,Z7639,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4190,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1250 57),(R Z5145 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2058,Z5752,Z2058,Z2058⟩,⟨(R u121 Z3037 121),Z7070,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4544 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1423,(R Z5300 u124 124),Z1423,Z1423⟩,⟨(R (R Z2291 u106 106) u124 124),Z5848,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩,⟨⟨(R Z730 u47 47),Z4730,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1569,Z5462,Z1569,Z1569⟩,⟨(R u64 Z2473 64),Z6742,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3613,Z7425,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5012 u79 79) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5582,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u118 (R u117 Z2785 117) 118),Z6892,(R u118 (R u117 Z2785 117) 118),(R u118 (R u117 Z2785 117) 118)⟩,⟨Z3793,Z7707,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z7723,(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R (R Z5017 u79 79) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5655,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2809 53),Z6906,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z243 14),Z4220,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u121 Z1271 121),(R Z5156 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R Z5764 u106 106),Z2071,Z2071⟩,⟨(R Z3050 u124 124),Z7075,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z506,(R Z4558 u106 106),Z506,Z506⟩,⟨(R (R Z1445 u96 96) u124 124),Z5309,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2316 u47 47),(R Z5854 u124 124),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3385,Z7257,Z3385,Z3385⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R Z4909 u79 79),(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨Z1592,Z5475,Z1592,Z1592⟩,⟨(R u111 Z2484 111),Z6754,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3635,Z7435,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7772,(R u65 Z33 65)⟩,⟨(R u118 Z1118 118),(R Z5041 u79 79),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u53 Z1885 53),Z5680,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u118 Z2901 118),Z6934,(R u118 Z2901 118),(R u118 Z2901 118)⟩⟩,⟨⟨(R Z329 u79 79),Z4294,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1327,Z5178,Z1327,Z1327⟩,⟨(R u121 Z2128 121),(R Z5785 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3183 u54 54),Z7123,(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4610 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z5360 u124 124),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u14 Z2355 14),Z5989,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3465,(R Z7301 u13 13),Z3465,Z3465⟩⟩,⟨⟨Z873,(R (R Z4934 u79 79) u124 124),Z873,Z873⟩,⟨(R u32 Z1620 32),Z5501,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2582 u54 54),Z6783,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3684,Z7462,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4056 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R Z5070 u124 124),Z1161,Z1161⟩,⟨Z1965,(R Z5705 u124 124),Z1965,Z1965⟩,⟨(R u121 Z2937 121),Z6992,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4354,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,Z5217,Z1364,Z1364⟩,⟨(R Z2215 u47 47),Z5809,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7168,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z645,(R Z4662 u124 124),Z645,Z645⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5402,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2382,Z6513,Z2382,Z2382⟩,⟨Z3533,(R Z7349 u13 13),Z3533,Z3533⟩⟩,⟨⟨Z935,(R (R Z4963 u79 79) u124 124),Z935,Z935⟩,⟨Z1729,Z5540,Z1729,Z1729⟩,⟨Z2666,Z6829,Z2666,Z2666⟩,⟨Z3721,Z7574,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4122,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1218,Z5108,Z1218,Z1218⟩,⟨Z2032,Z5734,Z2032,Z2032⟩,⟨(R u121 Z2979 121),(R Z7053 u13 13),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4498,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5274 u106 106) u124 124),Z1390,Z1390⟩,⟨Z2242,Z5833,Z2242,Z2242⟩,⟨Z3337,Z7196,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z672 14),(R Z4711 u124 124),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u32 Z1556 32),Z5430,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2444 111),Z6722,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3575,Z7398,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z978 4),(R Z4995 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,Z5565,Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z6859,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3760,Z7656,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,Z7736,(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R Z5022 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5662,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),Z6911,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4236,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1288,Z5163,Z1288,Z1288⟩,⟨Z2078,(R Z5770 u106 106),Z2078,Z2078⟩,⟨(R u64 Z3070 64),Z7080,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z517,(R Z4574 u106 106),Z517,Z517⟩,⟨(R Z1470 u13 13),Z5316,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2321 u13 13) u47 47),Z5859,(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨Z3425,Z7263,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4915 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5482,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2491,Z6760,Z2491,Z2491⟩,⟨Z3642,Z7442,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,Z7804,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1123 u85 85),(R Z5047 u79 79),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨(R u57 Z2917 57),Z6940,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4308,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,Z5182,Z1335,Z1335⟩,⟨Z2149,Z5792,Z2149,Z2149⟩,⟨Z3211,Z7132,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),Z4622,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5378 u106 106),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2359,Z6129,Z2359,Z2359⟩,⟨Z3491,(R Z7316 u13 13),Z3491,Z3491⟩⟩,⟨⟨Z887,(R Z4940 u79 79),Z887,Z887⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5506 u124 124),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2600,Z6787,Z2600,Z2600⟩,⟨Z3691,Z7474,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4082 u79 79) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1178 u85 85) u119 119),Z5080,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R Z1972 u101 101),(R Z5711 u106 106),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2946,Z7002,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),Z4366,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1370,Z5231,Z1370,Z1370⟩,⟨(R u111 Z2220 111),(R Z5814 u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 Z3278 64),(R Z7178 u13 13),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4673,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u14 Z1520 14),(R Z5412 u124 124),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6533,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3539,(R Z7360 u13 13),Z3539,Z3539⟩⟩,⟨⟨Z943,(R (R Z4969 u79 79) u106 106),Z943,Z943⟩,⟨(R Z1760 u106 106),(R Z5549 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,Z6833,Z2677,Z2677⟩,⟨Z3726,Z7598,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4162,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1232 u96 96),Z5113,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2039,Z5741,Z2039,Z2039⟩,⟨(R u57 Z3003 57),(R Z7058 u13 13),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z440,Z4520,Z440,Z440⟩,⟨(R u32 Z1395 32),Z5283,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2254,Z5837,Z2254,Z2254⟩,⟨Z3352,Z7218,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z678 14),Z4720,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u32 Z1560 32),Z5450,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2454,Z6734,Z2454,Z2454⟩,⟨Z3585,Z7409,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z986 4),(R Z5001 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,Z5573,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6874,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3780,Z7678,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,Z7744,(R u65 Z24 65)⟩,⟨Z1082,(R Z5030 u79 79),Z1082,Z1082⟩,⟨(R u68 Z1859 68),(R (R Z5669 u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,(R Z6920 u13 13),Z2859,Z2859⟩⟩,⟨⟨Z281,Z4246,Z281,Z281⟩,⟨Z1313,(R Z5169 u124 124),Z1313,Z1313⟩,⟨Z2082,(R Z5774 u106 106),Z2082,Z2082⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7108,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4586 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1474,Z5325,Z1474,Z1474⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z5863 u124 124),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3454,(R Z7293 u13 13),Z3454,Z3454⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4923 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1612 32),Z5490,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2506 u128 128),(R Z6769 u13 13),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3651,Z7449,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3877,Z7838,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z5052 u79 79),Z1137,Z1137⟩,⟨Z1942,Z5692,Z1942,Z1942⟩,⟨(R u57 Z2922 57),Z6962,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4314,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,(R Z5190 u124 124),Z1339,Z1339⟩,⟨Z2159,(R Z5799 u124 124),Z2159,Z2159⟩,⟨(R u64 Z3265 64),Z7141,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4634,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1508 14),Z5386,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u14 Z2363 14),Z6309,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3501,(R Z7335 u13 13),Z3501,Z3501⟩⟩,⟨⟨Z913,(R (R Z4949 u79 79) u124 124),Z913,Z913⟩,⟨(R u1 Z1663 1),Z5525,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6802,Z2634,Z2634⟩,⟨Z3708,Z7501,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4104 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨(R Z2001 u47 47),Z5720,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2950 57),Z7007,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z384,Z4406,Z384,Z384⟩,⟨Z1375,Z5251,Z1375,Z1375⟩,⟨Z2224,(R Z5820 u124 124),Z2224,Z2224⟩,⟨(R u64 (R u32 Z3282 32) 64),(R Z7182 u13 13),(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨(R u14 Z664 14),Z4694,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1544,(R Z5416 u124 124),Z1544,Z1544⟩,⟨(R u111 Z2428 111),Z6549,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3550,(R Z7372 u13 13),Z3550,Z3550⟩⟩,⟨⟨Z964,(R Z4975 u79 79),Z964,Z964⟩,⟨(R Z1764 u106 106),Z5553,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2693,Z6839,Z2693,Z2693⟩,⟨Z3732,Z7634,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4176,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R Z5135 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2054,Z5749,Z2054,Z2054⟩,⟨(R u57 Z3014 57),(R Z7063 u13 13),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z464,Z4536,Z464,Z464⟩,⟨(R u32 Z1407 32),Z5294,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2275,Z5842,Z2275,Z2275⟩,⟨Z3359,Z7238,Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z4724 u124 124),Z722,Z722⟩,⟨Z1564,Z5455,Z1564,Z1564⟩,⟨(R u64 Z2470 64),Z6739,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3594,Z7421,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5009 u79 79) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5578 u124 124),Z1818,Z1818⟩,⟨(R u118 (R u117 Z2782 117) 118),(R Z6885 u13 13),(R u118 (R u117 Z2782 117) 118),(R u118 (R u117 Z2782 117) 118)⟩,⟨Z3787,Z7700,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3841,Z7755,(R u65 Z29 65)⟩,⟨(R Z1101 u54 54),(R Z5035 u79 79),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u68 Z1864 68),Z5676,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u64 Z2877 64),(R Z6924 u13 13),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z303,Z4258,Z303,Z303⟩,⟨Z1319,Z5174,Z1319,Z1319⟩,⟨(R u121 Z2121 121),(R Z5778 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3158,Z7118,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),Z4601,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1495 u85 85) u125 125),Z5339,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨Z2351,(R Z5869 u124 124),Z2351,Z2351⟩,⟨Z3460,(R Z7297 u13 13),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z817 1),(R Z4929 u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5495,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6775 u13 13),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3675,Z7455,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,(R Z5056 u79 79),Z1153,Z1153⟩,⟨(R Z1950 u54 54),Z5701,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2929 57),Z6978,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4334,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z5210,Z1347,Z1347⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u64 Z3269 64),Z7158,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4642,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5396,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u14 Z2367 14),Z6409,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3527,(R Z7343 u13 13),Z3527,Z3527⟩⟩,⟨⟨Z917,(R (R Z4956 u79 79) u106 106),Z917,Z917⟩,⟨Z1713,Z5531,Z1713,Z1713⟩,⟨(R (R Z2660 u113 113) u119 119),Z6821,(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩,⟨Z3715,Z7514,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4112 u79 79) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1197 32),Z5096,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u111 Z2012 111),Z5727,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2954 57),Z7038,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4418,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5257,Z1384,Z1384⟩,⟨(R u111 Z2232 111),Z5827,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3319,Z7190,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z668 14),Z4701,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5422,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2433 111),Z6713,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3569,(R Z7386 u13 13),Z3569,Z3569⟩⟩,⟨⟨Z969,(R Z4991 u79 79),Z969,Z969⟩,⟨Z1788,Z5558,Z1788,Z1788⟩,⟨Z2715,Z6844,Z2715,Z2715⟩,⟨Z3738,Z7641,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4198,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1251 57),(R Z5149 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2059,(R Z5757 u106 106),Z2059,Z2059⟩,⟨(R u121 Z3038 121),Z7071,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4546,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1441 u96 96),Z5301,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5849,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3378,Z7244,Z3378,Z3378⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),Z4732,(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨Z1570,(R Z5469 u106 106),Z1570,Z1570⟩,⟨(R u64 Z2474 64),Z6744,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3616,Z7426,Z3616,Z3616⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5013 u79 79) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5583,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u118 (R u117 Z2786 117) 118),Z6897,(R u118 (R u117 Z2786 117) 118),(R u118 (R u117 Z2786 117) 118)⟩,⟨Z3794,Z7708,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3803,Z7728,(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5018 u79 79) u106 106) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5659,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2810 53),Z6907,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4222,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1274 121),Z5158,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2073,(R (R Z5765 u106 106) u124 124),Z2073,Z2073⟩,⟨(R u64 Z3057 64),Z7076,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z512,(R Z4562 u106 106),Z512,Z512⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5310 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2318 u13 13) u47 47),Z5855,(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨Z3420,Z7259,Z3420,Z3420⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4911 u79 79) u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1594,Z5477,Z1594,Z1594⟩,⟨(R u111 Z2485 111),Z6755,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3637,Z7436,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7778,(R u65 Z34 65)⟩,⟨Z1119,(R (R Z5044 u79 79) u124 124),Z1119,Z1119⟩,⟨(R u53 Z1887 53),Z5683,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2904,Z6935,Z2904,Z2904⟩⟩,⟨⟨(R Z332 u79 79),Z4298,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1328,Z5179,Z1328,Z1328⟩,⟨(R Z2131 u106 106),(R (R Z5786 u106 106) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3203,Z7124,Z3203,Z3203⟩⟩,⟨⟨(R u4 Z561 4),(R Z4612 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z5362,Z1500,Z1500⟩,⟨Z2356,Z6061,Z2356,Z2356⟩,⟨Z3467,(R Z7302 u13 13),Z3467,Z3467⟩⟩,⟨⟨Z879,(R Z4935 u79 79),Z879,Z879⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5503 u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R Z2585 u54 54),Z6784,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3686,Z7463,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4064 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,Z5074,Z1163,Z1163⟩,⟨(R u118 Z1966 118),(R Z5706 u124 124),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u121 Z2938 121),Z6995,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4358 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1366,(R Z5219 u124 124),Z1366,Z1366⟩,⟨(R u111 Z2216 111),(R Z5811 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u64 Z3275 64),(R Z7173 u13 13),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4666,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u14 Z1517 14),(R Z5405 u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2388,Z6515,Z2388,Z2388⟩,⟨Z3534,(R Z7356 u13 13),Z3534,Z3534⟩⟩,⟨⟨Z938,(R Z4964 u79 79),Z938,Z938⟩,⟨Z1734,(R Z5542 u106 106),Z1734,Z1734⟩,⟨Z2667,Z6830,Z2667,Z2667⟩,⟨Z3722,Z7579,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4124,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1229 u96 96),Z5109,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,(R Z5735 u124 124),Z2033,Z2033⟩,⟨(R u121 Z2981 121),(R Z7055 u13 13),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4502 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5275 u106 106),Z1391,Z1391⟩,⟨Z2243,Z5834,Z2243,Z2243⟩,⟨Z3339,Z7197,Z3339,Z3339⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),Z4714,(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R u32 Z1557 32),Z5446,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6727,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3577,Z7400,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z980 4),(R Z4998 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,Z5568,Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z6865,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3763,Z7661,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7737,(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R (R Z5026 u79 79) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R Z5664 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),Z6912,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z277,Z4238,Z277,Z277⟩,⟨Z1302,Z5164,Z1302,Z1302⟩,⟨Z2079,(R (R Z5771 u106 106) u124 124),Z2079,Z2079⟩,⟨(R u64 Z3071 64),Z7085,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4578 u106 106) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1471 u13 13),(R Z5317 u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u111 Z2322 111),(R Z5860 u124 124),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3427,Z7266,Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4917 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5484,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2493,(R Z6764 u13 13),Z2493,Z2493⟩,⟨Z3644,Z7444,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,Z7813,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R (R Z5048 u79 79) u124 124),Z1129,Z1129⟩,⟨Z1935,Z5689,Z1935,Z1935⟩,⟨(R u57 Z2918 57),Z6941,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4309,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,Z5183,Z1336,Z1336⟩,⟨Z2151,(R Z5793 u124 124),Z2151,Z2151⟩,⟨(R Z3237 u47 47),Z7133,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z574 68),Z4626,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1504 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2360,Z6193,Z2360,Z2360⟩,⟨Z3495,(R Z7328 u13 13),Z3495,Z3495⟩⟩,⟨⟨Z888,(R (R Z4942 u79 79) u106 106),Z888,Z888⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5507 u124 124),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2602,Z6789,Z2602,Z2602⟩,⟨Z3692,Z7475,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4088 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1179 u85 85) u119 119),Z5081,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z1977,(R Z5713 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4382 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1372,(R Z5232 u124 124),Z1372,Z1372⟩,⟨(R u111 Z2221 111),(R Z5815 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u64 (R u32 Z3279 32) 64),(R Z7179 u13 13),(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4678,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1531,Z5413,Z1531,Z1531⟩,⟨(R Z2398 u78 78),Z6537,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3540,(R Z7364 u13 13),Z3540,Z3540⟩⟩,⟨⟨Z948,(R Z4970 u79 79),Z948,Z948⟩,⟨Z1761,(R Z5550 u106 106),Z1761,Z1761⟩,⟨Z2690,Z6834,Z2690,Z2690⟩,⟨Z3727,Z7600,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4166,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1233 u96 96),Z5129,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨(R u57 Z3011 57),(R Z7059 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4524,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1398,Z5288,Z1398,Z1398⟩,⟨Z2264,Z5839,Z2264,Z2264⟩,⟨Z3353,Z7223,Z3353,Z3353⟩⟩,⟨⟨Z710,(R Z4721 u124 124),Z710,Z710⟩,⟨(R u32 Z1561 32),(R Z5451 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2465,Z6736,Z2465,Z2465⟩,⟨Z3589,Z7412,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5002 u79 79) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5574 u124 124),Z1815,Z1815⟩,⟨(R (R u53 Z2736 53) u54 54),Z6876,(R (R u53 Z2736 53) u54 54),(R (R u53 Z2736 53) u54 54)⟩,⟨Z3782,Z7683,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,Z7746,(R u65 Z25 65)⟩,⟨Z1088,(R Z5032 u79 79),Z1088,Z1088⟩,⟨(R u68 Z1860 68),(R Z5670 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2865,(R Z6921 u13 13),Z2865,Z2865⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨Z1314,Z5170,Z1314,Z1314⟩,⟨(R u57 Z2086 57),(R Z5775 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7112,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4587 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1476,Z5326,Z1476,Z1476⟩,⟨Z2348,Z5864,Z2348,Z2348⟩,⟨Z3455,(R Z7294 u13 13),Z3455,Z3455⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4926 u79 79),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5491 u124 124),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6770 u13 13),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3671,Z7451,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3878,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z5053 u79 79),Z1146,Z1146⟩,⟨(R Z1945 u54 54),(R Z5695 u124 124),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2926 57),Z6967,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4322,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,(R Z5191 u124 124),Z1340,Z1340⟩,⟨Z2161,Z5800,Z2161,Z2161⟩,⟨(R u64 Z3266 64),Z7148,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4636,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R Z5387 u124 124),Z1509,Z1509⟩,⟨(R u14 Z2364 14),Z6329,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3503,(R Z7337 u13 13),Z3503,Z3503⟩⟩,⟨⟨Z914,(R Z4951 u79 79),Z914,Z914⟩,⟨(R u65 Z1689 65),Z5528,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6814,Z2639,Z2639⟩,⟨Z3710,Z7502,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4106 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1184 32),Z5087,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2002 u47 47),Z5721,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2951 57),Z7012,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,(R Z4410 u124 124),Z387,Z387⟩,⟨Z1376,Z5254,Z1376,Z1376⟩,⟨Z2225,Z5821,Z2225,Z2225⟩,⟨(R u64 (R u32 Z3283 32) 64),(R Z7183 u13 13),(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨(R u14 Z665 14),Z4696,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5417,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2429 111),Z6553,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3563,(R Z7373 u13 13),Z3563,Z3563⟩⟩,⟨⟨Z966,(R (R Z4976 u79 79) u124 124),Z966,Z966⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨Z2695,Z6840,Z2695,Z2695⟩,⟨Z3733,Z7635,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z175,(R Z4178 u124 124),Z175,Z175⟩,⟨(R u57 Z1242 57),Z5137,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,(R Z5750 u124 124),Z2055,Z2055⟩,⟨(R u57 Z3015 57),(R Z7064 u13 13),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4540,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1418,(R Z5295 u124 124),Z1418,Z1418⟩,⟨(R (R Z2289 u106 106) u124 124),Z5845,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3372,Z7239,Z3372,Z3372⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4726 u124 124),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨Z1565,Z5456,Z1565,Z1565⟩,⟨(R u64 Z2471 64),Z6740,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3595,Z7423,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5010 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z5579,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u118 (R u117 Z2783 117) 118),Z6886,(R u118 (R u117 Z2783 117) 118),(R u118 (R u117 Z2783 117) 118)⟩,⟨Z3789,Z7701,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,Z7757,(R u65 Z30 65)⟩,⟨Z1113,(R Z5038 u79 79),Z1113,Z1113⟩,⟨(R u53 Z1874 53),(R Z5677 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 Z2879 64),(R Z6925 u13 13),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z304,Z4282,Z304,Z304⟩,⟨Z1320,(R Z5175 u124 124),Z1320,Z1320⟩,⟨(R u121 Z2123 121),(R (R Z5780 u106 106) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3170 64),Z7119,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4604,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u125 125),Z5355,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u14 Z2352 14),(R Z5870 u124 124),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3462,(R Z7298 u13 13),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z840 65),(R Z4930 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R Z5496 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2560,(R Z6777 u13 13),Z2560,Z2560⟩,⟨Z3677,Z7456,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1154,(R Z5063 u106 106),Z1154,Z1154⟩,⟨Z1961,(R Z5702 u124 124),Z1961,Z1961⟩,⟨(R u121 Z2930 121),Z6982,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4336,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,Z5211,Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z5806,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3270 64),Z7159,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4650,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1513 32),Z5399,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u14 Z2368 14),Z6453,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3528,(R Z7344 u13 13),Z3528,Z3528⟩⟩,⟨⟨Z922,(R Z4957 u79 79),Z922,Z922⟩,⟨Z1715,Z5535,Z1715,Z1715⟩,⟨(R (R Z2661 u113 113) u119 119),Z6823,(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩,⟨Z3716,Z7523,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4114 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1205,(R Z5099 u124 124),Z1205,Z1205⟩,⟨(R u111 Z2021 111),Z5728,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2955 57),Z7043,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4476 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5265 u124 124),Z1386,Z1386⟩,⟨(R u111 Z2233 111),Z5828,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3327,Z7191,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z669 14),Z4704,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R u111 Z2435 111),(R Z6715 u13 13),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3570,(R Z7388 u13 13),Z3570,Z3570⟩⟩,⟨⟨Z970,(R (R Z4992 u79 79) u106 106),Z970,Z970⟩,⟨Z1789,Z5562,Z1789,Z1789⟩,⟨(R Z2716 u124 124),Z6846,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3739,Z7643,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4206,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1265 121),(R Z5151 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2062,(R (R Z5758 u106 106) u124 124),Z2062,Z2062⟩,⟨(R u121 Z3039 121),Z7072,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4548,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5305,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2293 u124 124),(R Z5850 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3380,Z7248,Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4904 u79 79),Z758,Z758⟩,⟨Z1572,(R (R Z5470 u106 106) u124 124),Z1572,Z1572⟩,⟨(R Z2476 u47 47),Z6746,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3620,Z7429,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5014 u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R Z5584 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u118 (R u117 Z2787 117) 118),(R Z6901 u13 13),(R u118 (R u117 Z2787 117) 118),(R u118 (R u117 Z2787 117) 118)⟩,⟨Z3797,Z7710,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7734,(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z5019 u79 79) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R Z5660 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2817 53),Z6908,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z251,Z4226,Z251,Z251⟩,⟨(R u121 Z1279 121),Z5159,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,(R Z5766 u106 106),Z2076,Z2076⟩,⟨Z3062,Z7077,Z3062,Z3062⟩⟩,⟨⟨Z514,(R Z4569 u106 106),Z514,Z514⟩,⟨Z1447,(R Z5311 u124 124),Z1447,Z1447⟩,⟨(R (R Z2319 u13 13) u47 47),(R Z5857 u124 124),(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨Z3422,Z7260,Z3422,Z3422⟩⟩,⟨⟨(R u32 Z768 32),(R Z4913 u79 79),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1597,(R Z5478 u124 124),Z1597,Z1597⟩,⟨(R u111 Z2487 111),Z6756,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3639,Z7439,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,Z7783,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u118 Z1121 118),(R Z5045 u79 79),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u53 Z1888 53),(R Z5684 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2910 u119 119) u128 128),Z6936,(R (R Z2910 u119 119) u128 128),(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4302 u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1330,(R Z5180 u124 124),Z1330,Z1330⟩,⟨Z2140,(R (R Z5787 u106 106) u124 124),Z2140,Z2140⟩,⟨(R u118 Z3204 118),Z7128,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u4 Z563 4),Z4616,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1501 32),Z5369,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u14 Z2357 14),Z6077,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3488,(R Z7303 u13 13),Z3488,Z3488⟩⟩,⟨⟨Z882,(R Z4936 u79 79),Z882,Z882⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5504,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u118 Z2598 118),Z6785,(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3688,Z7464,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4066 u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1172,Z5076,Z1172,Z1172⟩,⟨Z1968,Z5707,Z1968,Z1968⟩,⟨(R u121 Z2944 121),Z6997,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4362,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1367,Z5220,Z1367,Z1367⟩,⟨Z2217,Z5812,Z2217,Z2217⟩,⟨(R u64 Z3276 64),(R Z7176 u13 13),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4668,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1518,Z5407,Z1518,Z1518⟩,⟨(R Z2395 u106 106),Z6517,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3536,(R Z7357 u13 13),Z3536,Z3536⟩⟩,⟨⟨Z940,(R Z4965 u79 79),Z940,Z940⟩,⟨Z1735,(R Z5547 u106 106),Z1735,Z1735⟩,⟨Z2668,Z6831,Z2668,Z2668⟩,⟨Z3724,Z7584,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4151 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1230 u96 96),Z5111,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2035,Z5736,Z2035,Z2035⟩,⟨(R u57 Z3000 57),(R Z7056 u13 13),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5281,Z1392,Z1392⟩,⟨Z2245,(R Z5835 u124 124),Z2245,Z2245⟩,⟨Z3341,Z7198,Z3341,Z3341⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),Z4716,(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨(R u32 Z1558 32),Z5447,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R Z2451 u79 79) 111),(R Z6732 u13 13),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3578,Z7402,Z3578,Z3578⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4999 u79 79) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R Z5569 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2731 53),Z6870,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3775,Z7663,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7742,(R u65 Z22 65)⟩,⟨(R u53 Z1043 53),(R Z5027 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R Z5665 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),Z6913,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4240,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1310,Z5166,Z1310,Z1310⟩,⟨Z2080,(R Z5772 u106 106),Z2080,Z2080⟩,⟨Z3072,Z7103,Z3072,Z3072⟩⟩,⟨⟨(R Z541 u79 79),(R Z4584 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1472 u13 13),Z5319,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u111 Z2325 111),(R Z5861 u124 124),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3430,Z7268,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4918 u79 79) u124 124),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5485 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2495,(R Z6766 u13 13),Z2495,Z2495⟩,⟨Z3645,Z7447,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,Z7828,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z5049 u79 79),Z1134,Z1134⟩,⟨Z1937,(R Z5690 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2920 57),Z6942,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,(R Z5187 u124 124),Z1337,Z1337⟩,⟨Z2154,Z5794,Z2154,Z2154⟩,⟨(R u111 Z3256 111),Z7137,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u68 Z577 68),Z4629,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,(R Z5381 u106 106),Z1505,Z1505⟩,⟨(R u14 Z2361 14),(R Z6249 u13 13),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3498,(R Z7333 u13 13),Z3498,Z3498⟩⟩,⟨⟨Z903,(R Z4944 u79 79),Z903,Z903⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5508,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2613,Z6791,Z2613,Z2613⟩,⟨Z3696,Z7479,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4092 u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1180 u119 119),Z5084,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1984,(R (R Z5714 u106 106) u124 124),Z1984,Z1984⟩,⟨(R u57 Z2948 57),Z7004,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4386,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1373,Z5233,Z1373,Z1373⟩,⟨(R u111 Z2222 111),Z5816,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 (R u32 Z3280 32) 64),(R Z7180 u13 13),(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4682 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1533,Z5414,Z1533,Z1533⟩,⟨(R (R Z2399 u78 78) u106 106),Z6541,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3542,(R Z7365 u13 13),Z3542,Z3542⟩⟩,⟨⟨Z954,(R Z4971 u79 79),Z954,Z954⟩,⟨(R Z1762 u106 106),Z5551,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2691,Z6835,Z2691,Z2691⟩,⟨Z3729,Z7601,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4169,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1234 u96 96),Z5131,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2051,(R Z5747 u124 124),Z2051,Z2051⟩,⟨(R u57 Z3012 57),(R Z7060 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4526,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u32 Z1401 32),(R Z5289 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2267,(R Z5840 u124 124),Z2267,Z2267⟩,⟨Z3355,Z7228,Z3355,Z3355⟩⟩,⟨⟨Z711,(R Z4722 u124 124),Z711,Z711⟩,⟨(R u32 Z1562 32),Z5452,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u64 Z2466 64),Z6737,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3591,Z7414,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z989 4),(R Z5004 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,Z5575,Z1816,Z1816⟩,⟨(R u118 (R u117 Z2780 117) 118),Z6879,(R u118 (R u117 Z2780 117) 118),(R u118 (R u117 Z2780 117) 118)⟩,⟨Z3784,Z7692,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,Z7750,(R u65 Z27 65)⟩,⟨(R Z1098 u54 54),(R (R Z5033 u79 79) u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u68 Z1862 68),(R Z5671 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2869,(R Z6922 u13 13),Z2869,Z2869⟩⟩,⟨⟨Z301,Z4250,Z301,Z301⟩,⟨Z1315,Z5171,Z1315,Z1315⟩,⟨(R u57 Z2089 57),(R (R Z5776 u106 106) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7114,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z546,Z4592,Z546,Z546⟩,⟨Z1479,Z5333,Z1479,Z1479⟩,⟨Z2349,(R Z5866 u124 124),Z2349,Z2349⟩,⟨Z3456,(R Z7295 u13 13),Z3456,Z3456⟩⟩,⟨⟨Z811,(R (R Z4927 u79 79) u106 106),Z811,Z811⟩,⟨(R u32 Z1614 32),Z5492,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6773 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3672,Z7453,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1150,(R (R Z5054 u79 79) u124 124),Z1150,Z1150⟩,⟨(R Z1948 u54 54),Z5697,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2927 57),Z6972,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4328,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,Z5192,Z1341,Z1341⟩,⟨Z2162,Z5801,Z2162,Z2162⟩,⟨(R u64 Z3267 64),Z7150,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4638 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1510 14),Z5393,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2365,Z6331,Z2365,Z2365⟩,⟨Z3505,(R Z7339 u13 13),Z3505,Z3505⟩⟩,⟨⟨Z915,(R Z4952 u79 79),Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5529 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z6818,Z2648,Z2648⟩,⟨Z3712,Z7508,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4108 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1186,(R Z5092 u106 106),Z1186,Z1186⟩,⟨(R Z2003 u47 47),(R Z5722 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2952 57),Z7032,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4414,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z5255 u124 124),Z1377,Z1377⟩,⟨(R u111 Z2226 111),(R Z5825 u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 (R u32 Z3284 32) 64),(R Z7184 u13 13),(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4697 u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5419,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2430 111),Z6561,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3566,(R Z7379 u13 13),Z3566,Z3566⟩⟩,⟨⟨Z967,(R Z4977 u79 79),Z967,Z967⟩,⟨Z1770,(R Z5556 u124 124),Z1770,Z1770⟩,⟨(R Z2713 u124 124),Z6842,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3735,Z7638,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4182,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),Z5142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,(R Z5751 u124 124),Z2056,Z2056⟩,⟨(R u121 Z3036 121),(R Z7066 u13 13),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4542 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1422,Z5296,Z1422,Z1422⟩,⟨(R Z2290 u106 106),(R Z5847 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z4728 u124 124),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨Z1567,(R Z5461 u124 124),Z1567,Z1567⟩,⟨Z2472,Z6741,Z2472,Z2472⟩,⟨Z3596,Z7424,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5011 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5581 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u118 (R u117 Z2784 117) 118),Z6891,(R u118 (R u117 Z2784 117) 118),(R u118 (R u117 Z2784 117) 118)⟩,⟨Z3792,Z7706,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,Z7759,(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5039 u79 79) u124 124),Z1114,Z1114⟩,⟨(R u53 Z1879 53),Z5678,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u118 Z2897 118),(R Z6926 u13 13),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z310,Z4286,Z310,Z310⟩,⟨Z1325,Z5176,Z1325,Z1325⟩,⟨(R u121 Z2125 121),(R (R Z5783 u106 106) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3171 64),Z7120,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4608,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1497 u85 85) u125 125),Z5356,(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨Z2353,Z5871,Z2353,Z2353⟩,⟨Z3463,(R Z7299 u13 13),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z845 65),(R Z4932 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),Z5497,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2576,Z6781,Z2576,Z2576⟩,⟨Z3682,Z7457,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,Z5066,Z1155,Z1155⟩,⟨(R u118 Z1962 118),Z5703,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u121 Z2933 121),Z6983,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4338,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,Z5213,Z1358,Z1358⟩,⟨(R Z2212 u47 47),Z5807,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7161,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4653,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5400 u124 124),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2376,Z6493,Z2376,Z2376⟩,⟨Z3530,(R Z7347 u13 13),Z3530,Z3530⟩⟩,⟨⟨Z924,(R Z4958 u79 79),Z924,Z924⟩,⟨Z1718,Z5538,Z1718,Z1718⟩,⟨(R (R Z2662 u113 113) u119 119),Z6825,(R (R Z2662 u113 113) u119 119),(R (R Z2662 u113 113) u119 119)⟩,⟨Z3718,Z7525,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4116 u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1212,Z5100,Z1212,Z1212⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z5729 u124 124),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u57 Z2956 57),Z7044,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4480,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R u111 Z2234 111),Z5830,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3331,Z7192,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z670 14),Z4705,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u32 Z1554 32),(R Z5428 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2439 111),Z6716,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3572,(R Z7390 u13 13),Z3572,Z3572⟩⟩,⟨⟨(R u4 Z973 4),(R Z4993 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R Z5563 u124 124),Z1790,Z1790⟩,⟨(R Z2717 u124 124),Z6848,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3741,Z7648,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z228,(R Z4214 u106 106),Z228,Z228⟩,⟨(R u121 Z1268 121),(R Z5153 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2064,(R Z5759 u106 106),Z2064,Z2064⟩,⟨(R u121 Z3040 121),Z7073,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z493,(R Z4554 u106 106),Z493,Z493⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5307 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5851 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3382,Z7251,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z759 14),(R Z4905 u79 79),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1573,(R Z5471 u106 106),Z1573,Z1573⟩,⟨(R u111 Z2481 111),(R Z6748 u13 13),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3632,Z7430,Z3632,Z3632⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5015 u79 79) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z5585 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u118 (R u117 Z2788 117) 118),Z6902,(R u118 (R u117 Z2788 117) 118),(R u118 (R u117 Z2788 117) 118)⟩,⟨Z3799,Z7714,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26333 ok26333)
