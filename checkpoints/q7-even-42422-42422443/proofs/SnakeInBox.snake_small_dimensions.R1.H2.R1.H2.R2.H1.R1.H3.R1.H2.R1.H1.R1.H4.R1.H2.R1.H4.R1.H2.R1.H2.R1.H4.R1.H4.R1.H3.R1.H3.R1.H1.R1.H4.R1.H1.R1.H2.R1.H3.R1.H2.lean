import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s34606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359023) (lf 155653) (lf 155653)) (node (lf 7046832169) (lf 1144008871808172060) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 8043744298613848326220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 6493920523659648335884) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3424613) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 1080989262411497500) (lf 131403519221927) (lf 131403519221927)) (node (lf 745555) (lf 9298140915524447191126) (lf 745555) (lf 745555)) (node (lf 8523735119) (lf 114359142055956) (lf 8523735119) (lf 8523735119))) (node (node (lf 1946361877) (lf 125351036682245) (lf 1946361877) (lf 1946361877)) (node (lf 1126003273486385306) (lf 9298194935630231552044) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9150593986187843141784) (lf 9372026978707803340900) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072821) (lf 118759067680816) (lf 2072821) (lf 2072821))) (node (node (lf 14966546583) (lf 1144031962022789206) (lf 14966546583) (lf 14966546583)) (node (lf 8486466157489772093574) (lf 9298276001523035996206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890896033) (lf 1022420480244023328) (lf 123709890896033) (lf 123709890896033)) (lf 1148555360443678942))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 981886979388424220) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945487) (lf 9298185946023162839116) (lf 122609573945487) (lf 122609573945487)) (node (lf 811083) (lf 9395699724) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 8412499018511429255212) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106587207) (lf 9371981935014948159574) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129722695761) (lf 96767358402586) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410071) (lf 981880385338818606) (lf 3825410071) (lf 3825410071)) (node (lf 16980091053) (lf 9150422825756193669166) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 1022399588180606988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 999913479102660668) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625756950164750401552) (lf 1135030260326170720) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 8412643141396086767674) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280644) (lf 1022431475763118118) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178765))) (node (node (node (lf 1630343) (lf 3244369) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 1144026463994478620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412305) (lf 9150548944137946316878) (lf 53331750412305) (lf 53331750412305)) (node (lf 1663147) (lf 7969687072256372719630) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 16443220117) (lf 8855355984270085161004) (lf 16443220117) (lf 16443220117)) (node (lf 135804116066455) (lf 9298185953719744233562) (lf 135804116066455) (lf 135804116066455)) (node (lf 958563) (lf 103364830920736) (lf 958563) (lf 958563))) (node (node (lf 50031738707979) (lf 1035930177802911802) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624729795) (lf 9298086850338686091310) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 1022401787740766228) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905574121688) (lf 990910678431367236) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88255274378863047984037892) (lf 1117019159478976517) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 8855419042361449857082) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 138003474776124) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211543))) (node (node (node (lf 1646745) (lf 3342681) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 1135024762163740700) (lf 1433647) (lf 1433647)) (node (lf 123709085573265) (lf 9298185947122674466894) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177901) (lf 14899331086) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 1405189058262794264) (lf 8265123224305089069100) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426882073) (lf 8855473106447699329120) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023635) (lf 14765293604) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025421) (lf 1144027563506122757) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 8412724199592309817390) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371954918371161194702) (lf 1044959918186889238) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 14765719640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745435815) (lf 1144050653854679160) (lf 11745435815) (lf 11745435815)) (node (lf 12249124497688531337228) (lf 9150620990736868098106) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500738633) (lf 124809335472216) (lf 66527500738633) (lf 66527500738633)) (lf 3244321)))) (node (node (node (node (lf 286739) (lf 3227961) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 963865983540641820) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 8855401037858544992332) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855486620552901755048) (lf 7969687071156861091852) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 24740957921293) (lf 3408231) (lf 24740957921293) (lf 24740957921293)) (node (lf 792729753094504590) (lf 1080990361923141660) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 14899380244) (lf 17114734831) (lf 17114734831))) (node (node (lf 1252013892092182534) (lf 136347495137287) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 33539064438813) (lf 9372026947921477763116) (lf 33539064438813) (lf 33539064438813)) (node (lf 1558312547387064346) (lf 9150666050922397696102) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 8121147495) (lf 12616958008) (lf 8121147495) (lf 8121147495))) (node (node (lf 122056529363094) (lf 1117012562409111559) (lf 122056529363094) (lf 122056529363094)) (node (lf 5436416071) (lf 7896125300132025040954) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976714764448) (lf 124809335013408) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293443))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 1080966172666970140) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 9371981929517390020684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958125) (lf 972854491232059404) (lf 1958125) (lf 1958125))) (node (node (lf 9961593105863866925062) (lf 3457393) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686313) (lf 7527109346167288709164) (lf 11879686313) (lf 11879686313)) (node (lf 103367511405016791359471638) (lf 9298276023513268551766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111225344864161882050265136) (lf 990895282449776666) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5972893717) (lf 1035923580867362862) (lf 5972893717) (lf 5972893717)) (node (lf 12685025441) (lf 7896125293534955274286) (lf 12685025441) (lf 12685025441)) (node (lf 139103053766861) (lf 1022420478901846028) (lf 139103053766861) (lf 139103053766861)) (node (lf 66528440295513) (lf 14765490236) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15100813457) (lf 1035953267681312868) (lf 15100813457) (lf 15100813457)) (node (lf 14564335817) (lf 9298086856935755857978) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229124) (lf 15235072038) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211535))) (node (node (node (lf 204817) (lf 3391829) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 1026933971449659420) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192777) (lf 8412697195586731589710) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389533805) (lf 999890386271125518) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 16376103060) (lf 8412643133699505373228) (lf 16376103060) (lf 16376103060)) (node (lf 9076770979996205891734) (lf 9298194960918998990938) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974931) (lf 7674737335355692335136) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 1116994971229945914) (lf 12550627475) (lf 12550627475)) (node (lf 6778560579) (lf 8412679163596036030510) (lf 6778560579) (lf 6778560579)) (node (lf 15101321423) (lf 1022425976996937748) (lf 15101321423) (lf 15101321423)) (node (lf 1007675) (lf 114362497499206) (lf 1007675) (lf 1007675))) (node (node (lf 15369281699) (lf 1144040757645852679) (lf 15369281699) (lf 15369281699)) (node (lf 14698537163) (lf 8412724206189379584058) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 15235317828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326231))) (node (node (node (lf 1812045835) (lf 3473755) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 1035947767908483100) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353741) (lf 9298194954321929224270) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484301) (lf 84672327663636) (lf 16980484301) (lf 16980484301))) (node (node (lf 5570207763) (lf 95666437472284) (lf 5570207763) (lf 5570207763)) (node (lf 34638710399003) (lf 9298140892434703007788) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901657) (lf 9150666047623862812768) (lf 8120901657) (lf 8120901657)) (node (lf 1126035163149254866) (lf 96768163708966) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 33537050976269) (lf 1008923973335646294) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 8486529190285791756334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401054597152) (lf 124804904976410) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548160517701820) (lf 1818844) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15503515811) (lf 783720896249823260) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 9298239979323086733370) (lf 121509793849485) (lf 121509793849485)) (node (lf 108807456308923179341512744) (lf 15235481688) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1035923578652311580) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551622) (lf 8412697194487219961932) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909421) (lf 720652910354235404) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071953480082833550) (lf 1117024657037197340) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5973254165) (lf 8486529212276024311894) (lf 5973254165) (lf 5973254165)) (node (lf 16040911055) (lf 103364159832086) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429659287) (lf 139646432673797) (lf 14429659287) (lf 14429659287)) (node (lf 1423171021246398492) (lf 7527109347266800336942) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 122610379350171) (lf 9372063008604333998182) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 14496235576) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1135026961925505114) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 8486421110491804434490) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 1044959918857977888) (lf 827491) (lf 827491)) (lf 3514795))) (node (node (node (lf 1613957) (lf 3391821) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 927853678659469340) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 9298276018015710412876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941675) (lf 990906276626694156) (lf 1941675) (lf 1941675))) (node (node (lf 13892968591) (lf 3391859) (lf 13892968591) (lf 13892968591)) (node (lf 132503030833297) (lf 8412553061706957799468) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 8486511200076538052698) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506789224625) (lf 114359544709146) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893333) (lf 927843786880041018) (lf 10268893333) (lf 10268893333)) (node (lf 12617908384) (lf 9150503890549486485550) (lf 12617908384) (lf 12617908384)) (node (lf 138553499295962) (lf 124809469067276) (lf 138553499295962) (lf 138553499295962)) (node (lf 13872496543863466033208) (lf 120960775290942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2885984291) (lf 1117018059967332359) (lf 2885984291) (lf 2885984291)) (node (lf 5302231115) (lf 8486466146488078221370) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 16845766704) (lf 1892455) (lf 1892455)) (lf 3326223))) (node (node (node (lf 1187975) (lf 3539285) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 1135020364117164060) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461298454544) (lf 9371927887421373104206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693645) (lf 9529917454) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 1360022) (lf 8043744281021662281772) (lf 1360022) (lf 1360022)) (node (lf 6510288983) (lf 9372026973210245202010) (lf 6510288983) (lf 6510288983)) (node (lf 679987) (lf 14765260832) (lf 679987) (lf 679987))) (node (node (lf 14698373275) (lf 1035940071326973957) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311491) (lf 9298122879135705120814) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070935) (lf 1044959918052671508) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 990910679236673616) (lf 2056379) (lf 2056379))) (node (node (lf 15369347237) (lf 1135039055815114759) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 9298167921729048674362) (lf 1679437) (lf 1679437)) (node (lf 57731273498665) (lf 124809335324742) (lf 57731273498665) (lf 57731273498665)) (lf 3375389))) (node (node (node (lf 5033385995) (lf 3375457) (lf 5033385995) (lf 5033385995)) (node (lf 34637770711055) (lf 1144034160575987740) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609906966728) (lf 9372026966613175435342) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1957999) (lf 87970862596116) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 102263641554972) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 9150593961442522431532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509721) (lf 9372063005305799114848) (lf 123709622509721) (lf 123709622509721)) (node (lf 991349) (lf 11811618864) (lf 991349) (lf 991349))) (node (node (lf 10478020867438799912972) (lf 1080981567373705302) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127008023060679) (lf 9371972905825460846638) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212121) (lf 1022435873004388378) (lf 123710025212121) (lf 123710025212121)) (lf 14093884496544902529086)) (node (node (lf 2751782949) (lf 963864884028997660) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 9372080998813587701818) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404901) (lf 127558584352872) (lf 132506789404901) (lf 132506789404901)) (lf 3211559)))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 1144009971319816220) (lf 3959775267) (lf 3959775267)) (node (lf 122609573945543) (lf 9371927886321861476428) (lf 122609573945543) (lf 122609573945543)) (node (lf 909411) (lf 7231862344203410636812) (lf 909411) (lf 909411))) (node (node (lf 918813498284261508) (lf 3391851) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189365777) (lf 1144050653250650140) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308436063285182484) (lf 9371972927815693402198) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16040714415) (lf 14899396630) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 837765192095219719) (lf 14429642899) (lf 14429642899)) (node (lf 12685107373) (lf 8264979110216524578862) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 9372081028500401651824) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 990899682778054716) (lf 2040055) (lf 2040055))) (node (node (lf 10625756950164750401552) (lf 1035951068658057312) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047159881) (lf 9371864826031473524794) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 124809335046180) (lf 1859779) (lf 1859779)) (lf 3227913))) (node (node (node (lf 581639) (lf 3539277) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 1026932871938015260) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434573) (lf 8265105228598277226574) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958059) (lf 14899314700) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 3375481) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 9297996777246626889772) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 9371954915616207143002) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919390896) (lf 14899429402) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 1026922976333217797) (lf 14563877013) (lf 14563877013)) (node (lf 5033746499) (lf 8043708253324154880046) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 1022431474152505358) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905708437736) (lf 127558247841854) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11476983971) (lf 1144039658134208519) (lf 11476983971) (lf 11476983971)) (node (lf 6107553867) (lf 9371909862027747311674) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563297027211302) (lf 15235530808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227925))) (node (node (node (lf 1253521) (lf 3473751) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1026938369496236060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 9298167932724164952142) (lf 114912858316945) (lf 114912858316945)) (node (lf 7315497005) (lf 114358739402766) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 16510140566) (lf 8855401020266358947884) (lf 16510140566) (lf 16510140566)) (node (lf 53332287348809) (lf 8486529217773582450784) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007267) (lf 103365099356196) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 1035941170838618117) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 8855419035764380090414) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140202699579599) (lf 1022408384944848918) (lf 140202699579599) (lf 140202699579599)) (node (lf 1711436586065756220) (lf 14765654096) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88859811084653856798556166) (lf 1135043454599921784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386436) (lf 9150611983537613340730) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500754985) (lf 1022435876628267088) (lf 66527500754985) (lf 66527500754985)) (lf 3490077))) (node (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1117015860944044060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609906933904) (lf 8265123247394833252438) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584210991) (lf 103364025614356) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 113258757996572) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 9150611975841031946284) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570696) (lf 9298194966416557129828) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980582645) (lf 7969876242132420296752) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805764239) (lf 1135024762768031830) (lf 10805764239) (lf 10805764239)) (node (lf 127008023109831) (lf 9371981913024715604014) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025179297) (lf 15234973722) (lf 123710025179297) (lf 123710025179297)) (lf 1148555360443678942)) (node (node (lf 3288670245) (lf 1035922479140667420) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 8486430127586663841868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404841) (lf 15571116136) (lf 132506789404841) (lf 132506789404841)) (lf 3440941))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 837765192095219740) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 8265105227498765598796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803241) (lf 990873291277369356) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 3457381) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 1117018059967332380) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 9371927891819419615318) (lf 6107619411) (lf 6107619411)) (node (lf 8523735087) (lf 118757188632596) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182728842672787832836) (lf 125353386082332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486385306) (lf 9371981911925203976236) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1117015867454455960) (lf 9298276031209849946212) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2007269) (lf 14765391920) (lf 2007269) (lf 2007269))) (node (node (lf 14966546575) (lf 1144031961552699399) (lf 14966546575) (lf 14966546575)) (node (lf 8486466157489704943750) (lf 9372062977818008420398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709622460577) (lf 1022425977802244128) (lf 123709622460577) (lf 123709622460577)) (lf 3162371))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 1008908577555300380) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 9371972922318135263308) (lf 131405666967695) (lf 131405666967695)) (node (lf 811051) (lf 990895281510252556) (lf 811051) (lf 811051))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 8855220876281263800364) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 10335223834) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 1008901983103090734) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 9297996778346138517550) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 1022401787203895308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023655) (lf 114361826410556) (lf 2023655) (lf 2023655))) (node (node (lf 1319065) (lf 1135030260460388448) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 8486430117691059191866) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280612) (lf 1022435873809694758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195149))) (node (node (node (lf 139271) (lf 3260753) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 963883575726948380) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224444023323630321834) (lf 7674566188674247294990) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 16443023509) (lf 9298077842039919706156) (lf 16443023509) (lf 16443023509)) (node (lf 9076798002144061571270) (lf 9371972930014716657754) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 122056528609312) (lf 958547) (lf 958547))) (node (node (lf 10404224881745549475850) (lf 1035930175722176519) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161600707) (lf 9371873826633658515502) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862871) (lf 1022405086275698708) (lf 140202833862871) (lf 140202833862871)) (node (lf 1024123) (lf 118760409858116) (lf 1024123) (lf 1024123))) (node (node (lf 10773348921001831055364) (lf 1135033558256893957) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698520779) (lf 9150566947541339553850) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 15235252284) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227927))) (node (node (node (lf 1646761) (lf 3359067) (lf 1646761) (lf 1646761)) (node (lf 26941189349415) (lf 1144031961552699420) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595473) (lf 9371972923417646891086) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484325) (lf 127552879132686) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 8412697176895033917484) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 9150621011627589025888) (lf 8120967257) (lf 8120967257)) (node (lf 2056419) (lf 14899511332) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 1144027563976278094) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 8855446057362144362542) (lf 56630151028807) (lf 56630151028807)) (node (lf 1843297) (lf 15234940950) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 1044957173837004888) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15503532199) (lf 1144052852273938437) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082885) (lf 9298194943326812946490) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500738601) (lf 124809469689944) (lf 66527500738601) (lf 66527500738601)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 981880382318559260) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 9150548943038434689100) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150634525732254580904) (lf 990876589812301836) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42333143965709) (lf 3424615) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071953480082866342) (lf 1117019159478976540) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569923) (lf 9150593984532266614870) (lf 14698569923) (lf 14698569923)) (node (lf 16175194319) (lf 127553281785876) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256777027746147745798) (lf 136348502523932) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860077) (lf 9298276000423524368428) (lf 68723570860077) (lf 68723570860077)) (node (lf 1558312547386998810) (lf 9298240003512342544486) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 8121147479) (lf 507960) (lf 8121147479) (lf 8121147479))) (node (node (lf 122056529363086) (lf 1135026961187028997) (lf 122056529363086) (lf 122056529363086)) (node (lf 5973286983) (lf 8043699252721969889338) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976714698912) (lf 138003474546720) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3416479))) (node (node (node (lf 1155205) (lf 3260743) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 1116994970222805020) (lf 12550758563) (lf 12550758563)) (node (lf 8191291231262545068174) (lf 9150666036628746534988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941731) (lf 1044912086343729164) (lf 1941731) (lf 1941731))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 132503030833321) (lf 7600896322462261133356) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419007622332438) (lf 9372062999808240975958) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13577312605488510795824) (lf 999902481704517658) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825475609) (lf 1116988373152940037) (lf 3825475609) (lf 3825475609)) (node (lf 12617908384) (lf 8412634127599762243630) (lf 12617908384) (lf 12617908384)) (node (lf 139103322218701) (lf 1022425976460066828) (lf 139103322218701) (lf 139103322218701)) (node (lf 66527500640313) (lf 14899707964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1843361) (lf 1080989262411497477) (lf 1843361) (lf 1843361)) (node (lf 15638077641) (lf 9371873833230728282170) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229092) (lf 124806381371440) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244303))) (node (node (node (lf 335889) (lf 3424597) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 1035941170838618140) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192721) (lf 8855419053356566134862) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194637) (lf 91268994875406) (lf 7584194637) (lf 7584194637))) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16375906452) (lf 8855364991469339918380) (lf 16375906452) (lf 16375906452)) (node (lf 9076798002144061472918) (lf 9371981937213971415130) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974899) (lf 990906277968871456) (lf 974899) (lf 974899))) (node (node (lf 14698111123) (lf 1135009369739460666) (lf 14698111123) (lf 14698111123)) (node (lf 6778593349) (lf 8486466139891008454702) (lf 6778593349) (lf 6778593349)) (node (lf 17114603743) (lf 1022431474555158548) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 122060556255302) (lf 2072827) (lf 2072827))) (node (node (lf 11611218085) (lf 1117024657909678192) (lf 11611218085) (lf 11611218085)) (node (lf 13893197963) (lf 8486511182484352008250) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 13154345028) (lf 1908841) (lf 1908841)) (lf 3162395))) (node (node (node (lf 5033271307) (lf 3490139) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994319) (lf 1080983764853276700) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 9371981930616901648462) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484269) (lf 6493974571253223391252) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812127763) (lf 95666571690012) (lf 1812127763) (lf 1812127763)) (node (lf 33539064487963) (lf 9371927868729675431980) (lf 33539064487963) (lf 33539064487963)) (node (lf 103972048137830297584074776) (lf 9298240000213807661152) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 103365233573926) (lf 2007157) (lf 2007157))) (node (node (lf 10478020867438799962132) (lf 1026938371845161046) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217785703672605851654) (lf 8855464071760653877294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 193520556769312) (lf 1022420479841370138) (lf 193520556769312) (lf 193520556769312)) (node (lf 9335178535360133824700) (lf 15571058792) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503581351) (lf 837764092583575580) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 9372026955618059157562) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751456828358694338600) (lf 15235530972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 1080959575597105180) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551566) (lf 8855419052257054507084) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 893027) (lf 7674566187574735667212) (lf 893027) (lf 893027))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 1135039055815114780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1531287650886631492) (lf 8855464093750886432854) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16040911023) (lf 990906277297782806) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429659287) (lf 139646432673799) (lf 14429659287) (lf 14429659287)) (node (lf 1548475) (lf 7600896323561772761134) (lf 1548475) (lf 1548475)) (node (lf 121510733439131) (lf 9372081023002843512934) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114800375) (lf 1802296) (lf 17114800375) (lf 17114800375))) (node (node (lf 53328528777241) (lf 1144034161180262490) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047028805) (lf 8855355991966666555450) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 15235022880) (lf 843875) (lf 843875)) (lf 3383707))) (node (node (node (lf 122887) (lf 3440973) (lf 122887) (lf 122887)) (node (lf 26941055131661) (lf 963882476215304220) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 9372062994310682837068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958115) (lf 114358605185036) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 8486340038001930223660) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 8855446081551400173658) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587536) (lf 990910675612794906) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805780631) (lf 963872583899070522) (lf 10805780631) (lf 10805780631)) (node (lf 1441952) (lf 9298077843139431333934) (lf 1441952) (lf 1441952)) (node (lf 1135030266232520908) (lf 1044959917515800588) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496542763149099064) (lf 14496235582) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3422855203) (lf 1135032458745249797) (lf 3422855203) (lf 3422855203)) (node (lf 5167996995) (lf 8855401027962940342330) (lf 5167996995) (lf 5167996995)) (node (lf 57731273252903) (lf 124807857881144) (lf 57731273252903) (lf 57731273252903)) (lf 3490065))) (node (node (node (lf 1253511) (lf 3359063) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 1144027563506122780) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461164236816) (lf 8412724217184495861838) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693613) (lf 103363622961166) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 2015398) (lf 8265105209906579554348) (lf 2015398) (lf 2015398)) (node (lf 5973401673) (lf 9298276025712291807322) (lf 5973401673) (lf 5973401673)) (node (lf 111830139851395718072385586) (lf 14899478560) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868939) (lf 1135019264605519879) (lf 120409073868939) (lf 120409073868939)) (node (lf 125907840344261) (lf 9371909855430677545006) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612367) (lf 15234924564) (lf 140202699612367) (lf 140202699612367)) (node (lf 2072701) (lf 999917878491414608) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 1144046255204073477) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921925) (lf 9371954898024021098554) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642343) (lf 124809469542470) (lf 66528037642343) (lf 66528037642343)) (lf 3391773))) (node (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1026943867054456860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8265082710607389065360) (lf 9298276019115222040654) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584211047) (lf 96766955749396) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 112159246352412) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 9371954890327439704108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 9372081019704308629600) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566565) (lf 103365904662576) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797015) (lf 1117010363385823237) (lf 10805797015) (lf 10805797015)) (node (lf 118211393151171) (lf 8855473078959908634670) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025212113) (lf 138003474497562) (lf 123710025212113) (lf 123710025212113)) (lf 1720444884832141374)) (node (node (lf 3288670247) (lf 981879282806915100) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 7896134317226884448332) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835916005) (lf 1818723) (lf 136904835916005) (lf 136904835916005)) (lf 3260711)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 918836583665713180) (lf 3959775243) (lf 3959775243)) (node (lf 131405666967751) (lf 8855446073854818779212) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007727) (lf 747674508118507532) (lf 1007727) (lf 1007727))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 1144052852273938460) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531287650483863572) (lf 8855473100950141190230) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 9372026984762097385646) (lf 6493974574551758274586) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1761431) (lf 837765197262700590) (lf 1761431) (lf 1761431)) (node (lf 16980091067) (lf 8412553062806469427246) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 9372081032898448162936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 107764756545596) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297089471455658008) (lf 1117015861816655968) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13490512069) (lf 7896134307331279798330) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 1044959919126413348) (lf 1859747) (lf 1859747)) (lf 3260681))) (node (node (node (lf 1171591) (lf 3359055) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 1080976068271767580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412361) (lf 8412679181188222074958) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859787) (lf 127552744914956) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 3408249) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 9371783753541599313964) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631447) (lf 8486529214475047567450) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367650955440) (lf 96767761055776) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563942553) (lf 1026922976333217799) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 8412643134799017001006) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 1022435872199081998) (lf 123710025195727) (lf 123710025195727)) (node (lf 136905708437720) (lf 1818686) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1017906985415508131) (lf 1080990361923141637) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 6107521091) (lf 8265123232001670463546) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 127558583386168) (lf 131407277777063) (lf 131407277777063)) (lf 3277077))) (node (node (node (lf 1384593) (lf 3490135) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 1035945568885194780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 8486529207877977800782) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177957) (lf 118756785979406) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 171527639466008) (lf 9150548925446248644652) (lf 171527639466008) (lf 171527639466008)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 7969876235535350530084) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477275) (lf 1080977167783411717) (lf 33537319477275) (lf 33537319477275)) (node (lf 1026932878448541828) (lf 9150566940944269787182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 14967038159) (lf 1022425977131155478) (lf 14967038159) (lf 14967038159)) (node (lf 1711436586065690684) (lf 14899871824) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10847144907794660253702) (lf 1144050653250650117) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12248998395249496195084) (lf 9298185936127558189114) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642341) (lf 124809335406672) (lf 66528037642341) (lf 66528037642341)) (lf 3522845))) (node (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 1135030259721961500) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609772716176) (lf 8486484176279750525014) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523735143) (lf 1044916484390240276) (lf 8523735143) (lf 8523735143))) (node (node (lf 945840594210685075) (lf 117653515763717) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 103916399583387) (lf 9298185928430976794668) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 9371981942711529554020) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712114405) (lf 107763951239216) (lf 16712114405) (lf 16712114405))) (node (node (lf 14966595735) (lf 1135024762163740679) (lf 14966595735) (lf 14966595735)) (node (lf 7896134315035445444742) (lf 9150666020136072118318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025113761) (lf 16845586458) (lf 123710025113761) (lf 123710025113761)) (lf 140204511772910)) (node (node (lf 3825541157) (lf 1080958476085461020) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 9150512914241415659596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 5903597691702104670220) (lf 136905372803301) (lf 136905372803301)) (lf 3457325))))) (node (node (node (node (node (lf 155659) (lf 3178809) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 918829986595848220) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 8412679180088710447180) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 81373255860236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 3506533) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1135032458745249820) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (node (lf 7449731119) (lf 14765162516) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572884127876) (lf 126450682527749) (lf 83572884127876) (lf 83572884127876)) (node (lf 137451504222362) (lf 9150666019036560490540) (lf 137451504222362) (lf 137451504222362)) (node (lf 1794139) (lf 9372063007504822370404) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 14899609648) (lf 2023543) (lf 2023543))) (node (node (lf 14966513807) (lf 1035947767908483077) (lf 14966513807) (lf 14966513807)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 1022431475360464928) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195139))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 1026922976333217820) (lf 11745452195) (lf 11745452195)) (node (lf 122609439662223) (lf 8855473095452583051340) (lf 122609439662223) (lf 122609439662223)) (node (lf 614443) (lf 103363488743436) (lf 614443) (lf 614443))) (node (node (lf 9961593089371192508422) (lf 3408241) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879702673) (lf 9150368781461153497132) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 9298239994716249522262) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13577312605488510992464) (lf 7674692296060883664922) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797333) (lf 1026916379263352839) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 9371783754641110941742) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890977997) (lf 1022405085738827788) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023639) (lf 118759872987196) (lf 2023639) (lf 2023639))) (node (node (lf 15100813465) (lf 1035953265466703877) (lf 15100813465) (lf 15100813465)) (node (lf 14564270277) (lf 8855364999165921312826) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 124809335062566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244301))) (node (node (node (lf 204807) (lf 3342673) (lf 204807) (lf 204807)) (node (lf 97318390292621) (lf 981897974504865820) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 9371909873022863589454) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 87970459942926) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 12617810068) (lf 9371864818334892130348) (lf 12617810068) (lf 12617810068)) (node (lf 8191327264458147414166) (lf 8855473103149164445786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958515) (lf 10737926176) (lf 958515) (lf 958515))) (node (node (lf 10404368996933625331722) (lf 1035930177937129530) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8338874188302428700867) (lf 8043744282121173909550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 124804502323220) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 14765555780) (lf 1040507) (lf 1040507))) (node (node (lf 11611185315) (lf 1135033558256893959) (lf 11611185315) (lf 11611185315)) (node (lf 13758980235) (lf 9298140900131284402234) (lf 13758980235) (lf 13758980235)) (node (lf 8781695141208057757862) (lf 16845865020) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277079))) (node (node (node (lf 7379454317793767374980) (lf 3391835) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 1008926169741606940) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556937) (lf 8855473096552094679118) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906676941) (lf 6493947549655459119124) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 126452897726469) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399027) (lf 8855419034664868462636) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 9298194964217533874272) (lf 6510288921) (lf 6510288921)) (node (lf 2056403) (lf 127554355527716) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477269) (lf 1144027563506122759) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687899719) (lf 9150593962542034059310) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 16845553686) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703804) (lf 14899937368) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11745419427) (lf 1144052852743716988) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082829) (lf 9371981919621785370682) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 1044959922616074328) (lf 66528037642313) (lf 66528037642313)) (lf 3293473)))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1008901980485435420) (lf 15637749925) (lf 15637749925)) (node (lf 61028331806735) (lf 9298122895628379537484) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579047833768) (lf 84671790792716) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 1135033558256893980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 9298167937122211463254) (lf 14698569875) (lf 14698569875)) (node (lf 16175194287) (lf 87970996813846) (lf 16175194287) (lf 16175194287))) (node (node (lf 1252047977019793414) (lf 138546786828293) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 68723570860061) (lf 9372062976718496792620) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388194831515674) (lf 9372026979807314968678) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800679) (lf 13153894456) (lf 8523800679) (lf 8523800679))) (node (node (lf 122056529330318) (lf 1135026961791287386) (lf 122056529330318) (lf 122056529330318)) (node (lf 7047028807) (lf 8265060181606887161914) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976446263456) (lf 122056528912416) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3449251))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 1135009369000722460) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 9298239989218691383372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056429) (lf 9395748876) (lf 2056429) (lf 2056429))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 11879686289) (lf 7896044227642150830124) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 9372081014206750490710) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507191877809) (lf 103364428267546) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 1116988373152940039) (lf 5972959257) (lf 5972959257)) (node (lf 1540272) (lf 8486421103894734667822) (lf 1540272) (lf 1540272)) (node (lf 1135030266232520908) (lf 1022431474018287628) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496543863466164312) (lf 127555966140476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1335331) (lf 1080989262411497479) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 8043744288718243676218) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260687))) (node (node (node (lf 598057) (lf 3473749) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 1080977167783411740) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 9150566958536455831630) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194605) (lf 999895883829346318) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 134153036398740) (lf 9298086849239174463532) (lf 134153036398740) (lf 134153036398740)) (node (lf 9076798001593970114710) (lf 9150666044325327929434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 114359947362336) (lf 811091) (lf 811091))) (node (node (lf 12550627467) (lf 1144016568994218042) (lf 12550627467) (lf 12550627467)) (node (lf 6778626117) (lf 8855401021365870575662) (lf 6778626117) (lf 6778626117)) (node (lf 122610245099727) (lf 1022435872601735188) (lf 122610245099727) (lf 122610245099727)) (node (lf 2089211) (lf 14899789894) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 1117024658043895920) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504387) (lf 8855446063959214129210) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 1022431477910601798) (lf 62129454243941) (lf 62129454243941)) (lf 3195163))) (node (node (node (lf 1812062219) (lf 3539291) (lf 1812062219) (lf 1812062219)) (node (lf 34637770743847) (lf 1117012562409111580) (lf 34637770743847) (lf 34637770743847)) (node (lf 132506252353737) (lf 9150666037728258162766) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906480301) (lf 990879888884105236) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422740499) (lf 102258473926661) (lf 3422740499) (lf 3422740499)) (node (lf 34638576115755) (lf 8412724198492798189612) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622509769) (lf 9372026976508780085344) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389599349) (lf 114360350015526) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020867438799962124) (lf 1035945568885194757) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217821732469624815622) (lf 9150611976940543574062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556703776) (lf 1022425977399590938) (lf 193520556703776) (lf 193520556703776)) (node (lf 2089087) (lf 15571075176) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 918828887084204060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 9298276008120105762874) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487591464) (lf 1859804) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 1116988373152940060) (lf 3959791659) (lf 3959791659)) (node (lf 12322920480632667160590) (lf 9150566957436944203852) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 893003) (lf 990879888347234316) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 3342697) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 1144046255204073500) (lf 1450033) (lf 1450033)) (node (lf 1531272257321074708) (lf 9150611998930776129622) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17114718415) (lf 118757322850326) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237139) (lf 1035922479140667397) (lf 1237139) (lf 1237139)) (node (lf 12685107373) (lf 7896044228741662457902) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 9298276037806919712880) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 1818680) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528777233) (lf 1026943869403299936) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973352521) (lf 9150503897146556252218) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 1022413883442593828) (lf 1876195) (lf 1876195)) (lf 3178761))) (node (node (node (lf 188423) (lf 3457357) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 981896874993221660) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 2056431) (lf 118756651761676) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8855274919476792344620) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 9150593986731289870426) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 118757591285786) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563877015) (lf 981886982408585274) (lf 14563877015) (lf 14563877015)) (node (lf 12617908384) (lf 9371864819434403758126) (lf 12617908384) (lf 12617908384)) (node (lf 138553297944780) (lf 15234859020) (lf 138553297944780) (lf 138553297944780)) (node (lf 136905775456473) (lf 14899970110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11208532131) (lf 1135032458745249799) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 9150548933142830039098) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798918) (lf 124808529051704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178773))) (node (node (node (lf 1384583) (lf 3408215) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 981902372551442460) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 8486511193479468286030) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389501005) (lf 107761669537806) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 2015382) (lf 8412679162496524402732) (lf 2015382) (lf 2015382)) (node (lf 8120901719) (lf 9372063002007264231514) (lf 8120901719) (lf 8120901719)) (node (lf 2023669) (lf 127554087092256) (lf 2023669) (lf 2023669))) (node (node (lf 981886983751221386) (lf 963883575726948357) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 918844288368394372) (lf 8265123225404600696878) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967070927) (lf 1022401787874983958) (lf 14967070927) (lf 14967070927)) (node (lf 1711436586065756268) (lf 118761215164496) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1368103) (lf 1144046255204073479) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8486529196882861523002) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243881) (lf 1044959921408114758) (lf 62129454243881) (lf 62129454243881)) (lf 3440925))) (node (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 91277957880799342247591950) (lf 1035951066443415580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8855378520966094717072) (lf 9372062995410194464846) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523751535) (lf 9932570644) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 113254932381701) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 8486529189186280128556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930377) (lf 8855473108646722584676) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024117) (lf 891809487940730928) (lf 1024117) (lf 1024117))) (node (node (lf 10805797007) (lf 1117010364392734806) (lf 10805797007) (lf 10805797007)) (node (lf 127007486173379) (lf 9150620984139798331438) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025212065) (lf 124809469181978) (lf 123710025212065) (lf 123710025212065)) (lf 1720444884832075838)) (node (node (lf 3825541159) (lf 1008900880973791260) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 8265069198701746569292) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 1859806) (lf 136905372803303) (lf 136905372803303)) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3244349) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 927843783054671900) (lf 11745468587) (lf 11745468587)) (node (lf 114912858267791) (lf 9150593979034708475980) (lf 114912858267791) (lf 114912858267791)) (node (lf 909387) (lf 999895883695128588) (lf 909387) (lf 909387))) (node (node (lf 918828891447050372) (lf 3506539) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672337) (lf 6862972516317008347180) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531287650886516756) (lf 9150621006130030886998) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 1974385) (lf 990879889286758426) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 927837189810274350) (lf 1677910037) (lf 1677910037)) (node (lf 1548461) (lf 8486340039101441851438) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675162) (lf 1022395190134030348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783959) (lf 108864268189756) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297089471455658000) (lf 1117015860944044039) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14027399367) (lf 8043708259921224646714) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 15235055652) (lf 1876069) (lf 1876069)) (lf 3293449))) (node (node (node (lf 1237127) (lf 3440975) (lf 1237127) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 1117004865827602460) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62127843434569) (lf 8486466157483194499150) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859755) (lf 81373390077966) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 3424633) (lf 5435957263) (lf 5435957263)) (node (lf 12684927125) (lf 7896125292435443646508) (lf 12684927125) (lf 12684927125)) (node (lf 118211661586583) (lf 8855464095949909688410) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085497268139327664) (lf 10737877024) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8855364992568851546158) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 15234875406) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933528) (lf 15570108478) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351717) (lf 1080990363332509798) (lf 1351717) (lf 1351717)) (node (lf 6107521035) (lf 8412697184591615311930) (lf 6107521035) (lf 6107521035)) (node (lf 128108608413863) (lf 1859640) (lf 128108608413863) (lf 128108608413863)) (lf 3293461))) (node (node (node (lf 1646737) (lf 3178841) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 1080981565829988380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595529) (lf 8855464089352839921742) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980517101) (lf 122060555796494) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 1405189058262794264) (lf 9298122878036193493036) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332287348761) (lf 9150612004428334268512) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056439) (lf 990906278237306916) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1080977167783411719) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649892996) (lf 9298140893534214635566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587351) (lf 124809334931478) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 127557308317776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342766243) (lf 1144050653720461432) (lf 11342766243) (lf 11342766243)) (node (lf 12249124497688531386380) (lf 9371972912422530613306) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454227529) (lf 1044959922079203408) (lf 62129454227529) (lf 62129454227529)) (lf 3178785))) (node (node (node (lf 11476787339) (lf 3375461) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 1144037459110920220) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 8855419057754612645974) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 9932619796) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 117653515763719) (lf 1220629) (lf 1220629)) (node (lf 137451571470506) (lf 9371972904725949218860) (lf 137451571470506) (lf 137451571470506)) (node (lf 1117015867454570648) (lf 9150666049822886068324) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2040053) (lf 108863462883376) (lf 2040053) (lf 2040053))) (node (node (lf 14966595727) (lf 1135024762902249558) (lf 14966595727) (lf 14966595727)) (node (lf 8486430125394151096454) (lf 9298239972726016966702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961617) (lf 1022413883174158368) (lf 123709890961617) (lf 123709890961617)) (lf 140204511772894)) (node (node (lf 7046766629) (lf 1116987273641295900) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 9298086866831360507980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 7674485122781442850828) (lf 132506789388489) (lf 132506789388489)) (lf 3506477))))) (node (node (node (node (node (lf 548875) (lf 3211577) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 927837185984806940) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139655) (lf 8486466156383682871372) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579048063144) (lf 6493947545257412608012) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1144039658134208540) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 8486511197877514797142) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 1044957169273602068) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 126452897726492) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 9298239971626505338924) (lf 1548349) (lf 1548349)) (node (lf 1558312547387064394) (lf 9372081021903331885156) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 8523817079) (lf 127555160834096) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971266216078) (lf 1035947767908483079) (lf 87971266216078) (lf 87971266216078)) (node (lf 4899528773) (lf 7600977394952135344186) (lf 4899528773) (lf 4899528773)) (node (lf 8302034753247350751392) (lf 1022435873407041568) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260675))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 1035930175722176540) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 9298194953222417596492) (lf 131405532684431) (lf 131405532684431)) (node (lf 109412288176133264657432618) (lf 891789696731430924) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 9297942734051098345516) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788950) (lf 9372026971011221946454) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13577312605488510992432) (lf 7969840201240773361690) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 1035923578652311557) (lf 3825410069) (lf 3825410069)) (node (lf 174826577149998) (lf 7600977388355065577518) (lf 174826577149998) (lf 174826577149998)) (node (lf 139103322218715) (lf 124803965452300) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 122060556173372) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 1035953267547095140) (lf 1319057) (lf 1319057)) (node (lf 15638012101) (lf 9150512904345811009594) (lf 15638012101) (lf 15638012101)) (node (lf 128108474179749) (lf 1044959919260631078) (lf 128108474179749) (lf 128108474179749)) (lf 3162383))) (node (node (node (lf 335879) (lf 3375445) (lf 335879) (lf 335879)) (node (lf 95119232770189) (lf 1008919572671741980) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418129) (lf 8265123242996786741326) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194661) (lf 90169483231246) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 16376103076) (lf 8043708252224643252268) (lf 16376103076) (lf 16376103076)) (node (lf 9076798002144061571222) (lf 9150621008329054142554) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974947) (lf 107762877497376) (lf 974947) (lf 974947))) (node (node (lf 10404369013426299748362) (lf 1080966174210916410) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 1022420479438716948) (lf 140202833862863) (lf 140202833862863)) (node (lf 1007707) (lf 14899773508) (lf 1007707) (lf 1007707))) (node (node (lf 125905692565667) (lf 1144040757645852677) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 9371927876426256826426) (lf 13893198019) (lf 13893198019)) (node (lf 9076843046387410583718) (lf 1859646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293463))) (node (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 1026940568519524380) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579145) (lf 9150621001731984375886) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676909) (lf 990876590349172756) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 94560953008133) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 9150566939844758159404) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 9371981940512506298464) (lf 8120901705) (lf 8120901705)) (node (lf 1859795) (lf 999895885439959078) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477261) (lf 1008923970718318599) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687948871) (lf 9298167915131978907694) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556769360) (lf 1022405086678351898) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548161054572732) (lf 127557845188696) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127005338427555) (lf 1144052852877934716) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 9150666026733141884986) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 14496325720) (lf 66528037642281) (lf 66528037642281)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3326265) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 1026916379263352860) (lf 15637815465) (lf 15637815465)) (node (lf 43435743043599) (lf 9371909871923351961676) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052578913616040) (lf 6493974566855176880140) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 80999653353768227677749252) (lf 3506535) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071953480082866318) (lf 1144040757645852700) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5973368901) (lf 9371954913417183887446) (lf 5973368901) (lf 5973368901)) (node (lf 17114718439) (lf 96767089967126) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253527) (lf 138547525812252) (lf 1253527) (lf 1253527)) (node (lf 68723570745373) (lf 9372080991117006307372) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610379350227) (lf 9298276032309361573990) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800663) (lf 120960238354488) (lf 8523800663) (lf 8523800663))) (node (node (lf 122056126677134) (lf 1135026961187028999) (lf 122056126677134) (lf 122056126677134)) (node (lf 5436416069) (lf 8412634134196832010298) (lf 5436416069) (lf 5436416069)) (node (lf 1013430876934635680) (lf 124809469231136) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3482023))) (node (node (node (lf 1351813) (lf 3375437) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 1144016568389681180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297806) (lf 9372026965513663807564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941707) (lf 7969876222341210996748) (lf 1941707) (lf 1941707))) (node (node (lf 13892706443) (lf 3359091) (lf 13892706443) (lf 13892706443)) (node (lf 16174686381) (lf 8264979109117012951084) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 8412724223781565628506) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 7969930273233320935450) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5973155865) (lf 918836587625283642) (lf 5973155865) (lf 5973155865)) (node (lf 1540256) (lf 8855355985369596788782) (lf 1540256) (lf 1540256)) (node (lf 123160135155916) (lf 1022435872064864268) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496543863466164280) (lf 122059078811710) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2617548835) (lf 1080989263955099748) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8265105217603160948794) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 15235153968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293455))) (node (node (node (lf 79791760605869320014184452) (lf 3490133) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1117005965339246620) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901283135817486237712) (lf 9298140911126400680014) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389501029) (lf 96766553096206) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3441021) (lf 10805715087) (lf 10805715087)) (node (lf 16577257623) (lf 9371873825534146887724) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 9298239996915272777818) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 118757993938976) (lf 811059) (lf 811059))) (node (node (lf 14698111115) (lf 963882479503720524) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 9150548926545760272430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612375) (lf 124809469132820) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056411) (lf 127556637229126) (lf 2056411) (lf 2056411))) (node (node (lf 15369314469) (lf 1135039055815114757) (lf 15369314469) (lf 15369314469)) (node (lf 14698504331) (lf 9150593969139103825978) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755045) (lf 1022435875957178438) (lf 66527500755045) (lf 66527500755045)) (lf 3244315))) (node (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 25841409253391) (lf 1135026961187029020) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353681) (lf 9298239990318203011150) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298240007367613317292) (lf 999887088138846228) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3422773267) (lf 102258473926663) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115739) (lf 8855446056262632734764) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930391) (lf 9298276029010826690656) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131109) (lf 14899527718) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478020865789331144716) (lf 1035945571099918422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127007486189767) (lf 9298185929530488422446) (lf 127007486189767) (lf 127007486189767)) (node (lf 1585320401054597152) (lf 1022431474957811738) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 1720444884832141422)) (node (node (lf 1384489) (lf 927836086473162780) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 9372062984415078187066) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205353373736) (lf 2056412) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 1135002771930857500) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300559) (lf 9298140910026889052236) (lf 114912858300559) (lf 114912858300559)) (node (lf 892971) (lf 87970325725196) (lf 892971) (lf 892971))) (node (node (lf 774698310208405636) (lf 3359083) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365801) (lf 1135043453861691420) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531287650886631444) (lf 9298185951520720978006) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 17114718383) (lf 14765178902) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429642899) (lf 837765192095219717) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 8043618181331607306286) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 9372063014101892137072) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130775) (lf 12616974396) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297054836503805968) (lf 1035951066443415557) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047094345) (lf 9298077849736501100602) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 124805576065060) (lf 1892579) (lf 1892579)) (lf 3211529))) (node (node (node (lf 319495) (lf 3490125) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1008918473160097820) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 8043744299713359953998) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958091) (lf 14765096972) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3252619) (lf 1140973581) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 9150422824656682041388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 9298167939321234718810) (lf 119311441649815) (lf 119311441649815)) (node (lf 8892402629997261095088) (lf 14765211674) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780629) (lf 1008908580172857402) (lf 10805780629) (lf 10805780629)) (node (lf 4765294659) (lf 7896134300734210031662) (lf 4765294659) (lf 4765294659)) (node (lf 138553499295948) (lf 1022425976594284558) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933528) (lf 1802302) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11476967587) (lf 1144039658134208517) (lf 11476967587) (lf 11476967587)) (node (lf 5167996939) (lf 9298122885732774887482) (lf 5167996939) (lf 5167996939)) (node (lf 108203214782563847118798886) (lf 124809065988152) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157))) (node (node (node (lf 1646727) (lf 3424599) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486564) (lf 1008923970718318620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595533) (lf 9150593980134220103758) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389500973) (lf 108861181181966) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 16510140566) (lf 8486466138791496826924) (lf 16510140566) (lf 16510140566)) (node (lf 5973401625) (lf 9372081016405773746266) (lf 5973401625) (lf 5973401625)) (node (lf 2056437) (lf 96768029491236) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236565) (lf 963883575726948359) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 8412697177994545545262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587355) (lf 1022407285433204758) (lf 17114587355) (lf 17114587355)) (node (lf 14020088513050675347516) (lf 122060556337232) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846892702916925472774) (lf 1135043454465704056) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 8855464078357723643962) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 15235334214) (lf 66527500755017) (lf 66527500755017)) (lf 3473693))) (node (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1080987063388209180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906966672) (lf 9372081009808703979598) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211023) (lf 990895282047123476) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 113254932381703) (lf 10403111059) (lf 10403111059)) (node (lf 94905178115550791936065562) (lf 8855464070661142249516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930329) (lf 9150621013826612281444) (lf 136904298930329) (lf 136904298930329)) (node (lf 958565) (lf 11811668016) (lf 958565) (lf 958565))) (node (node (lf 14966595739) (lf 1135024762163740677) (lf 14966595739) (lf 14966595739)) (node (lf 127008023044291) (lf 9298194936729743179822) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179345) (lf 1044959918455324698) (lf 123710025179345) (lf 123710025179345)) (lf 14093884496544902529086)) (node (node (lf 7046766631) (lf 1026915279751708700) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 8412643151291691417676) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404873) (lf 2056414) (lf 132506789404873) (lf 132506789404873)) (lf 3375405)))) (node (node (node (node (lf 1597603) (lf 3309885) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 963872580610506780) (lf 11611234467) (lf 11611234467)) (node (lf 131406606508239) (lf 8855464088253328293964) (lf 131406606508239) (lf 131406606508239)) (node (lf 909355) (lf 96766418878476) (lf 909355) (lf 909355))) (node (node (lf 918828891648401540) (lf 3539307) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 7600842279266732589100) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 9298194958719975735382) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 87971265249306) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797335) (lf 963865986829303854) (lf 2214797335) (lf 2214797335)) (node (lf 2072765) (lf 8855274920576303972398) (lf 2072765) (lf 2072765)) (node (lf 9224371956933029609626) (lf 1022398488668962828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089207) (lf 990906279847919676) (lf 2089207) (lf 2089207))) (node (node (lf 1297089471455625232) (lf 1117015861950873696) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 8265069188806141919290) (lf 14564270279) (lf 14564270279)) (node (lf 57731139018789) (lf 1022425978204897318) (lf 57731139018789) (lf 57731139018789)) (lf 3326217))) (node (node (node (lf 1368199) (lf 3457359) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1135019264605519900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 8855401038958056620110) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056363) (lf 82472901722126) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 16443220133) (lf 8412634126500250615852) (lf 16443220133) (lf 16443220133)) (node (lf 122609976533143) (lf 9150612001129799385178) (lf 122609976533143) (lf 122609976533143)) (node (lf 974965) (lf 990895282852429856) (lf 974965) (lf 974965))) (node (node (lf 50031738724379) (lf 1035930175722176517) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 9150512897748741242926) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 16845488142) (lf 15101321435) (lf 15101321435)) (node (lf 136905708339416) (lf 114362363281476) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10773096719422698307588) (lf 1080990363466727526) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893214411) (lf 8486484160886587736122) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 2056248) (lf 135805189808295) (lf 135805189808295)) (lf 3162391))) (node (node (node (lf 1384601) (lf 3277145) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 1117010363385823260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 9150611994532729618510) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177933) (lf 14765113358) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 1405189058262794264) (lf 9371909854331165917228) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426882121) (lf 9371972933313251541088) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023651) (lf 118758262374436) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025429) (lf 1135020364117164039) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 9371927869829187059758) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 124809469149206) (lf 17114587343) (lf 17114587343)) (node (lf 1711436585663037500) (lf 122060556402776) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 127004935774371) (lf 1144050653250650119) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 8855473085556978401338) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454227497) (lf 15235416144) (lf 62129454227497) (lf 62129454227497)) (lf 3211553))) (node (node (node (lf 13624270987) (lf 3391845) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 1035953265466703900) (lf 97318524477583) (lf 97318524477583)) (node (lf 712787) (lf 9150566962934502342742) (lf 712787) (lf 712787)) (node (lf 7449927727) (lf 990906277163565076) (lf 7449927727) (lf 7449927727))) (node (node (lf 1946329107) (lf 117656804573212) (lf 1946329107) (lf 1946329107)) (node (lf 137451571470490) (lf 8855473077860397006892) (lf 137451571470490) (lf 137451571470490)) (node (lf 1117012018962432152) (lf 9298240002412830916708) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549861) (lf 114361021104176) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403111055) (lf 1144031961552699397) (lf 10403111055) (lf 10403111055)) (node (lf 8486466154191170060422) (lf 9372026949020989390894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 124805307629600) (lf 123709890961569) (lf 123709890961569)) (lf 140204511707358)) (node (node (lf 3825606697) (lf 1135001672419213340) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 9371873843126332932172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789388457) (lf 78074720927756) (lf 132506789388457) (lf 132506789388457)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p34606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38b281ac75b206723243c988d70edd40c60d58332a05f1c947de502da00a235a815c8bf111540a610b8272a04f084c14d827291332264313502586ce16e2811c88d11562162800c777200209ca810c62710d222ac44d46358c7218d417e501f8e8e085c192813f1f8f3f1c3bb501d8e8e141c3618758a037185c31286ab04ca104a80cc47f0949405e32490158e861d523b7c7450edd404e21a86a4a02323243aa500f8a0e0f74805d00b10c5403646b900b91b220ba804c13d02e60bd4183832aa00f218c802c8d91191200e4558802a0071d1410b832504f21ddc800c8031156237a3cdc8a10f353ffe19d837c8b7700fc2dd828103d9025e0158251012d3ff63db8ffb918e1f7a7fcc0bf032d3dc607a86e889671c8c7b844ad895a12cc3744ec987160e547644ff7836a074c7fac70305913fce0da81d29fe306e41174fef87360e741fc4fed8ea208843214feb8d220efc3214fe983fe0b6a7f3c21d0cda3f961e186429fc701041d080649fc33b543518ecc9fbf09547eec02b012d1fa646387e8905323144144fdb8e9a1c4c7e8446588ca01927ecc79311921d727ebc743102220643c98791119221ac284850b0d8618543ae4fd18d2e1dea7dfc2f70da214327d7c74b0cc61bfc3b24fa58756019240ac8150eba23243c98811115e0bc431186d2902b184c30b86d305e222cc45f88149f130544409478d869a1bdc04685910b4a22043c687f98ff220cc7cb8f778c4a0f7a79ac05909f5309641b86270f2222724dec47f09a212923c7c69908651d860a5814f004111de46c881082db05b466284771a1907760ee82d288ef2a247bb814b029e05445ef84770f1e309428985550e9e158c4df89bd1e6a1d845b94f35864a3cea3b0c0b10d3210bc219839d1cba3a4c03281a7054a11640c6828f052214dc167863d06561d843744e9383c20a8c1484e5d8346043c0c64c258aaa1d3c4df89bd0a36122c0108f35064a2dcc0588699044a0794149478f95123ddc23b874f0e8a3194340878f184a397421a8e930a36121464d870f09a23f42749c15117be1d1428985291a163e2446488cb0f261e2c46b88730ede159c382870f099e3eec64d4e5d9eee3094632868102a22f7c3a28e5d0a52342c7c488c90f26235c7df4e5d98ca11dc0a88bdf029e052c3a789bf137a146c3708485091600841c18f4b1e6a3d5c192840b16e639740f2817f05b130960a88bdf0e9e1d142888faf11ae1e4c4648f891a1619a418f8fa50ed51e3e63286810ac63094238843707623f5c0c085111f5e154474988d711be326c3c9878f10e220fc2b384a308213f5e6128fd5886e3d6a7e8c76f1f5b3ea42b34f9d91b221c27c2c78b11b511de2b183c30792145428c8c2518ca10dc7ab847188e2017423b4f778e9e1d147bb87931076214c46b8faf1f0a148c1d783c3079230946328681086e1dbc209870f0142326c08d818e9f0b3ebc3a2847d090a326c38784d10ede129c3408683020e31945b980b1031d3dde3a28f7717be23247c48d0b1f4a3e7457f8f85184a14a418f8fac9f0b20bc438874f0cb202347e08c650aaa3e1479d8c9b064a13445b9856b016206440c54fc1886e0ec41ee4fa58e8a23247c487011a153e7633583210e9e1d927c4c30d1f393dde3a2881315fe3e2446b879311923e347bb8d0a9f1b0c5c7c34f898e9e26fc4de8faf060a1904115822d1ee73dcc2914767886e15b20b6ca891a1a1d147e08793119205b409e813f17be1d444098aff1eee1d9c68548138ea2088418a83008ecf1c0418b87650c620c020b6cd0d15123e345ef816d060e0c341848d0b15fe1d2c3808fa482db2a247e087930fa221c446487f70ac61d140b68aff042a3ddc68587010ece3424383881305ee1b44284831f10ca3f443c582c7052a236c0de8f890475204e3a2881310321e2c3c888db10d61dbc30e850a9fa3138c2b58fcd83220caa7cbc6591f2d05b67e48b730e8a0a7c10e8fcd010e05b40c88fd09fa71d2c380866b06421d927e8cfc916e60a7c7e7c31d06553f367e58d0b0eb21d6c379864519ea074412c4fcb8cd60c8412d4fc98e8a0c9434182170eea3f1e7cd82f49f1b34347e0879311923f147c68d0a9f8b1c043a883170eca18c417e47678df21d2c282831f0eca1d9c7e1c6690a5d3f0646b88630e8a1204283861d1f7f1dbc382870f19363ef608d82d49f77046c2634fb989a2159a7dbc5950b513ed639286e89f671d3c1e185209f631d1434083b90ede1b242834faf8e8a15442aa8c9b18ca1c3c340876e9f5b1d2c33483c30ed61b6c2904fab874a1cda7d4cf7910e13e9e3a587669f4b19ac3b24fa386a200827d0c74f090a15341e4851a9f3f1d3c242854d0792148a7c6c7451f1a3e7637a87589f1b1d147bb8f8d15fd3e463a882fc85e70bcc3628f909f37236c7ccc8cd10253e5e04682409f2b089c17e4f93886e159a7c8c2f50c2e1d5a7c7c3a70c193e361108751060e0bf27c5c74510c621943c9878b1192236c3aa8f898c221dba7c3c75102a20bfa7c2c3c9090a148a7c1c62711b6226646688989f031bb432a87569eff1d343bf4f7d8e8e12042834f7b86760e6c37d83589ef3236446b4f778cae1d6c1878a889eeb14847b9c48b091a00827b8c5970d2607ac2e4434186820e0a7b7c71f0f01181e1d883670821181630280630c0d) (ReplayFast.packedGroup 6 0x3dba849c74d212516ee10385ba812f035c04b50698b2a41a27ffc0411ffd41163a59044a27b1a04824504b8e9e412a7f9c2051fe507b601f81ec86ff01041bf438380820e0a1bec04106f90dee020837a870301041c0434180820d023bec74d0ef91dee3a6877a8f031d343c041d3805e074a28fc74f0a3d14763a7851c8a471d3c291451b8e9e146a290c74f0a410276015809c813300ac04c41bb8b3606ea1a2c599068904160168104816700ec05945c98b2e172204dc02b0135027e015809e8b5716542d545ad8b2a16b22e3c5970b8d17162cb85c48b87165c2e145c18b2e17021abc03106ad0d56018835486b700c41ad435980620d621aec03106b90c0e3a883028b5f16542d7476b8e961daa3b4c74b0ed11d963a587648ec71d2c3b1512b8e8644aa2d4c65b0b51419e01f90669ef700c47bd47838f06002a03fc07f0c8544ee02781030f6e1e5a89ccf071e021cac778513786fe16641a186e881f71ba407d9132a26b18f4116822b0dd2121e2438489004144ce31e863b010a413a898c67b0b6d44be36c86df0e6d444e2cb81eb222544b637d85fb0e6d44ae3a3874519ad42ee38b868b0b2e17d485d47778cfe1c343bb51298e1a1c3c64f4fbb8a8a3eea893cea102b2387a751ce7502ae3a8a3a0c6830cf62dda39fc73f0daa1d02892c39f074a0d12874c4f521d1448e0ab81631c15448634583bf085d447e2c781770b09447634584570d71446e34584630d71446608782d490231d0c4085117842e42ba88ac71905a542be1929114919742bc465425f855e097a88ac6831fb31d0c7ec44af8db612bc39d4e9b8de6193c3abc7430ead39ae2cb91128ff722ac3fd4e0f9d3639ac0ae8e0e8f971a2c22f843082871f2c0a147598e861d62889c5f50e2a43e2888ce711c2e057474f510f8d16117c35c510d8bea442e34386b4a00b120c2844fd98eae235e80288d6907f22ac41f48119fb22042884c2a70665441e37e9102a20b18e435c5103805a00bc165480191b22002182c27d06094406345845f0d6543fe34590fd88ae1aca87dc6890ef543e634385c290c7218c46c88710acd43de2778736a1eb1a3415386b4a1e71c6439c45a98b2a16a2445c88b117e20f22d4c6fb0bf616a2441c8ab110543c62a4858ca1df19ec2da4799916e1e6402750ed88a2435e86b804ea1d7220445f88ce90bb21743dfc8c50f7d43a627b80649163233445886d2a1c7066487187c28f6f231c3db41a18fc206827fdc0e302151e8e7fd87a2a1cf11bc03248b3917e22cc36950e58fba1e9e46287a6a1c722dc3f050e18e22129481185b4a1bf231c3d150dd8276036c03250db807a00fc16b50d99bde1d3c29850d78f3222dc42050d5856201923f5c7ab116e1faa869c0d300c9407e341870f203d434615a82b300c9433e15090cd8d1a0a3a865c121025e129a3aacf7d0dea18543aa50c9890a0d0c1bd50c783f206fa855d0ab0a42190c246848b0446087c0104fd18e9a3f427cec74d0e361a3c3bd462d9f3a218a17ec6310c5a0bf242bc8bf10ad431606f80649f7f1d2409f8fbea187209440d50c1853e0a3a446c8ab111942fe2a58f7ea17b13447b250bb86f2170246bc8d710221dc63a287710d960bc285cc8730ad542de23b88c8a16b1a9c14a828aa167120c28350b1906242be46688729077236441d50258b264092856c70d0cf61dba855c63b0dce1482854c227209941461b385b490f321e482850a78cba1d92852c08d069a0f7a851c4350b961aca3e5c8c50f9542863f1879b8f36013a7bac7510c8208ac1168f74a13f1f84404c8b710112036437880ca13b120c253509b8b7a182a84cc65f0d651d6e3ad876ea12f19d43b750958d1a1ae244dc89b0c4d1de63448778a1271c743bc501d86ce3d323c5c78b11951e4e21c86aa8eb71d1c46b88db0f261e2c4648865203a18543ad5091827a0bfa180c751044e0c02847c0b1085d40463a3887920224142846c76f20e741cc42b501190c61dbc3c986bf2021422e46c8862a0a31d1c28585090c3a41423bac7450ee9054e3a8822d02a60c0a844c3790965421e34087748eff1a243bf4fed8d163fb243cc74311ae236c3c9878b1192219484347918f2221e27cac7511f29421e28585090c2a1b0c3aa5085862e3e42841c4d1094d40d614a832a85ff1d4417f44fd8cae40d227cc4f900c213f2840c11b031141fe39284cca0fb40144004f6f8ea23dba83dc7510e3a1df283cc7510f0141de3a88151209541d6392811b05b1132e32a9070898b132c37084c4a0e722fc46e43c787960f1c01050718e8a1d54816906f8e8a1c3433d87708b73164c2dc506d8b2e1a441bc87210b9141ae1df903a8ebf1bd43af5069841208142d550678b2e166c0f64f839f061dba44bc793112e189a3aec75d0c4e232446c889690d71e4443550658caa4182831c65720c31d1482e875520bf23243c9886311ae3ec282ec3b90d021d1435f86c30ede3e14283505b919a21921e2c3c50782008282cc76f1f0b3e14432505787723df282ac5cd0b6d414e81588dca0a31b243b7504f8b32166c010504d8ea20c12825c4850aa2148a824c70f0edd411e4688835915620d2822c52b0cd21da2821c64d08720ec404683dca0831a9c81fc8cb119a229281ecf79114540ee3368feca07319d481bc7450ee139f67628e7d02c6)) (q (ReplayFast.packedGroup 6 0x142292dc34d0b49496689a8f90a4af0ee43428414a4ab31bc1bc8d0aa4a70f1c32151958e064652928c4971092236a927c481240d4936277923ca49711541df91f98d2247e2924c665248f1c0c7db46218c42141a922c84910a9490e389877ca483195c80a523f8d062dca91ec717246148ee3899230a4731354253523789aa124a91ac4d5213948ce32b830f047548c637e873aa45f1c0c916c1d10b552b0632b8ac0a00b1a14802522b845a0c0a914c5cb0b85489e11391f2903b184c80a47b9903a1ee408152258f3e2322850d0a1032d420e23f9082a4471bb48b952218daa18d631a877aa43f01741ab521d86ea008290dc4350ad946e623f91b8a433074433385aea42f1bd48b990071f7d485630a9014a427085417a52118d32190a907c47f092548362ca86e8a4171bd426887592413232c2b550d7a1ae113a903c7070dda3e2a902c8db0f164052901c64f0de64052900c22123e547fe03b8fdca3fb071412b51fb890247b28a9c3c322a547e61bc8428a3ef1bd438784d123eb47ac2b551f386263e428f8c71b23df1a3c3c051ed8dea3e2e8c48f8b0a0e236c8f25073a0e6129a8f5c87310e21e2c7bc91e9a02a18443b751e79ef2141c8f2c61d0edd478e43488830b4147862e58736a3bf0d3432891dd8dee11fc249884d108e220c42185a1094a476e2e5835f0b8147664358508a3af40b43ab51d5909e234a8e9c33b06f547468b9843722b3456446951cf8ca2134437b847f069a124c1ec91cd906a21328e5c6f30c9e21a4435888311a6168c3ab81bd060e0b128e4c6ef090613548d5517f8a5645fa8e3c3ad0b8147162e485c10412183a8e1c64f20c147063f7834ea37f124474451bda0b6141a8ddc6f522e546e626a84a4a36f198c37f87629e7f10dc1a68f3ea36b22d48d9c72d2363214c45c43538cca0d4c7db51af911a22d28d6c3070ead46063319180a3570d348a251a98df245341d6873aa34f1e2c45d51a587621d728d1c4610b19468626890b9a31242e28cfc6ed09c6462445d8730a33b12948cdc85710cd46668c6850aa32f173c859c651216545168a28fbea32b0744163519391b6464682d8fbea31f400c7b6518da00e1d5a8c5c6570ead462682d878b0ea9461e3c287a8a30b1bf4164518382161efc3c351818dfe3eda8bfc6690ec545f622a83bf085145ee15282a300c945e634b8f7ea2ef16848bac493109e22128b9c655202945c633485290ec5181e21b8606a2cb085c8b2516f862e3eba8b6c4d51ec945ae32a915722d3401c80a51678792149c28d5165861a1d5c8b1d0b705e9458641f8868a2bf19a43b2515d8d2a424a8adc4e30acd45663c88566a2af120c8aac3b50a0d454e292851aa2a31a542a387808ebb1d0c10b830d0eb9453e4688756a29b1be439c514b841e18228a4c3b90a0d451e15682a900c9451624991439096219a898c6f121df138c39650e18b961682863c4850a3542ce1a685a0a157136c3965051842e0be2813c20f0c19406e389900f8d2a1e0241ec83d2013215c252500584262252215c6370855400e78a872b1ec9400619d837e9ff7173c3964ff789aa1cb27dfc3b51ef93eee3a490089ee71d3c85548d98d0a406a466c7452001231e3a3900e902b1d0c40a48c58b26438227ec74309f922fe1da8fbe8eab1d0c3aa48bd8e9e3dca45bc02f1fed0bce3a182f2916b1c4482848af8d06400a3c6c6590f19181e33e86069157164c89847778e8a1dda454c7251f7512be37084ae860b1d4418248a1806a3fea44fc59321dd097e330825e913b1d14802489b8e8e42ca443c027218d21fe33c902685eb1d2417a45a18b221682081c025020516d62c985b48383009c0e041c3804e070a0dfc027037d0d3e014834e8127008c049408f8046023a048c023012102560118094821700d4085410d806a0432084c0350211028e01980a2814f00cc05340a580660292054c0330151076601b81d883af00dc0eb41db806e076a1b5c03906d50db601c836c86d300e41b447738e8a1dca2dbc5930b6d1f4e46687d2906323344184849919a212243dc8cd10fd1e7e46c879e90a72364443484391b2214a005c8a100151fce45087f28f5b22843d6482b9142210a412c8a110551f0e45b87c28f7322dc3dc47ff904a1ffa3edc8250fb5032e43d80ca90b721ec42d484f90f6213a41bc87b106d1f6643d87d8912b22ac44d4893915622a2440c8bf1179212e45f884a90df22fc440482390462252430c82310c121164118844905b208c416482790de224a410c86f1041207e437881e8feb21bc3fa4785918e1e123f7c8c7104d1f3646387cc8f0723143c147b3918a1fba369c8b50da51e7e45786d28c4f227c313479d913a189a065c7b30195013e3cf804e8f2f1e7402747958f2e013a3c3c795009d002e3c3800a8f131e2400547858f0a002a8a0c34d0ca21bdc1ef808704ba06f42d24fc7864a1a0c3a2813f042e3f1a40dc81b104a238c81b50558ce6164c82a486591b62334432850ca10f1d1484342f18e920bc217cc74905f10bde3a482f69f031d0c7c0450b8e8e142a283c7470a0d14263a385088a1b1d1c28645a38b22168a2d2c5910b4944962cc9124a1f71d3487d50f98b2e43e2890c4572241447632f911ca193010486450cf843a433a3bfc74d0efd429e3a590a68ef31d343bc513f8d2e) (ReplayFast.packedGroup 6 0x28220d0c79903414e762e586a49f6b165c7da539b9156075483a5077a0ee0544320904ca733176c39651bfa10a28348708a17237e19d43b79355272f192490251bfa10a283438687070e1e284450a91bf141142169cb86c90e0a1c34383870f142228545048597210a285c99d88c921161bf447488eb0ea23ed489a8485209a282c09e8508a10b23a447587510df244d484253978cea1dbc46f88db11c2224c3c587912676285c9cb8a150df20c5c3b28faf0c8a19a45078a05088a159c35284cf0b96173439b871514214e5e33a876f11b61e2c99d8a17062e0bf450c87070cea1dbc46e8881272e176c7d78a0ea72f1c1c8708a0d26aa43ba9c1c88121dd4c96503848527053fae2cb8feaa37f1be450b86fb141e193c36d871509de4e5c26384c302324c947bd8f47237e3d929cbc5390a8615045058a1920c2281a9cad05714154e4e1a385a0a72317d4879538b8c9e195c50789e903a24e2a9c7c8dd11021cb29c6cf7921594e2e32b89e90c9e283c3819384a7130f0c82553878e0607449c2c31d058d4e0e0a892e0a7030f24214537fa686168a9bec53922a54dee8708a16a6f31c9416a5377a6861cb29bac72d236216d2870c70121c14dce44088a6a4d317c434386b2a1c34384509865d24d1478e0d284f10b1943868708a1522fe28149aa864b063e3ebc7d38a0f0a4e176c505834d09020ed48f1536f8e56124a9b4c8970fed4d9e9629036a3474a4c50c50e1a2fe28149b2852714161d1c24083b526d21d948708347069a283c2d48fb70a0e284c2f988690c9628442c98673112a0c5c5018215234543869b4876522fe2814870865923470c8c4f450e1a6ca149c505917f140a468c50983b509024d54283914510d2133c441871926aa44b439b90e1141d468e8bf8a0526ca149c50583b509024d549b79367141e141c8a2886910d6133c41a88e107b210e450387190e6e17cc50890ad1432151e2a3901a835306a48d1536789024d542d085cb0b9a284438a93670e6d4dbe1da848126dd4da68bf8a0526ca149c50583b509024d5432286630cba283c509834d26d21c5450885cd23c7478c2835371910621a29b4d17f140a4da49b2536f90fa422c283536d87be4dae41b8884a6d3198c507834d0a4e282c240935524624d9e26791449f570d741d38faaa6cb0c7c7d353638a7a1e029b0c367227a237c41f8410a6bf21ac469875ea6bb1a543bd535b90ea159a9acc74d0e3e1ba29aad3550dee283a9aac6f5142e198c9aa53578cea192c22286a4a6ab1bd49358a16a6a719a49355351842a27a2998c6750e0e176c9989036a69f0744156c25704ba0ab404c534d91be220c2d181bd058d4cf699e88dea69714e4261534983a2199c12b487b90f6229296fd2df11b94d1e2ed85a326861cba9a2c5db0b414d0e43d88baa503220c94053419ef240da99fc30d0ebd4cf644986a6a67719249975339820e0b5299bc71905a94cd67d4876ea66740f43b7522d8cce48b292cc75124b14cc681e86a4a65f1bd480a532d82da3382883c603220e0192995c4790bea0e02994c0b9032d4c9e1df869926191ec641687b0a64b04c408253238d260a2a201c6290c6e0ff21fdc4030c5e0fea1fbc3f707d2190a990c10305b620343de531f826e041298ec287261907662d981d8a6371efc08447c98046030c3c34431905a1f22215c42b08614c662b28f64a62f0164280531587de11ea989c5d31ecd4c46314863707fd4c3e27184d115b54c363369262a61704ec28053098d463db2820c64920814c1e1c68798a60b1c7c3be53038e461a4c0f585c2a60318bc3208256a5ff19ac3b452fd83f6009c01a81210f354bee251810aa5f310741c052f7893e13ea97ac0f302094bce2d38358a5e3106425f837aa5df01d404c52ed8f661f9a975c33b200217cc1ac52e980ce029404887a9a1be1ea2968c6670c86091c2d552b582064ad408540a780ce029a3e7d2d10f550516075814502161f0c3e747719ef211dc3b852e78dbe0b5a972d03725c73e6c17852e1879215542915041a082405296fc8810e5d4b7638584db09494b6e3089036a5b31b2c17852d781d6042296ac06d01494b4e1ca838f1df14b463e18108a59f1c8c2e452cd872a37726d1cdcf1b4616cc6f245ef8f2e209c2f752cb890e131a964c21704ed40061cd9000a58f087c32152c591022372961c1af037d4b0612681d2a57f0d7c2554fb58ea23ed295ed02d0ebd4aee23f8496a5731a440f485c8a56f040c95ac7b70f814ace066809ea5631a0c81b5245a48a124a957c43718114a66268929921054ab60fe879aa5570c5c17f52a98dda1d62953c30f254b1bd48c552a38ca2496a950c3b507bd4a7e3838772a53b1c64918529b83d60b6294cc56b108621c294bc08707f94a565d2843717254a4e38f877aa5230c1c3ac528f86361d92946c66b0ec9478626791e0a5171c6439d5289837a0d1c2d7528780b20412942c66b25070c843b248cd8d062332940c1bd0b4549fe348872106f2170293ec7730c3e1b2c17c527b8c9e405293cc6830ee949de189832ea4eb421c5d252738dea1d62938c7010ec948862e585a285fb0c5c91082fd0ec949be38f8fd0a4db1c24459526b8e0249a618f8764a4cf0c3474d5265843a0a3a931c21d0c85498621a83fc95831954560525f8c9e195c57b525d8902))) (q (q (ReplayFast.packedGroup 6 0x38fe381922c92cf0e844b34045806a011471f4e478f2e20347f44e3d8c5218c41474d3f8cce3eda260c31305fd011601c8e57008a394437e87031362396c69f83a10736398c2608e549a7f1c0c37e80371c9600e472b84bd1caa259c73184c18982391c24882c31c7926c609a84b7133b0e7c27f49678412426a260c72b0b3e26c225ec33b06b1011601b8e4b0072395c69f8045026a12dc1cf84ff007a0b3c39c85bd226d011e1e4842e808b0114722817b1cc1011601c8e571a7e34f402284bd09821ba2022ce5b25e2064401b8e4b0072395c0218045008e259c4ce85bd1cc6394439582df10124a2e3f0819e933b00dc72580391cae34fc69e803d059e1ba489b8343073a43c41c149679cb6259c26a928b13394cd62de85bf0e6d4bc601b8e4b0072395c69f8d3d0aca3964730839d08324bc425f8381068616fc374532581ae3f7296ec48325b94a3e39182d4a4f716bc1068fb6a4b31bbc9a2522f8e261dea819c0dd01be0cc27bac4e30e0e4cd42b548e98d5e1ab432144f3807a00ec0c744898912284c279903314323dd4504870f2746285c27988e911d647ec83c8a0aa1df0f0c292851ea0f305448268641045608b445e50338d123dba7bad033141a12245098f75140e13cc83c845f0d1623a432f83bf224244748808429041e03448f18fe2a0f341e48198a0d0912284c7ba8a0708be4e8c27981ab0a6a162a83cd3251eeb3dd450c907914221c349d18a1721de47ec50550efa746285c7ba8a1920f2284438690ef20662834279935522a6281432a901523db4e3446450ef88fa12148f65079a06628347ba8a192746285c2448a1320f21214505906520c22814322864f08d249a450750798e42165c3a886e91eea28649d18a170e06283c327906120ee282a819cf7514324e8c50b848914261d448198a150e2e1bf483c88c921163de48568a110b2e1a1c85d85f50b821ba4503837121924e5283cd35524f64cbc50786450bf641e2819cf7514324e8c50b848914264d5438390330f16488c502865f21de172c917938311b948be7ba8a1920661e2c38393a3142e4d548f450efa0661e2c83cd355265e49ec32b8a0f245e27a2819c70726aa22ec46d876f215a1a045088a0724fe172c8774f7589e6122450986890e3a41e235ec72124b113ce2448a130d7a28247ba8a1909e62854819938b142e1974947538ba78a236c3c5938b265d4f1635e8a091eea28642798a15206623a447590ad14221c841899258a0671c1c3808703142e283c32791fb14161534503932f0d0240ca279c75111d623a435e8a090dfa1c5c89a86fd062648f418184f325ea0b229e1c6870bea1aca9e0d159265d488635d81bd24414efe27190b8a4e30c6c93846bd8912284c35e851714314eee45c87308d7b1af4387876f11b61e2c9dd8307277e49cc50b53bf862e4eee2448a132776285c9dec65d24e14eee9aa93b91f0e282a9dcc70f09063e2a9dbc53f14164ed68708a1727671c3c8fd53b18cae4ebe8eb876ea75b120c9d546bd8d7a28642af8f9d140e19f450846bd8d02281c2aa8a0b26aa19c435e84831f16285c9d1c489237f284c8d1c65d24d51af638791a28d771af431486ba9f6b197c23486b2916b164c45a4f758912284c28bc689252512267da91bf14161b842448a1911d223ac28b87810c72054482645178a1e145c7ba904ca37f3ed423e848914324d549d18a07237e19249d5d0152753401c8a453a39f6a1b84244935d1431218e43191488c5b18b48ad51b58e16136c848d01520f7469c3964fb5a752285c324907b14123ed4505831309064d5480a88c92116424428450f79166219c7be507b891228642ae848920f628627dacfb50e0a122450c93a314121c44508868f0ef53ed69d190f7236a3ed29d4c48905fa28629d3c6f922e146d650684891432154c503843f141246d47dc520da6e61a928dac489143246d48dfc2fd142d46d6439878b26aa405a7dad0f7141a122450c869d1f6a28548da8a07087e46fa8dac71324193ed68da8a0707923ed28dad0f7141a4e8c50484db091228649aa91af23e228428d7c6770b26174c8da50f78912286429e93a7235e43da9d3c6710ce61e0438d8a10a35f4e8c5048489143214f48d78a070d2a3dfa8d7c53d1efe438450b864926aa1a3c50885930ba646bc80a53a590a623228d7d1af11a14e8e2448a190a9e1c740a885230c6e1e029cdc8d111261a92906c69520f146fe8df920588e23d6a8dfc48914324d541e1851b0a52285c324901511a61e442b384e321ef490c50a5085891612340a8904d045608b40104fb582a2148a244d085141a438450b864926aa40548df9085141a19d446888c9111a3de48248a091f6a1b842448a110e1a4e6c2e585d321ee2852244c675210a28348708a1711923de48248a091f6a1b8447588e9091248144688541112619241bc927f0b961a9421a91f925720f1a7dac67511923de48248a09237e48347da8a10a41b19d44648f7920922824468888d237e1d44386939b0ba6173450a8a0f0e2e48329d0c3790e42130a902d085141a438450b8649140e48149d0906114154e868708a1726aa23a4475848509161234504913d11b61e2c3ab830702a600849cfc22b1f210b5e0f482d6a3db47b45055205a10a28348708a170c9246fc5039355240a42b489e8a111f6a) (ReplayFast.packedGroup 6 0x42d6349930303d6172c85a54e1843a198432154df89664c0ca6ec3a106f53fb633083c91fd94df6242937c902f1b543bd42f98e8a1a0c10b8325112a205c43482f90da21432a6dd2c51c9553663ff88d4a9af475c81b50e788da439a995c1ab0661441e30091068aef15dc995544582425112990c127264146be38891aea5a3165496851358ea244d2463c3b5118d52e609794b8a41f1bd490750e381d6438aa6ac11f283552063839480a8bf03aca2f426980da09a2a31c11f28c54ca60959328a6c31a049b05145890245128d5c6f7235522de10288b6a95f00bca575429824e50a2a16c0bd28590f5e1c983d6a5f7048c97d4093817a024aa09c0d128254ba605b92e883b307dc0ec51e38a8a478a0d4c54903514bae1d392eaa9470e9427f51ef8e3647baa1dc3ab29454b0e09d943a85070f2414141f183e24b0a92cc64724b122d633e88b4a4d3196c93452b98e464ae2053c0b7014d4b0610592c095831924560525f8c92497a8b3c53b22cd22ae38688aa91430474450489f8e1a227a501c489140550ae039942aa9a704dc97a541781a2505a022c033008912f61cd84bca7d703349f554d1874a4f2290cc7032431474e1cd91d29fff0e6c7ff4ff3805e3fcaa67c69901620a4a3bcc7130ef10d4e2fe8352a99b51442e054cb9f0a40daa64c5fb298f1bec87951ef8aba47baa62c3ad0a05530e1d586b1041e183aa60c39501921e1aa5fc0d9013d52f61d484fea9770e7420c8380a9731cac16f54b78e42171aa5ac03502461e620e0c1f70b3e06bc0e0407f81a202cca0b807ea9671a6421654b1825e1e62a57cff30e060d4aa56c6610d6d521606b9484a95718e43208432a95303641f792eea6571064258932b0a01529e314863904ad529619e83549f4b083c7d240818106020432154a38d62409aa32c0d928c95286210949f81a611caa4ec68b077e197c321549b8caa0ed41ec54998e3a43eaa4bc3b107b1131637c917e895f131438b84af09850df61ce837c8f9f4b5407587cea62f1e9c3df80a5000a0422148c05d262d0a261488639051152562c98673112d524e2f99302a9231c047d3548f8a96157461c4e558cc63952a46c29f065951f6a3e83f8a917234444185a4a91312142a7851aa90f0354a42c0751fb9520e38884d5235d520637693aea8ff088c042547d8cda3f741fd547b8d0e1702a3ccf79227951de1b385cf1189431e2a890c6a8eb155c3be54738f36217c275547181f21ba2a37c067016e0242a24c337289151b60d781d6a8d700a41c7879aa7c34f840485469873e0192a16c06d2859517e01180c7023e00d4a2f546780720682a32c3ed0131351e06c8d46a8c7055c0cc5461a60e1eac96a545f8f3651763e28108a5e70074979545b8f9e503a211c13b08455166288853086b30e9c1ac545787e60262a2ac0d501313ff60818ffd032d514e06a8fdca8a30cec1cd8354a89f0fb4239544d874a13eaa25c069012151261c48368a1c7047c871810aa88f0484101944582120b7ca21c80d0f8d510603380b7014950fe2fd865b0d6950f603980cd013150ee1d485830a0150e60799418a60f00e4983400f801e004c032400d801a00440325435a86a04127b8cf71020950de19e8356a86b1bf47b8543380ee01e432152f3874e4bcaa18c271014550be3f08196a85b102c052426984d2028a1ebc3370b660daa049c06707ae024aa15c0cd1fb9108e01580d500c9105e20b84230c854bfe3768756a2bb15648ae432386464bfa880c65b22010a0e2aa851a84fb09f41418642a8530394081542780b2018423c865f08e5509600f837503d9508e02f80610b7a1832a10c1f505b5507e3cb941d901a0b6a956c027024600d41cc92aca83707ec16d54198272041279ac05d1e694a2e062928aa82f01f413e80b2a82b0e6c21291d29f4b037c7d2541384fe07b400b80b2a82300a41c8879aa81f01b40514d299a52059c0ad8d22a81b128c6b0540b80f6413aa04cd710aca35ba431c48110c5501e2b28db6a80b02e469c52838cd61b649415403823a038c08450db8dbe0b6486d811522654c6e00481be9ad74c6c0cb4d299ad6056469453f58f361cac9fa54018272140a9ffc10505914ff69fc82c8a7f71b7c9fcc2d527ef04c40788104a7eb202c16e4d4787de02626a0cd4702ca056c6a04d479a8e055c6b553f387e60d6a9f8d3e91a52058c6a353e982ca4fa29f7c01100a202629f6cddd0aca37929f5c07301654fa60b38d1ea7cf35342b28d4aa7ab4e0c6fc53318c8e4cc29c1c5950b2e4e0c9ea93e58ba6176c53f53e3816e1e6a9f0c7a303314c6e98d87dca7bf4f7c66c85db19c14f7e2e785d319b54f7600a8098a7b7047c08553d9807200d46ad53d79bf237a43958dbca7ab16542cb93d39512173c54053d1815610ba9e7c2f70c4a14328bbc651069a45da9e6c13f2797120c28453c98b2a16641ac4827904e1e5a9e3cde91bbe15946c953c587d64e8e1d18356a72b1b7c86d5137805a44da9c5c6df05a94e0e2ca8597268b2a0c54885cd15154c561d180d907da11ea978c0d926294a2e3cc928a9bc703642394dd3829e052c8274d5f9ba6378c2518d5ea45b0a8435a513781e601d4827509b8b2a165c030805f0c11398e1dc850a9cb7148465a4e5781be11e272ac6ff0ed5394634a855f1efd392e33a8707206d)) (q (ReplayFast.packedGroup 6 0x131aa76c21d29d9586e22e8428ac33522431b9092ac2f125c42787fcac2b1c743744b47968e321aaf6c3c90aaa147a61ccc39190e57b464256138a6e3e82b07c74f090a1c94b075611805e00b4166560f8e021ba2b05c6872c15583682c8fbe839f073c0e481ecac1717c4a668fb6ac1302c4144560785760ae43c187e7037d238e23e86d108fe0bc463c90c30e4a238c374906f0b2e32c2b02c4d51ec1580e1a6953cac033a147b084911e8957fe10e866105425422afeceb702ae3a123b5c5290ed51886459905b0c412d8e34584570d6d2d865b185db16c157ee38388c91ef241bc81b8c870d062d1ea798b46abf33de472555f78e4643e2afac20503d9535e33a864929ad4d069a088c8abe729ec9018a72abdb1c2433e95ecabe31d3c3468fe6abdf3e148a455ed8b9e16daaf5c18d031201ec05955e98a623cdaaf3cf251e36124473c54e18d1a5382a62c3a50a05044e08994c4a01f1d3434b8fe68aa7154c80755e58e3e51d2af1ced11d0a058c71b55e18aba1df2aefc70122e1424e2a79092abbb155c7bf55db89aa1c2c84e548f98f2415ca4755d990ae135499cd339094d523e2af948eabaf0d7c1b384b319c9575609e925caba7115c1df83fcaba30e8c1ae55cf97a2480c5e452b781c6047495b55c389aa570a57fcaf70b9e2bfaae6ce5118b518b621f862d20ad572e34785c0a4c719ac9419262ab930e941ae4c25984a525aae2c71d0d2e5712ae3c4e30de2553c2ed917511061b24460872c85cf0b9c44a55c58aba1e028bac6f1069a45d4aa751ab890246aaa99c47f2a65570e1b384a4ab8311fc91c55bf88d2197c29295bd87860ffa3c4c78903ad56ee2c9867d077222529b7d0b3069a4dbaadcc5f1260549b62c9926cab6f13547fb95b5ab36124a394c84b0dea1d0c2c890b3069a22cc3948492a26b1c9489a55b3a8660272a9ec8c92116548c24088cf1096234441a953d2541491e32d9246ab63401c9015537aa6e0bdaad7c5252a8956b65af81eb1995547e2a4951eab571a442e055a98dea1d0c23f953aab4f188c36782f0ab4b172c39f55a3886a161aad0d3f7266d567e7f982ca869f167c1a7559d869a525aacdc5cb068e3edaa8fc4552a3d566638a85c0ab2f23243ac5595876222528d2c6550d0a4692ac9c6851129564609f8e62ab1f1cb42479258aaab11dc8458481027e5552ac6c157092d562e2e59302ab1300fc02085c88fe7075c3f987c4aa5b19cca9655878ba63fdaac2c8cf0eb142a609e90a8ab0705441fa5581836a07b2abfc6730ba61c242db557d86324652223c447017e1aac30e83dcaaf700a401183e0a7c301a405f815927c155e63328fb6a56f4adc08455779c7e2f52abac0250052126aab9c5d30e121cbaab8c6770d4d53fe388859307720d9ca7f879caa77164ca9d5559827e335409e95588f131fd43c4556f879214ec28f556d8872525aab5c3c9117d1a7e1a686f70b220ed43258883106a2254859869f07b155a637e82c6aacf1c0c1a955658ca61682ab1c7090b695586a9a8a9aa6d74dac950555f911a07542db555d8b2619f444a48b7916e0b12aadc4850dd1556629f90eea10315148405557827a0bda7fbc6f11fed5556286862505e954563789514a46f11fc91b55538cee550aaa8c6990792190aaa7c34d24b1553603a8154aa9707ac1695549827e548a9e7d08b08ee4f3a7fbc70b1fed551e29f83ccaa8b14fc87783cd0ec1208641087c6aa8710e435255418cee176c323834d087221ee92c887b0d4954fe9fb8188aa7b057424d553b8e2222ca914c803112609cc35381d5245154e60ea82d2aa67135424b552b876a54ca1aac3bf2a550cfe19f835487ab0f5435552398e1648e21aad2191c7e0e9c1aa55378d9e22527f2c65f1fc954d60468659047d026e06b809aaa674084a9155318cb22252a97c3b90a191e4e33b8792aa5b174c353552b88aa10ba2d5c7030b5554a668a952799fe173c6854f6f8bb6343a1fad04d0c723dba1f3c3e707ea190aa92c8930d55548e2409520a68f191c9a35521876a1432156d43301310976156807504b9547e1df88beaa3b035c04f551b8c5218dc1fc433d867a0d6aa8cc34707f1545e33c86a69f471c542e145ab8cca3edc7d185aa8b5b50cc992439b809e2114226433b8b5616b41cd833b0cca0d52a8ac70b09aa1cc2a89c04106ee00828e3c4ff133a471aa88d0210a194c8e0f59322a5371c8c94d550f8ba633eaa86c08300ea0ffaa85c25b287a0a22a84c25b287a4992a83c03d2a0b00ec0c6527ba4f618347db550389fe04d41685069a0d207b27c7c747090222c22d7d0690b563e3c2d754838de2520aa80c53f20f153fe42d84aaa9fb1524a7dc0b103153e8e0e48fa2a9f322342dc508f8cbe1a2c1df9121085250ac25e83fc917f1a648474627876a189c44a90c310d222fa8ded049090646f446d54f79c4a3ab499ec07501394a062ed86ef0c8e4cf4725829511be4a0412b53ffa7fe03cc16453ff858e074c02f93fea9eb0abc33086b8a3fb087c8fe54f383d653c639182d2a9df02ac21554ed8d1a0a8433086b504ae172c0de94e6a9d708940f281baa9d30a5435d54e78c9e1bcc2d1503b8a3a147c24683cf00410f3624583cd0a3511ae1e1903a88cb11ac23254e58d1614ec21754e38cc2088412b533d8cea191c72585db2679) (q (ReplayFast.packedGroup 6 0xcac99383f729a61584143818e8fa72bbc557814b063e1c0416493f705a2075416a872301fa429c4298a73027e2b8433a8ce5190a321c9c3957f15a6222481583090c9a1f4c453816b032258ca570c8531912338433d8ce494e72b845394aaf82960c7c38082c927ee0b5438f80fd214e0b1c42984810de2323c6768aaf09aa2d525ddc457211d2bbe0a587250e020c7c9fe48e386120854326953690a72bbc5dd87071972238c2ed864702961bc4380831f05920b1c9fb81bd0b4621f444193fd05a2214c460872303aa3fdc82a8c8697772bbc47185db0c8e052c3788701063e0b2416393f7037a168c43e8853155f0b54168871f0e4606d41028aaf03d92d862cb86051bf1238e4718aef17762b8465c95e519be321438584d508fe48045e4814b06421a743788701059203f424b8847109e3de44618e4b19b21cb419287232a962d8265ccbbb02964a0cb0788e299671c8cad54caf88fe56da646c88110961bc424e959b0e5931e614a83329777052c380831f05920b1c9fb8ae1168d2d5624b884911112b860a58a7d863e3eba471c14b1fa6238a532c3251c95238e471814b0e020c7c16482c727ee2d1a471c8e324722eea471d38715c22bbc326821514ca0c2453e8cb90cea052c33186ff0e961bc418f8ff501fa4fdc63c8b55064a0a6c72588e319e531e6577869d191a4a6c16a82d10e4a075463c961f23623fda53ecaef0d3a1c7c3bd8f9d0ce21a54af08a7c95df32bc6598aef0296468c9de4aef95de3f4c0a54c1b827a148a577c14b2b2629dc57783090e020c7c16381bd0f1a306c3b5c6690ed5564e8d1814aa9d302341a68653110620d43fd90b307c254d42e5843529d13d061a68f40ab1f1a1c39191da9967052c8d18cb2995f052c18f8caea12b0a9c84a54fb864a4ac266dc4d508fe1bc4425888119b61262972c1571d053e361928683042e4b9266dd59b1fed32be0a58cdb195e53ec7c68bc8a9f7052c37f90a7277b48e45e64cdb829632bca7d85292b1e4ef466d558f82961bfc8538c1b02961bfc8538a770b2a1bc49c38ff52c1e0b1c57780fd191206f4184821508fe1354b0b8f96a9f739545b38cda995f32cc65792518dfe429a804c82b10153366642958719b13ace10a889499e7237c46e889310961a9cacd849a99cb120437884d524a2412265bc5db0b221c1c3a286f111be237444188812b1e22ca658c0b10d3222fc320828e991b172c2e993031961311e328925b216606f42e594a70d692f4646e90ac96cf19743b44b479fe60b42557c1d503d655fc6734a7d996632c46238c7906ce174c23f84d5118929d62e584350d75288e2f886b4912f1a141d888969347064419949a18772564a22cc55529f50f5e058818c82970f5c53a8cf30e0e268c4d0872724722f44511832516ce40bc27c8c8d08fe135453e814b18b244f4aeb900911b9052e1e485550d3202c445f814b1d2610cc72e84590a6d29f623f8a7b196e14c409f85091d663d7c435818111c24a6c8568ce494470f5c393902f09f2323426a8f3293eb18e412d43d7a4722d1c53e89f514462abc26a847f0e0e1bc446888cf11922234425885711023de424984972a2a3fdc89e83470726049c2e5820305b6201441487bf280612a419b83d706d655fc5798bcd248e2f224facb4714fa1bc4b2096312c6a27d49c395f2ac83135423f87070de2233c4258857110254547fb8203092e049c16d88050f7e500c25355fb8cb63eda557d2a7155d2d1e8178a7d0de22ebc52b830d0eb223247bc95fb064a42b45a34459873a1164032548d863a52320a5c3cd0a3e146c0a7814b0dc20084b1fc1e505a558ee340876eabb7233c4258496a5b74b6c80a55cf81ce4c8291cd20127be0c4c91391f30daa1c8c9cf82ff27fe18c4164906927ee0b42557d5cf270e2aba1a8c35106892bce2e788aa94fb29d4378923917a648045798a7d254e233c425902f191e11fc26a849701fa0c4c9ef86d5059148e653a86f1205e323c23f84d514fa0c343ac88cf1096215c44084972a2a3fdc08080ff04060b6c40287bf021248e2aecc2032641523e33d85b8a42b416c3c592150a154f7e900831305aa0b4c9fb88b694eb29d431ac71f062618d291ad1db10cd45a68b49056a2c7458c3ac4a758e3e48d42a98a7521f658a4b1d95da9873085c17b4a758e3e48d4378962914ea2ebc23f870b21f6523caec88ce94eb1c7c378851714ea0c343ac82d527ee3e7438f82d303aa233c44088d1111a154c93781cf18724f7c7fb41cf8e06073c165563d83fe391a53ac71f0aa629dc5238a57290629d4b1dc68f2bb948d691a8cb717a229ec09f871f21f614c439382d52c5213e464684d51d6639440c091f12bb558e609f925cac6f084485a52358de21c7c87d948f05aa58a4169810703aa48d2a47d0152c6e19245e65235919e232484592350d1e47c48ed948ea46b233c42b88d1111a48d4b0f5637a02a1d64324830d14ed58d61868758a9130f0ca4451db8e16135423f8857110212948ed8ff6ac67174c81ad0350d4d58c618592a4ac5f087414f9322ac5b401c92e562b919e480ab14c71f1f79589e3238894ac4b039499055db99d63164646948319c948d691a957f2bb6321a91acce119121c2491a5413840e504ab11c207056d588692f9014ac3f32ccabf8cb0ac3b1c94242811b0aa2) (ReplayFast.packedGroup 6 0x10d42fd86bb055e2acc32b932e92871e3c5f2902f17621c3c8458f79227a1dbc5d1861d0d06226c58e956b177d250643891eb1ef21bb4379876f17c22f543388683287e0a9c58e478f97c61e3c5f086ed09a62f2c8178bb109b6394428b8ba317be24fe21f86490ace232c80a478f8e26134c5e58743205e2ec47ed924321f61dec58e94750abe2f7c3388bbf174610fc32484830772415c9d5886910d61b0441f889311b21e72269c4d317ca135e2a5930489a740bc5d8870f09a647ec5df44d3944e5b445c891bb119e23247bc81ab128240bc5d8913d17460f2442b88d11126195429f847f0e1e158c4a1893f2ade2c7405888bf0f1e539421a857d06be40045ef86750d4a1aac100818d020e4fdc25496bd09a6135c945556fa376233c42588d10ff6220c8178bb12ade2f541a690b3241e172c26784d50e7e2f82ab7d38715660c3c109953529df0a548184945839e0b4a4a0d02f176244f45d1853f12822514ab78283079a1d8437081dd223253bc22d858aa9df0dfc032846129dd5b4e05888bf0f1e116c1bf56d18a7e14947b456cf8a7e454ab66c78b24055b2e383876ead9314c41fc56c78e0e583200dc01700360552b62cff7258a4122b61c06701455b061289484a8e31ba4a38851302a91d8e37c8762ad7f3c0473984911df55af67638ecf092239c23fcc08d0cb21fe2908c22724215aeea739549a1d6480a851c4db0ace428c3964cd990d65522146c68d043a0a8466c828cad47197cb5156b9876a22525b0c59516c158d637a9634a4b71bdc92d434f87260d3a7f3c74f1fcd55463a795509fcb1d3c7f254e588be5392a5cc203297109a605d8268a653056c9944c89863a3222b5bc70f2c2d4a8e37b92a2a91f1c34a4755d38cbe574a931c74b24c542ce37b90b2aad71554ab5534d8dde4d32b5ac5cb0b9e170468956b38b96173c2e08d0cad632d445bb836716815abeaf580d103195ab6328968c9f9714f429396ad0ec63f2c36a863726c55ab629e86290c5e146e9b186e10a355aae38d8fd0ad53155c3bf56a78efa3dfc36a86290ec94d4610b9350ab971c6cae556a58a7e0f0c33485291f955a8e23486b88c47219c43688b32186188c17b56a188ae10a2b3fc0612cfd5a7e14a9534a2ff1c048bf4447818a111ab4ec5970d0e1adca1982af26495a6e82d889aad33244c0d053658e024d92b4bc039006a12a2b4ac84b110232bab49c48108fe320ab3cd679240552262949488ad23176cb3d568f842a53a29a4c2af063a48640e89349294e097c111946529e95a361a69684ad170d3446888352d094d0e2e78aaf268644c2b3cc5cf2cf15a2629c848507923e849d0857d23f15a1e058878e8ed30c7c3b44c2587623092b42c437292d5a0e67d8e3f16055a06449967aa6e7191c2ed939926e659eab3fc05908e9483633985d3241959f64398566acf719dc21f86a4acf3469c8985677868e172c8c0520da41a44c2b3ad01522e6192461755b5ab6a44c295ac0e3256959ce10b82f08f27192c3c956418e425902916c6610d1a48b2b38c68b085959be29b95ecacdb10fc355566b8cea1a92b34c0bf21412bbe3408aeeaccf10d42b356658e9e165c3498fe6a7271adc1fc85cb272531265ab92651891494e3459252acc7110c20856618b9652b2acac6552b29597e2c886512cb1597634394f4ab6719c4ad9565b879214ec29156598e921a0c10b889490c3156c9d047ed90c21fb2944d2891f2d595e3a482150c9a22529ccc6ef273159561ba8760aca7031485056518d023dd2b27c45f0a92162a8c9d193206d57beaf79616aa130874a84526581620a7c34c9264ac9b136c2b354fd835653f2b25c31d15d159261539030abe711a4af956478ba622d2b22c4452661548609f9520ac8714fcad5564186f2133287ec68b0cbe43f2b19c43f0acd587e0d5858aac2f1a0481b55d78d06575aad5c5252b5557ce32f9094a97b1624a5e858aabc3090c1278642abaf1a045a0532b853e4caaadbc4690d75171634385c4a3c715148f1858d09da4342ad5c4690b15568e153932aa4971504925559b8e5a1a9426795a2ab270d7c2545537aa9e176c7fb8c0eaa67174c44f55318e0632baa7cc0fd218132be3788caea77b0a6ca9a52158f1648541758758a6ef19a42948768a68312043094fc3863e1c049358fc31f4d4c9e3f481bea623084c14d823c9f973f2c3b152db8d0e1c842f885c0a32f40b49014a2390220bc2429c6871445184e42986130c324d0480a487b8bb621ea863c68723b543063789532880318a4200508f8d2e4302200d31108020e8c23c4ff580b20ada644c29f1911306e1d78c1a9f971b6c28d4cf3886a0f820cec65d0dfe582a0cdc19b00920672672d4f910b133868b98cdfa05a44f266cd43d04b1288e32d8a229973085c44b4c89843a4d22643c5db26ee49625d7c3c30a52431a577c3b12a612abe378919690a71d0c45888b311b6233c96d42878aae41e20a5d23915de2abc1438baf10a60a1c0a58701063e429c1648bcd01fa19d46724c858e0e425a557caef155d2f263418b55913a2b867c2904895a719d48244a738ca61e723e9c2af22391886040815486471d1c3b788dd0c42236a143c14b063e1c0416493f7058e2bbc42985050e960b5416886df0e3e1c8c10281b503da1f4c2ce8ff30646087414f852f1f96))))) (q (q (q (ReplayFast.packedGroup 6 0xb5428b81d5135a26ac154932f11a2233c401888d110216e42db8731071a176409582db10161e6c05c80c504e90aa692f831d06560aa40f681b527ee0b123aac51719e919be2ac84e313661c0c37586490cf233fc99788d111a6224c3c8856b032219bc355843f2b9919be14a829b06560c7457a407189c626cc37580710cde33fc3aa84d28cdf138c4d987030cde1d5638186eb0daa43ec90092092c4119be28b8bd680e3138c4d987030dd601c43378cff0eaa2ef4b548bd68eab1c0c36a831321f60bfc0a88cbc8cdf26a44d384d3050e32ea038c4e313661bac8c4887322b6031c240866f119e2324425908b092e4974092815700e119be240927324821d54433884b092e059409281970622207c3f24143a34e46ea038c481119e2324425908b092e49747be80e5020601c40a187b48ab31c0c2ac814b0cde30445b48b710daa1c0c8a88b3b0a2e1df45b5854329062d22608d26f0cde15640a589b30e061bac36a8cfb05a60754b248b6f1a012f462928fb28cdf2f443378c11244e134a608c70314fe26cc36a963505aa041c62d466f97a215640a5866f0e0e26cc38186eb0daa0b4c81781d516de5924649847f09aa44f499c88dc8cdf2f444d9855902961c0c37586d50cde0b4c0ea8b6f2c923172337c55902962f442a4951f0dd61c0c4d98bd10ab2052c7de900f0cde087460889b30e061bac36a80b12d0e53941af962111a22234a9c948e982330448dd88bf2d0e234422f835f111a54cc65e466f8dd61c0c4d98fbd201e1a6436c86d70c861c0c3808c492ad649943374c49989222fc337c45f0cdd403e34c8641079202c4a67828f03aa0a9c5b78cbc9f7b1c1c8fd89b297a31c0c36d89b30ab2052c5b4870723f642b45ab88dd11b6215c3c591bb1656454c9be853b16922cec23f95c28ab31c0c2ac8bd116d22dc44d987030dd642b446d878b24822a849008f75963658d45074c61a05e2d225e8c55909c626cc38186eb18c21c2467f8bd1137226dc6809227054e2f747de88cf11a622043c891310e62172c2eb85d91eea04ac16d880b150e06543cd4fbdac6a2a1a7bac68d0ade10d435b865f1c7a308c21b80b118c529d62718333065a06441839273119e234c4408791226229d42b74bd18dd626cc2718cff0e121c0c7ba902f192611fc99c8bd09eeb26cc5d182a713660644195830723da49ca681c709236622aa630c9b30e0633ec5d181910dd61b5416a810718c205b4153832b2522316e46788572b82316a630c6eb0c9240544648f7915a6316e8178c908ab3138c4d987030dd61b546308b6922f2145c16a8cf5020e192480a88cf11a6215c3c895c10ace324421f855918b512d625a84f899ff1c2432485d3212131864d987030dd61b5428b82d303aa2dbc5b587030a2e1bac4d986d505a607545b789ab135a1c242718c6110e622ec2b5856722621cc409580c70bae1764a0f4c618dd61b643c591892376588465e900f183d2dbe324957f274a40524dad23520ad26ce38186fd0e02340c4d98d070daa43ec67f8f9d0ef633e434a8c612906532a4d9c7010e063ef45b786830dfa340c383943f0296138c4d989b50dd63dd43b788dd11c222043c891310e62159c101812b018e55be1cb941ea99740bc64b4fbd8e061c0436a94cb1f7a325aa65c7030dfa1c046818707287e052c271847f2672237485694f319f14ce636a8857267150fe38087030dfa340c26b923917b6341c36a82d305aa40bc0ea8107192e570442c8857100623746428cff20620a541538b6f0d060c94814519ba336570244ed4cb113946461dc9190a5bf152c3be51cf8e0e4b7c6425167819258f27d5c5d30b9a340a5f2cbc517b646ac5cb49438df6250a5f0c23507bd2f7e21b83b1239d250e3898942904f209c2f64bcb990a2efe2228fac97633efc9b892a297471bd4271870723e92e462148ab3873e0dfa513c7170e79250e2fd873889a71e3c5e584d312862e4451396a5177d289e3c78bcb144e1524a1f83b91745289e269878f1796250c5c8852b1ed1250e8178bb107a2250c5f09167177e0ed4a1f8a2717aa0d345598be5237a3d1c33886810cea40041ae833d1746586c5ef4ab389a61be43898fab1e8d289e1da943f09a61be41e8874b205e2ec42ca8663144e4a14559808d2ade490c5f2556fa37a56cc71c543f8f1e2f2c8178bb10a9615245f28ba323231a048de4943a05e2ec423f84d309aa1bc44a19167177e124c1a68bd50cc61bfc6579191117548161e49686a2cf134c3c78bcb2037149c9b24943a05e2ec4393878f1796134c4238f7912862efc29f85271f962f9489e8ba322ce1b8488c81ab2979250e423908b1f7d25062ab87788f1f134c8d18943174640bc5d88bdf0f1e2504438478f8f1e2f7c222902f1f722ec25f1c55f2035250e3c7902f1762250c5df9157211621c458e4943a05e2ec43c789430aae2f9489e88e10f222c7621b8fb892871e3c1d88437205e2ec420283d10ac6134c26891cf0ace2f5443a88710cc61bfc42588811ef232bc89e8be117ca1de490249419ef22b4c7288be48f1f2e449a984d397c6134c5e5902f176213445f1878f17ca40bc5d8870f12822f7c324909711b61e2c997494197c6134c5e5878f17ca40bc5d8870f1282159c21a8943117223249018bd5163a2f8437692410e5a2acc2e59576963b) (ReplayFast.packedGroup 6 0x310426891a11f72125cac680c701ca26b60928ffc924b01c437e87010dd61b543c091f10c5218dc3388c670b9a16843528347086a5b22407c0710902193c37593aa8b87193c65a8ccd189a4cbc21f867711a2234c44987910d4a173466391ef1f7231fa0f3c6d525be4d74038864f0dfa079c65a8c15189a5a2c99741e78daa4d7403886fd2b623efc82b8bfa83531bf407f8cd500e2480c91c8bef1192422c81781a91955077e34881e9085e10a4057921c83534f3454c40ff8dfa24944f089dd1a2e01c432781a919e24cbc469879103be41e407f8bee83bf15542a88c75102e32aa07fc0710c9e1bf449281a919e24cbc4688893106a345c36d80ff2d1a19dc21f8c330d560f0c14a85230daa0ccc0b982d481ff01c432786fd124a4cbc4648477119e215c4258d170e061b6c63a92e1027a2a6418680ff0b6217343028f6c81ff1bf463a8cf100e21bac36d8d11022632ac27c847f09a23c9424b8493063a0afc08080ff06920d2c7888b0d1dbe07ec10a82e105ee2014365944510520dac25441a98dfa24944f089dd1a2e01c432787030dd61b6c36a853f0356454ca808a99186659d45f7834d11a2233c1868883106a212c859956d0b96173463a8d1125c25a2434885c10b8632ac25e8375241e3c6c3b084cf063a079c0ef81a9056e0cca038c6fd0e0601c44d986eb101e341428b8cfd0c9239448178c5f192a11fc4d693ab197d26b637e870300e2203c68289258daa51d240bc43f1f71203e03886fd0e0626cc36a880f197e4f7c5ec881711a223244468f79205e0b4c64a81d5227a317c2aa83c9150619bc5b689392d0e33dc1af948e902f1bf403887030daa4f7c5ec89b32c6a2a0a407c0710dfa1c0c4d991fb0e1e40bc64a475591a2223438486d52a7216da2f4c179065501c64d98071102e1c1c3aa814b101e192499788cf110244c42e593030e0626cc40b880f0c924cbc4648f7915a617a4630480f8bd2205c38389b30eaa052c8fd80710e061bac36c880f0d0e24948dd9241135a2d5c5958aa108d63dd2492c6eb102e1c1c3aa814b09c6233c44087312262212c2dc88d30f2217a43818a75124a2d2610184e30ace0e5c1544a75902e1c1c3aa814b119e220489885cb260601c2407c70723f62dac65e880f119e2204ac59130901f46ecb109665183d17a640b86830eaa052c27189b30e0e01c42d886eb17461dbc8f588dd11b6159c440878b22621cc49978203072e04ac32485e905b6208c407475594ea1d544678857135a1c0c36a82d5205e041cae08b4894eb1d544648f79102e1c1c4dbc6830edd1d563aa89b323761c0c4db8abf254e28e24dbc7031366205c38391fb136e26e636d96ce936f2b8c9538a668eab26b440b870713661c0c37589b724021d54b1a91fb17791d565128a0f14ce1a0c1928755268126de91c89b3102e46ec4d687030db65b3c5c78a390cde2caa4d6c93900e1183e1d0820d0c1d235e4679014902f01c446b868f102d26ae1e18522934f0ff429b4113a4fe218408996409277548c80391ba92731b54aa548d78e0648e45ee87e50236326438584d508fe26cc5439635103f4ce446747e58daa0b523bec857095119be3418217064a0c3446b96348c2700e401b948e8b730094014849c80e301c42acc6d527bd01c6038855913661c0c2dc8cfb17aa1c1c3418325206e236c3c5963514fd16e603887030b722f74309814b09c626cc381893b12721c2437e86eb0daa0b4c16a81d50236340c27c85d90bae3c448f582a88c2701c438185b917ba15644d9867f0e0628940d5832f063a2ac432b830f290116e64d987030cde01c437585590daa0b4c2dc814b150e0c3416a93f703aa184c5b796351a0223443fd9031042e0a541578afd116e54d41949643184516e60ea82170cfe1c242c982610e86138c5b78d0114ea0a5410382af03da2bf40d6865724820c2c46888cf0ff6200c4468895110208fc11d82750b721cc403381fb0386103c05b87eb014919be2ac87090c2626cc38186eb0db60c9483788dd11b6215c440878b237658d4b1887e50296138c898932f24e633fc39882030c8a0c1c40f832d134e307c1578abe8c2701c42ac89b30e06184c6618cbb177a0c9483788db14ce1e2cb1a46138cde052c038855913661c0c37586130e121df48fd8bdc8efb1bac38189b30ab201c430989b30e061bac2ac877d00e22a1c18686d505aa041c16981d5042e19fc2c9848104c21d0c36c86d7035640bc199832f1932081c18e81ed15fa06e432b92a729fe189c4688c6318462234a4e957f1a011df6192877c8c27120467d8bd50e0e1a0c19286130eab1d5481b466f80e226cc38189ab135a19bc9278cfa8cdf1c248fd89b9136e19ba4d6c4e3136601c42ac87030dd61b546618cbb135a1c1c341832520de0b4c46f81d514ea200c14a9028935b32ec67f8cbc93572f749278bbc934f172c52490ff1501207e3418707206e23843c884e32ca2159c09580c705b62024a1747e58e1228e49be915314b214ec23f84d5094a0d9c524477d8e124d048378755a42a236a038c75500e2152c0a547558daa1df2337c70909c6467c8c48873117644c42ec85d7055315ac2b3812b018e507a038c66f00e2138c4d987030552145c904963515010aa60c885590e0601c433787550cfe1c2410b84e31366098437586d505a6)) (q (ReplayFast.packedGroup 6 0x185e21b8c24879f1bf43808c310e021bf4038834d01fe1bac36a82a7127240bc16a9031195244a40838cef08fe13449229082857f0ed42408651069a1d142c88bb11f7e46ac4348867110620d444a884b21660f7c1ec867b093607f41cb80c30252209a12cc7010dfa0964585821517da084c9138b8084b30c7407f87010dfa0afc5c082a10dae1b64a70868d0cc2096466984810c4a185c10880710dd6095c12d81bd010e0f3c61883e5295a172c28393710b450f3e1a6936b25450afe37e8701042e48045f642598e021bf436a87ed0dae1b6407f87010dfa085c5c08215161653841e782a12be2198434682110e062da415f828d04b202640f081eb00ba036430594ac96d31c0437e80ff0422085c5c0821516161b6433086d729c201c4af88c31069a0a8431286172602096c0de808726da496a2f4c2a1063a433c2f482d493b3041c0ea8ce50955205e29b8f588bdb0c4c7c340ff8dfa1c044ec86d501fe1fb20dfc4d1195106c629b828281ff1bf42f6870113b233bc0df80ff036201c43818817064a2e048178939195213e43028d0f09a217347b348178cea1bf4380877511c21e4479d85510aaa32a440b8c7293b301c490180ff036219d437e88c91ef242b43ba876f0e1e40bc64e86fd1272308c4ebc325169d06fe07f81b100e2191c0df86fd0e02334c99788c91ef22b4c492d02f18fd17b638081bf0dfa17b466980ff036219d4038902f18fe224638791970edd17b607f81b100e21bf42f68891124a17744dc8c1e8bbb191c1a685dd237524962f68071232e44f2448c0ff036217b437e870100e222444dc8c30912319d432387450b220d3421c83b12ada309441788371ef220ec45690ad08222364687835f09662e022f6c67500e21c0c37e87010db61b542f688df11b6220c3c588910a76454c9018c31069a42cc2e585cd1a1e1a442e084bd1e8d224603886fd0e02480c63945ed80e21bf438086eb0ede1b2438785ed18e631049be8bfb069a46ec467884b09262186267961c8bdb1bf438085ed2d1232a452f8939184619bc5a745eda15a1bf42a0d02f193906c637e81b10bda31b20d8c5410dfa06fc66687011a2a03fc03886db036117b62a085ed0dfa23247bc80ff215a34240df8ccd2d12328c3878bdd0edd17b637e8701046a34520d8c6810c9e1d142c896cf18562a441a683b1237623444648883106a56547bc92a32166525c1ef90ad036207f41cb85ed011a4c9c448454180e21bf43808d150c9e03fc99788c91ef21504636913d0bbf40bc65145418dfa33a407f876d0e023454038864f265e23247bc90ad02da06fc666854109f2328c26885551ec9150634883c90e061bf436d86d50a9a0de48fc93a1075247120dfc0ff0eda01c438186fd0db61b540df85410c9e177c67493b323f64184651870d18da21840b645df8a8201c490188d101fe1bf40df854100e2193c38186eb0db61b549d9916923f61c342ef8c571916338c430d27f06f21a448e283ad10c1177e4498883124a150407f81bf00e219d4327901100e2480c467884b0902141438086eb0daa0b544eb90410bbe276429893f71e263b4474285652b1a58924ecc7010a6205ec7b449d780e2193c28287010dd60a54351832d0666168416081910a623a1424890b8924b03fc2a08675231221cc038864f0d5615b414a89a28a831bf40df87011a2a01c428287030a82181468785cd0a623daa2a0c0ff0dfa06fc3808939170215042ac8bec8a83141419295e8837f2da407f87030dfa1c040df8d1524722fb42a086051a1e1c3403885cd0e021bf436a854905a6075482a8f3911120c9482d8b811f7e547c61845418dfa06fc3808b6924722fb44eb89d917ba03fc36a89390a822e0465483250e1e464c61883bf08aa152416a892505a506fe5ee81bf01fe40bc9d98c228a831a4438186fd0db61b542a093a106f213b48e24c238dfa48e45da4bdd81fe1bf433d86750d06342449c8b7a837f01c45b4856301fe1bf4375920311923de48248c1117ba307c49d81bf027a53f45bd4c1fa05e302a608c3250ee92f765b486fd2a3e2f668178b4e96d303fc0388b690c9e418407f80710dfa31b433a920311923de48248bd7a05e31025ead239174d2da607f874500e2164437e87011a2a31cc323867707722da45f691f304222ef6810905696d301c432385910dfa1c041dc867716d21d14434886b112a595cb2c88e104222c2c5c090ad053e4c8c6874b69ab222a5a5abc6750ee922de36c86d70daa0b4c19582c52bc222da595c5cd1169232e21f932f11963ee23f6d3df17d91776823956c846b480c03841bf919e212c4688835110612043278743069a1a7c95190b32542126c24981b10bbe177411a8129037e1fb42754a758ab22fba4f0d62d265d277685990eb0ead26ce2688f00924b04540ef480f8e8616444d085c391a2480a0f3d5e5199906a6af28cb481ff01c42c886fd0e021b5407f8d1b1a2a4d7496f864718e633bc33b843f0352334c2ab91f11a1e1734b3d88a7205622d48178ca883531d1c1dc905710d220fc44a8413042202848f98bed042e08545c0908f161503fe07f81a90dfa01c436a935d25be170c0f3864f0dd6120440793ab18d9203e24086d525be4d74038864f0dfa1bac90188d1119e232446988831126212c8458791101e315c492855d24ba) (q (ReplayFast.packedGroup 6 0x1644375816b07fa021ca15816f09224e2497084f918ea3a9c7578e41062610342048eb317dd05ae2b1843507de05ac9c48cab09f2134423f849702c638220b5c16b092215a2492c8c921160f3c37e95d519aa04f44648477119e215c1e786fd04b205445f7830b042a0bdc36583cf0dfa07c436a902f05aa32ac3bbc10721051ade37e83cf0dd607c4467884b104e40bc655425d8dfa0f3c038834d07a207c412c85630c9e1c0437592172376335446888cf106a212cb46882718ea584c65541f1879e1bf40f886b704ba2c32139d2a704e6234235bc6fd079e07c403886b718660d3412c8cf101fe193c3758661055e0c744c4910f110a21bc63a8837119e2a641d883df0eae0c340438bdd17dd097637e83cf03e22a6412c86fd079e07c435b8c3301fe01c4375830f254e0974468968f17dd1ade37e83cf03e233c407f86b715de2c3235bc6fd03e20f3c53a86fd03e20f3c67880ff2be62e0c12b8c7500e2096432787430b221bac36d830b2d9e3354612914e84af1f4c49241f183e203fc37e8c5b04ae1ddc4dc8c570b5b1b5437e87030cbe1b6436b949d08ae0efc5dd868b05a62f4425e89672ba616b435b4bd18daa0b4c0dc842d00fa4f7c1174bbb8d160a9c35b82d312ce0a1421649b98dfa316c0f882570eee26e45b28939215a338a4dcc6fd18b607c412b87770d0248e46088bce8eef03fc3bb89250dfa03fc4dc95f3167e1a0c81b870f17ad26e6af98b3f064a2f52492c7030a922eea3bbc9b92d6e03fc234865f0e061bf436d86d92be624941e1937d0a4a2f441fc8b4f2a1a1ddc64e85590d0e306c7f2492597c25adc37e892497c301c412c864f0e061bac36a82d305aa3fcc9fb82c5060e1fb24dcc9b917c2305260dc639045e1acc00f8358982b03fc37e95f316b60c942ac8bc297c301c48e1825884af095c07f8aef863a170a12bc2590dfa305412b47eb861a29e212bc6fd01fe0964038864f03e20c74157865f0dd6095c12d8211044208745e790af16c9095e37e80ff04b201c432781f1063a095c37586d90dae091c53c949d18ae1d5c464908b20ae32d4af88b650cde2f8212bc2af0cbe095ca71821d179e29e43378b6483e301c412c864f01fe1bf437581f1183a0d343f58aef055e306c4ee87570b9623444418835254606f412f94a7010e33cca564c1b8dfa07c412c8c1594f20c345f0d239179d2bbe0f887eb0dfa2bc40388c1d069a096432787030e021bac36d8a790a6e0c3c953808d1c463c64a9e933d067a396a3f5c6fd03e201c460e834d04b2193c3a185910e021bac36d8313063a46b45e78af114f22344a9e821515de32d40d88c568b8706ac3f541f180e209640f885c297bb088412d4a238a4615d429047eb855e0cd20f8cc15110603fc03886fd0dd61fac4c481f12c922a923f5c0ff144601c412c864f106a0d3444192a30fd61bac13980ff08be220c03890b30b961aec37e82a703e22852511c07104b2193c41a834d11064a8c3f585910e86288c07f86fd0dd609cc527423984723c6a511c83507622f8457749898cc20abc18e8c468fd718945f041f18d06220c03890b30b964a8c0de834d106a0964327874301fe164437e86eb0db607c41928a23183631841f083df086a18941d786bb04e6262429f87eb0a46035c977498997ba2b9a139c30f29d107c6341888300e242cc2e592a3037a0d3441a82590c9e1d0c07f85910dfa1bac4c48a23183609cc63083df03e21894a744c61810e02343f58bc3062631823f5cc9506260c7455b4273837a0c1c18781f1010e325463041f1900620d41f083df086a18941db83b10d760a5413b8273017a02943f581f0992b097c7c38ab698c3097c5734c1b869a193c950953d0eae05840b4952322862fea511ca2b06263e1c26091f314da04f4108952a93131a0c44180712166172c40182590e8603fc2c886fd042e597caca83b51312293c536868b08be14ec02386bb01420a54964498980e2597c1d983b7076a085c44192a3216607f401382590c9e03fc2c886fd0dd60c3460d8a2329d22624b034c1580e2096432780ff0b221bf43758a3d0ab22e5418687571192592459883251836555460a4c1b864a14fc37586db22ca306cb2c4bdd863a0abc9108bdc98b7236c3c58c4d846a0962624c3792c8247e495c8119078d097603882590c9e1bf41e786eb0eae234441a888301fe0f441a692a3037a097458694e9011a3dda12ec22104b90c663ba87730c3e4b6212ec66110260c6412e4c25842e26823f6d18d20ad185e1a686510c2d096637e870104b2346c1e7c51701fd096637e87010daa0f3c5c08259064a1fb260fc347104f11fc4134bfb89020d3424d4bdd8cc2529c35c4bb181ca0aec82842598e021bf41e78b8104b21b5481782d505a632a408381d50e1e1a0c81b88cd11ba0a5442b9031210633ba5b4c3c925c215540bf94e5224206c22f4c7d317750f3e37e870116d231cc36d83cf0daa01c407f82590bd2334cb678cef12720b4c81782d51a1e07546549129020e0d9c8419023291d17a663983b90d021d142c8905710d2225432985e916152da607f83cf0dfa1c049138bed00e21644375845716d2334c24083bf2a3e02c445f8cef2966156c1af8ca90e1e1344252885510ae416c7c788dd24ba226c177861d206d2da61e780ff08ae55aa413c4d10925) (ReplayFast.packedGroup 6 0x2da45a241cb864a11aa089c1b30d3a03fc38380710e061bf438086eb0db61b540a582c10226480c4c48ba311a2233c46491eb1106212c42b88811ef2159c2dc91310e621dbc06385e10bc604ac340902f09f2072c0d882c308fe5a5c9b790d685871c1c3b7868112ae2d220e5c7070296480c4648f790ede19c446788812262172c8fd82c10a5a072c8ed85c1180212f47a041cb8e0e44c48fd89871691044e07f814b058206cc34e87070eda01c437e87010db61b5422882c30fc619441a691ab2686313c66481cb23ba044c64047e38e02114429680ff05821c0c37e923917ca40bc43c84f9184e3cc449c832516650b0e07f80710e021bac16144518db61c040d880ff02960b040d9869d0e0e1db403886eb0daa0b0c5fe8651069a4d0c0e58c6923ba0d268178c4285871c1c340876f11ba238442588810f2216e489887311f2617842f18953055106ce07f80710e021b6c0d982c302960b041a48c2d0ca20d348d58ccf036231bcb4290b11f250d2607f81b302960b04161870700e21c0437586db24061f8c46788c9036247ac42588811ef216e489887310ede1a044ae8b48858706cc07f807104b20b06271814a836703fc03887010dd60b042288c850c8e19d42ed8259239e237c46d812f1106224c82d92590b461a94353802903f60b0c65b90b30692123c0d98953182e141c28494c1077a03bc3c142c381fe0b0c038445188a21f8e07f80710c9e1c1c37586d5131247ec6628c1324060d3446888cf1192220c7bc85a10ede172c338868123b6312c93f8c7c88a303fc38380710e021b6c36a8ccf185a46ac8e4960d099e329433d86810a8a495426142c18a7e06ac2b180ff0e0e01c437582c10c9e3b4c4dc8a75099e2f447ad80c72406233c46488811ef21cc43b7812b0d02067c3f1882b0e5a17842284bd18a7e2bce2be8f6894eb03fc0d5853f0e061bf42c690031eda530c19949b9990a19d42ed825911be133c44990130b190b0629f81ab01fe01c438086eb065e0b0418e89b9185a2a4c583808d0666547471c49b9990a176c12c88df1d1226e444184912ac9275e32990049373237444088df110642cc7fb8ac326fa2b724c4d1972159259e3438fb490f342b443c88dc924b1a043418b12916f1b6c36a934a90f340ac07f80710daa54e457946b787925392235c2171199103627384e922cd0f3e07f84d508fe4ce2161d197190909760648e4684b31c1c64292c52731091e2f190d68397072c343869118dd072e996868b18d105ae2f182a881ff03fc375825900e2193c0b581cb048e0c3488b86fd2406232484581f116b63de48568939198d07c609f887881ff09640f881cb048e0c342b180ff0e021b6c16183cf08d609721e7c16b048e096403881cb240623247bc90ad061a1bac89e864f222e1bf41e78b3e858740bc375825900e2193c0b581cb048e0c3488b920311923de437e8b4f215a0b0a1e7c93918cd0b0e37e89391939072e38086fd04b207c40b5807103963a6c46482c31ef2158c07f86eb0db61034536846b149e44f41e7446b816206c42aa9120881b4ee41e7d02f14bd0b0e0e5824704bb096403881f102d63a6c4648f79119e215c32786fd0dd61b5488b902f05aa2d3c387825c8227156c08941cb84b2072c12381f100e2193c0b5932f11923de446788570dfa1b5481782d504ba097e3878a5e84bb041c3b9908313ad091e0f8825900e2193c0b5932f119e215c36a902f05aa308c083870f2105072e91c86fd1456096418580ff0d1a01c4327932f11a220d444183070dfa1b6436b82a713fa1984a70821d075e4c0412d9141037a28f4a7383e52cc105ae37e83cf00e2096432781f1189a234441a825d18ea5a3461980ff02d62c3436c88c92116415c66a88d30fb2233c42588830dd62a640e5846b048e2fbc1a3830d0b4a06f412f41cb879e1bf403882590c9e07c462688d1106a097463a968d186605ac58688c92116415c66a831d01fe198415791fd0db257c434394a7039607b436a82d2848f0f3c37e807104b2193c0f88c4d11a220d412e8c752d1a30cc0b58b0d1192422c82b8cd5153203fc36c83c311a61f643c888cf10961984375846b1fca2fbc186825f048e0ff421a856d0dd61bf407f83cf03e209640b58b0d189a233c42588d30fb201c432788d1106a097463a968d18662324845905719aa0c7454c86d908d62fbc186825f05860f0c0c888b684bf0c7412f82c5010e103212ecc4d11a61f64467884b11a2220c07f83cf0dfa05ac586866103e209642b180710c9e1c0437586d90d16097422b83bf20d62fbc157831d295a4e4c2e585a10b460d1c0de95d3010e2a64298830d058a103607e816f02e204f4206425d81fe1a2c62688d1106a220c1e786fd02d62c3412c80710c9e30cc1a692a3216606f42e5825c8ad314dc7a2425d855e0c74a56825f086a021c1f0416b84b201c4327932f01fe0f3c37e825d1866197c0f885630e02232484586b7068e05ac66a905718ea115c1df96c882d7249435b88d30fb21e44467884b01fe0f3c37e825d186607c412c86eb07862a640b5840d24360c3c1a38c330cbe0ff40438171092215aa206c157271232ac204c4d1257505ae12c83cf0dfa249412e8c330db62a6418783c31f661adc1a388d30fb21e44467884b11a203fc32f823103e2158c038864f0e86)))) (q (q (ReplayFast.packedGroup 6 0x8dc66b880118ee415c8d5908b055221c432f86b3086a456a400d27f21fa32b48e48c34846f03fc0888701047201c42ed8d190b961b6c11b8c7721fa06c211bc0ff02221c0411c82c102961c0c36a8071116e12f42ed8d190b96173c68990f90d0e20041bb8371046e1acc32f8f3f186908de20280ff02221c0416080710e061bf436c887d0d6a198432f9427161e3fcc61a8de30a060d347178ef9046e3b6a43ec40513ca279c06f84731fca06e4123480186be1b5434381110e0203fc03886eb195a1c2c23f84a504ea215c42182a910ea22e432f90a284eb135438591de84731b5438080ff00e2176c0888d190b96173c68990f912a61aec14a86870d6618bca7a8b0f03aa1c0c45b84bd0dd60a9c5c282130bb634642e78d130d0e172c7da8c350ca208e443e8885100220dc13a89b68473084c2ed8d190b9e344c34385cb1f6a30d41a686512546225c42688350ff6200c4c8827504720f7a13ac61d076a0ec413a8cd718ee0284a724991860e558244bc34d1322225c63b927f246e32b244bc2130ca216441d88897105e26de8528a9a92a701c4088870101fe176c68c8469186a194422f8c77086a1c0c36a88b7097a172c2e78d130b22254cace882f13224c0c5c28213112d26461a68dca92a7044438080ff00e2176c68c86d50b96173c68990f90d0e27944f38b0f0cc21ad410390e70daa446245bc5cf0bb6346468986872d690d76b2e8a00867b0ec4038834d07a2193c07f92032a82263446888cf110620d442590b3155e0f7cace85cb067a030c03892a3004e03fc85985e30bc20d341e881110e061bac36d895306ba3d0c3958f0c86bb158c267857f093a3b1c0b181252d310cf608887030db612f419e835b06ba449436a88b7194e51ec6504953886a3d1419e835b06ba1484892911e903f03fc038847f0e16135440f9202855301c407f81111f3a1c0461a92030daa40bc607847f0e16135446888cf1106215c44095371fee30bc2e586870b82254c16a400389c6480c467884b0b72234c3c8888111a2220c32791310b42539c39986c9069607ec24b82a900064c824c7c5db0cf20a6c82044e989d2040424e49878e0e261a2b4c3d1069a15a24c6c4d513170d348dd91d5241d261ea6d939892f7173c9ba4979864a3cca1e7c3cf05b525deaa7895fa1d646ea4a9c1072b2522a62ed954290f31a2c21447e38482030411d43cf8bc607eca734113822615b406280bf047d044e06480c3047d044607f811100e2193c08983d10e0e1bac3f18c850ede1a041e7814b05824cbc5d188cf23d6159c44080c70e621cb409585e10bc60b6c804844e879f044c07f870702221f8c3b786830d0247ec038962b0db65b3c1e7902f186e547c5a24841a83a1f1a3f1c071232e0442263c30708d706ac197424787861d848254111822603fc38387030dfa1c0436c86d70daa091c088865f08d6131c62783bf08ae52748178c8117760f3c5ae88dd136d131e8178701098e1f8c43c8c688fc71b6c38086d51081131e07f86db02265b3c0a587070e021b5426385cb226222e47bc876f0d061f8c420cb6905a9131e08986d90d0e3f9436a958901fe1b6c383870121f217040dc84c7218e23743b7868321fa1f8e38089391681131e62189792caa4b82235c111048e03fc38380710e021bac340846b02960b043b788dd11c222043c891310e6217842f1902f079e25dc4bd82a888d7044c38086db2d9e11ac8178c8088d71b6c08996cf0e0226444c6868101fe01c436a84d508fe51dc664868712ce17dcb51911921a10b0e32985910dd61b6436b8883200a55941d783470c8647fc1fe4111848e044c07f80710e021bac36d86d505861a0423585632d9e06ac4c7898b199e321432385db04b2473c46f84cf09ce13a426a88831126320492c85a30d4e1514263849103f64a2c0888117020a39ba235c0ff0e0e01c438082c104b21dbc46e902f079e3292161c24701fe01c437e870105860b0412c8ccf18de15547b2902f09f10b0e123811301fe01c438186fd0e021b6c36a96cf199e313c64285db04b2152446f84cf09aa220c64092592496131c24886050585091e235824685874fdc74342478dd61c0403880ff02260f4416182470ac6120438387030daa114443e8847114622e4aba87e31fee1cb427384e91152321432386750d4a1a9c46f85a303f20324446844d10821e64309895f138a492c4bd48a98e0221668178ca48fc7176ca938c6f0d22492ca8f8ca516fa476c34188dd2091091e240870702960b0412c845113a2273c42388711172125c249915b0ad644c41a580c7024a091a235d02f02260b0c07f87070dfa1c04375846b0296095caf98b4118862944aeb87e3113a0c942ac8ba88fc704f409f84c1175111ae32f84810a0a1c1c3b6856309c613e429884511ebe211c43885610926599c1df951888a3422c8f342c38d0203fc383905920ad072e82b8f852c7506ce26788a90581044e0d981132c9206ac07f870700e21c0437586d5205e156416982d5065e40c40ea8107060e0c7414a82c308a211ac0e58bb688d71bac380807101fe06cc0899649205e15640d5832f0daa0b54083831d060e0b0c22886830e0e4234ae04451860e2ccc50b8b5116462a9cae0821529d22162161c0ff0e0e01c438086db0c9e47ec74d9481119e1a0434183cf166e) (ReplayFast.packedGroup 6 0x1bf438086eb0daa155c96f90fb09f2154c8f8860506920b0c2ed8f628587342c1618c6e8693207c00142378b22185a072c3bf2d41000e36a808b01fe000c96f814a8007000c07f84e3011601c436a8e51205e03943279203046e234446988930f220d242ab8567186e10fc87d8c7c86933dfc8f88689187a5a4464d40e5a05e000c07f84e3011601c438083491902155c8f880e5193e1c249b9434b869617842d044418d1242621fcd2610add000e07f808b00e21c043758003046a415c845887122b610fc072c51710b1000e1fc80ff00e21bac1a484e30902212c249834b092e46ac90193bf2312232409288732116456c92e80c72b1a039408187bb1056113c2ed800287f301c443388cf20ae480c1a4c08b0e0239441a443cf8b9e22d21bbc6d10a110cf690181bd11a2220ca7342c38e160d9c33e897a85531c2c85542758cee22a212bc59113ad08e63a48cb8846f1c24b3c41b7836e08ba11ac64f22d1044632795490b4103be32f8469078614941fc408b80e2022c11c864f01fe03bc0a5932f11a2220ca7381bd0dd60b0446788810e66212c39686c9092e03f416281270b420d2c0fd8ff70b7242cc4698791046a044418e82db101608dc407902f0b5a303a11bd02f14c6260c3cd8441032a15ba0d9c245264903be045811101fe01c438086eb0db608dc12b8cd72d9e30d485980ef110632b446081b322ee1b2439642578e02044411b808b01fe01c437586db0902095c61a80ef22ee06cc65642578e0208dc088823504ae31dc07f86d524720b548178bf11536041c656919b2b2108de11a823704ae11a432f86db2d9e01c43278743011604442c886eb0daa06acb24923905aa40bc19793f72062472cb498307063a0a5415a875711a2220c3fd85a1068e0aa413a8a2f1432294c9a889a08553022c03886eb110616841a387fb02222f1c5af8aeb18a2085c11f82c3010e100a13ac27520ae2eaa13ac13f2b2214345678625075e4a5c11f427392be42ca11bc0710c9e08d4045811101fe1bac36a964908d60c1c4ee82a9166a1d5c61482d311a21c2433f955e846b01c411c864f046e022c08880ff0dd640bc653823511a2233c44188931102168c0de8273058209d45a98939194219cc3aa42758c9e19e44c786a715be0a540d58fce84e70444653808b01fe1bac36a872d0e12328449c8b530cf21a9c14a829b05aa2b7c08a831d06564c7c1624235846a08e611b81110e0240bc656423781fe022c7fb88b910861b54094c2d5020e5702077c08b00e203fc37584d508fe45da045c0ff00e2176c088808b046e08e461785cf1a1a485c668864f0b9646ec4c688d1194e20d493f8c712d1a0cf40a5408b82221bac03880ff046e022c11c80ef242e0aa2077c5e30b9e178461489c9138e0d34240864f237624ec46888cf2c06220c41a884b0e52526c9508bfb092603bc06181292275022e11c8071046e193c07f85cf02221c040458c29199609cc67382c1265e262c4688ca1106a5a34b098c6a84e708dc03880ff0b9e044411c808b1852172c375827518d61a2c22f8a8f29ea1aec58182a704e6084c5bc4275846e01c407f85cf022208e40458c29067a332a045c23900e208dc07f85cf0b9604442c886eb0daa43e415483cf011615645e395ad04ea31448d28a7084eb172c93f898d1905022e04586d50d0e172c2e0958921f208dc11c82a900e2172c08880ff067a26341bb927f06ea260413a437792c631141bb827583d21d82045c23704720aa4038834d0ac61a1c32780ff0bc6176c2f081110dd61b6cb2d82750a460ebc19e91bb12c2259452988d1119e20d442583df07b213a404590ec84eb08dc11c82a900e21b5408880ff0a7209d419e8c44879f1c0c36a86870b96170425e8239055201c4380856884730f3c03882370c9e1d0c07f85cf0bb6172c08885910daa200411c932d19a233b490188d1119e232442b908b20ae254c63896b324fe0d7c96e8ca684730f3c03882370c9e03fc2e785cb022208e4665932f1192422c82b90fd18d508e640083cf046e044411c881f205e320a11cc7030daa172c34385c1097a0d7c03882370c9e044407f86d702964cbc46788c910ae422c96e90570472203e8178c449003172c4008967100203fc03885db0222225c58480ff022201c42ed85cb26062dfc9008beb042e203a44bc11101fe01c42ed85cb10024c0c5bf8213101f044407f80710bb6172c9818b7f079e334411b864f103e203c44b8ca692a71a443498c7116fe0ee47318c25200a04f45f58813161120061e7823700e203fc2e78111199656c4400905718d5200603880ff0b9e04442ed82571a190f3e36d96cf12a601c407f85cf022220044e389c9046e193c2f185e119ce4cbc46888cf11062204547819503261e5c40683cf205e5454650495381fe01c408885cf100208dc32789531322339a4a9c0ff00e2176c08885cf1002343432f83c3046e1bac9be84690a4a32841fc84d508fe0d1c249884b2c55200636a85cb10021704343895293230b04904932e900320044a9c0ff046e044403885db103e22de8178ca6912f49fc638487d8e1646e2400c703097a0f0c2e586d70cbe2004234843500e208dc32780ff02960b049e04801ad3a0ff211cc65f08ae5a74ae9423781fe044438082390582052c03885db1a32173c68986870b96)) (q (ReplayFast.packedGroup 6 0x754168456980064e1c9c2856919f92046a5e87f78dc2446236bd0b724e5096e3b6871f04b51b4e288852c8c2f0ee482b916108290bee5bd818305f6185c5f38325260a345a30bc63923e50bee5bd81831efe345c1928be723e605d40bf822b05f61b5c947832b05a2082c0f643af9a2e1c3c08d8ca2858f1dd43b9906f210e1a0c3878d0918da2dec8448ca284b74b7c68b4247890654ba0d4c6d3196a06a4af28cf08353096c67786d3196a577c12d8cef063e30741638af10c2e2f3c0d4832516ca1b4c65a899f1336091c62b83c90d321554ab580b12d0e3974749839d20660192123ca790cb2096c6778247106e0ec482190a519d2494466e42c78c2e2f3c0d48325075d06a63698cb504b633bcaef825b19de06a48d18ce88353307412d8cef058e2bc494181a911be220c3fb41a9835233c412d8cef0da632d481c870f2c1e322a3fbc003270a4e1c0de92a319b90b1e0d48cf10cea096c6778a790c2e2f3c10a83090ee21fdc7cb81bd00060c7c163480f873a0dfa0d4c6d303511eee2e588b48c6b1c4431a425b84b61eec34786970fd71c7c16147bb8da632d4aee825a8f3b07a496743cb879602bc219473385361e4a394c5912c4d1b4e30b8bcf048e21acb1c8a788d93204417b43e18d9a1b0436386cf10290f6e1f0861507b515be2cb85950c15096e53c8617179e096c32a8c1d0c9e337432b8af10b2a15bc674824710d61b245b295f1196a04fc731926518ad1b2630b8bcf0cde33c212dc617179e1fac6788617179e096c1928b6529e6338c8f6875e84b733c412d867b19c61a0c5b2856f19d256e466e86f30d91096e6788617179e1bac10b821516ca2bc412d88c91ef241bcb178ce28adf33c4369856f15e11bae7ec86eb0d8a4b8a2b7c617179e0c2c2b788db0f164a922b7c617179e0c2c10a86750c921bac192856f16c91bae81b86bf1fb115be30b8bcf0cea192439488d1112642b467190b50ade425a369d3870c9233c430b8bcf19ba1bcc53c830d222e0ebea468b6484b7096c53c42478c2e2f3c1238cef0fd60ebc578824719de234c74d8732875f091c67788d32549091e1d78cf1048e33a433a88e1205e412464543af94f2185c5e78fd315e20c241d788190c2e2f3c3a493051f3a338c2ae85570b26322c65a8711027e120c36982f70dd608549428af0875f185c5e7879d05ca0ebc67887bb19de202e7e9880a8f77185c5e787eb0f3b091c3ce86c511a61eec3ab8cee8f773f4c3dd8cf110171c7c001831f05a60b1c7d78ff28f77091c3658ce911c2425a3cecce90c9a191c5788733a70e33722d0c6490ead0ebe365824719d2238481c425b8c2e58d45e742478b42096c66e824719122bc2123c247196a468c6778617179e29e4146c30b0cae085440c88d3027e1d5c36282f684b7096c8d18cee84b7168446988850c9e1bcc12d8af1235a53b212dc733075e168415388d30c2e2f3c12d830b10160a3462b911d18391cce4698617179e1ccc60e879d15e2468c677830b051b1944146479d8e66307432885a10d1a234c442926319de53b437991ac8e67091c65a85a1054e1a344698617179e447462b83b91016096c578926319de499c53c425b8b221d2410a8a72848f234c30b8bcf04b62bc41238cdd0ca6468c3dd428d8de61d5a123c5a10e66307432f90f50b960f0c1468c57054e1a34447899f133616544298fe519c6089445a8c8b21261214678889f06be0d4412347338b420a3462b880b0c2e2f3c12d8af1042a0a9c3a4865907621ccc3ce8cdd0b26214c671480b8d0219f467896ab19c50a3630b8bcf04b62bc42d082a711a6447460e8659051a196c32e8cdd0f7733bc37987ba851b1684153899f1336425487a911b08ba202c03285ff0519202e2d082a703460cca146c5a1110a0a9c88e8c1d21ea172c8598cdc84b716843468661043a48b4a7a83ab04b655443e985970b2a182c10682090519096e2d0868d29ea48b41d585cb043a1984153888f133e266c62b825b2be259942cc859b19c622d41238c8a84b7378c18e825a8b432d9430b8bcf0a2e33c4192881911a61d5457885a10d8a468c67788018cae1eee18587568eab0abc18e832c8e67164432883b10f391ca630b9631179d1c0e10681d28e0308ac82646fda866025a36bc00306260b1a364d1d7210e1dd43b990ad18ae1a0c3878ce316ca422464546bda1163de428585090c3a1b2481b46358cfa409230bc5ed196a489c5b284c1027a47cc001899f133618d489a8cf11792322a2f1c675275d178638793ae8b8301d401045ad8e9e556a2d0c21505e20c1c1858003214e33ba2b7c70d19c61c3c6458705133615bc5b284b303d60894114951302320b622b7c6750e0a0c9416981d510fe200c46f87748ad306f495145598da21b24192881b20a113a61608cf109a232aa235c18900f60632227c00322050d2e00196110d790d2600182c682d7000c0b542c380060b5416993fd27ee0c744a2959e82d73dfc319935881ff0c34aaa408b827a422c731407186d610c40844003858603fc001870b011601c438187010dd61b5496f90fb02964d7416a81072106210c45c816b0e1613547fb93992a4e31bc667868f136905ae23f870b09aa193c90188d1119e234c441884b10ae22043c8834b0b725a5c7fb816b2a290b0e07f800309aa127c04580710e06) (q (ReplayFast.packedGroup 6 0x22265478a990ba62a52438c70703952166386867b0c924eba429d38d117120ae1d490d2901f19d432494808f971924830478fa15a414ca47471d9da23d842b28f588e031c1c37882c108a24eea2e2c483240d103e32a86ed0ba64e6c8b942358b8a00ec0208235081e24dc38e870108aa10aa3adc6ed19fd1c7638e8947125e103c49b823500a2010401d80570eb624c4579842a8eb7101421c84751eb51c762e28235081e24dc01d80410f961c0649886d79eb63d342058e608b8b103c49b8583046a541a207c56300a6015c27d8235081e252c3a58011007600f439282eb0db61b9c2e29471031d171611a8f688a9f1c5c281440f846a010401e854f126a103c242907e881f158c207454f8b8a24bc11a80410076133c36b893108560efc21a84330ace1a5434888710a9e253236bc563046a010426783b90e02159c21f89470dae253434091bd20c224cc327893d25b6134c38691fa8daf014c02b86d68e030ee4020803d10e621c482d8f792292226c7d8847d1266253438e84cc8b8b08d4020803b099e1c042158931086e1712380c4cf086a171236bc7790a051716b3e905b0f16455436191728a9f4e34269440f80ae014c27d4235846a24c436b805300ae156c27d4235846a252c37a840e84df0ec49b042358e9608d413786fb0b2a1b5c0298057095a13ea207c26f046a1b5c49b8053008200fc02b84cf11e224fc4a385fb0b5217141a384fb09a6103c4238871119212742b581650eb1103e8458f7920ae42b449a854f129909be36b880e846b08d43ad894a846b24f43798041007e133c137894d0e0208d44a487070b922374440872d0b96173ca5b84d2846b101402886d700ae08d423c893d007e39ac20784d28e03101402886d700ae08d423c893d126e014c01f85011cd6103c3c7426f927a193c379826f12664eb42ab893484df153c8b48934846b24f4267875b12961bcc11a894904de233c46488811ef217244a6870109a6207e3848ffa8b931a04b65426fa40624f211ac93d0eb6252c137803f1cd6134c20786f30dae24dc26791d1125e11042e596cd111222d4499854f046a24d2207c989129909be49e875b1296193c3a185910dae24dc020803f0076251c33b843f103e253441584d30e2a171c2e485cb0d2659ec72c8f491dda246c452840f04de2262415c64f215a1734b4088de903f1b5c49b8947087e24f402a80570e02134c30485cd1eb9203e02980570a051d6e36b805300ae13ec2a88fc28e031a3c38d95888daf1b5c2a489308daf152c2a2853f129a24cc8c889348c4f0ee48de45df873e0ea42144569917e203cb4343f58d160f241d7c55508510bf61e6876120750bee2fa959885d700f402084cc858f128c74c42878132027c3309432828b048c0a2425b808251a20f3c1e717ce0bec66689cd13960a1c0a88f8920ee421468b8b0519464b843878c6d04b61a04183831709fa345212dc2fb199a079c7c38be683cf096c1638c2b05d60bec66685630aa2079c63684711fa9079e0f382eb05f633344e689cb1f3e374cb0742c783ce0bec6668baf05d5079e0f38d171a2a0fd44648f79058d0bae0f38d170e920bec666825b0ac6328c38782fd09f2134423f83af1a2a1bd46f385691ec2237446d851111661e2c75a82eb24e50ebe17e8ca305f6333412d85df0a5230ac2b488e10f222c741d745df84b6328c268856309f23d822b4c2fd03ce345c65182fb199a44f41d7c55518d90bf612d8ca30ac613e485e825a83cf079c17dc3af05f60bf45f38f9d1a120c7cb53855f18da19f42b442fb9a2a177c5f382fb10d6234c5489273061e480458245df85f621ac46983f5ac6a2a4217dc3af0bbe2f9c92e813d05f60fd22efc3af152204fcac88c6d22ba4f2c65143af8bbe2a441d7963917cd177e1d78be71a2e21ac47082c7a15a0b1c68483250e46552c5bd456995221d1c7d78cfd0b223f4c5828309042a194c313935318550f861849212875f345c54889cd1396489c5bd868324022c141f08d150cae0c3c80890610eb604f463687050e1a1c3c1d7904d0e023424651822d06f2121c2ad84cc87c32dec34192ab027a2d542ef42fb8abe415c636425b8352096c54842f98616085419282f38d061baa12dc25b09ae345a12dc569199a096c5f3813f05f62c141798c2b076a1b5c68a830d0caa0be45bd926520ca31b217cc32507c20be236bc569199a0ed412d8be706423ebc9958cfd16f6164432882f885e70bec58282f31a2a0c8482242f385f62c142b48ccd04b62f9c09f830d05e60c945bd951f2c5e31b468486810e1a1d6a179c25b17ce1b5c436886b2186234c17946d78ad2333412d8be71cc631b49328b7b042e1b5c17a42fb8ad2333412d8be7027e0bec68a8657051a21ac7318c6d103e30aca8f8b7b064a1bd48b2481f99b20a3217dc309046215a4666813f22fe30ac046831f29ed096e2b48ccd04b6345c17d8c6d0356207c900906316090bee54884c10a9206ac17d881f9a2a0c5c19742fba4022c1409e825b1a2e489c5bd86830ad2333418782fb16aa328a17dd22716f6480458282130356096c68b868320ea046c0ea818d01420bec952907d04f1206e32b830f0ead15a64e689cb2a02206c2938d150a4a30ac32a86f515222f9c186875711a21fec44181ab0ad22c1419982152d3d206e29f8f68902b) (ReplayFast.packedGroup 6 0x16549f68af127ce00c46db8005097a373a002c20300ea058c05f80231b9200e498387a500461e543db85950b320d6c1e88091000a040a018c0751b9237b44c493ed15e24f9c0b180bf00462a4401885651b6a080c03488f91b9a4c1c3d28781279234e402b88f1271523e65818dc880d301d40b18dc91bda262405f940900d22c0c6e6406980d2008c2ca8599260e1e9447c809095e301d405f8023152237246f689890b2a16649e4835b097a01841e892f5281201a40ac80910f4a2bc49838dcf0aca3732578caf10406501a04ac7a3012900b6048946f00d234ec0168d7095e3080c6da49d1807a2742553c039006e367a548c12d025636da53cc0c72809288e6f2940d1ba923e61e8835a8f5f272c973407580ea364c69e817d1be9074e35993d480eb074c03a8dc927920e8c2cb84051ffe16642ca83590f5e534447c487b8c8e21ea47cc6df0db22bcc39b93828f5f37742058dd48ba3047495a442d92ce25ba03ac1d300ea37245788dc90b2a16641ac80a10c6618ec581842d1baa18cc2ca862b0b2e292c2e88a4880eb074c0508dc90c6618ec2ca859706be01d45488af1085a37745258a490b9a2bcc52647818b2a16641ad8ddb07a20fcca378d2c8dc71fd43d740f18b2a165c07840fb871652c2078c6b1229501d61af81d3014218cc31d8435085a01d46e494d10b2a16641ac85971496165452486df0db236442e78a7880eb18ec1af8633014210d421681d31b9203c46f680d50dbe18cc31d86e729a201d41f98a911462027c9418a5101f615d451184c30f0244bc5228a430266171452740fb886a291c5798445149903c66e481d30c760d7c31980a1086a10b407894d102ee1b7c37384c302e6357c52140f19b920d7c31d8633014210d421688f9006244cc07886df01421b9c36c88f900621b8c07d85950b320d6c1ac94d107a205ec2618a43154e135453cc737149d03c61af86df0dce16542cc94d101e213245218d5f14f215d41ad8a4707a21344553d2e91a5d29e66f084a31ab924c623f849a8ba317343598a4c83a737240e985d11b1216542cc93f28ba300cc05086df0c6618ec2ca85990db2349401180b729a236246c3898916063b246c2842d1b060d6c1ac8d7f0e7a102c1e88d91025e1cac53c41d3954e37242ca859903a624c4a688989160617441ac8af31666370c0b08d3496671b7c36c83290e762c169eb81e7126f37e449b8dde9607165425e45d19a4602dc0118dc9126226246b78033014218cc31d842d1ada102c2e893c91b9200c436f86e70dc61b6402b80fb02f635d22e8cd6d131235bca688d71072a1b7c37385950b2e16641ad835927ee0f446bb84c91aaa048c2518c3b0ba230f2579c6330c561aca0e9c0a11b9218cc31d859703a62bcc7ff90010ab610ba579cdc915e62a9c582863b1b92074c31980a1085a2c0c06a80870dbe1b9c31e85950b2e37b4a68857507e6027c941817b0a661324826855702662d243878b33173e2fd462c8c5318aa0c3432a86f30cf64eba599c70f1666165c63490ad11c21e442b584a31ac52cce2ca859716ca2fe45fb8b870cf6193c5994b658caa2d9446888c9106a3de48f283de96cb4cfc9018ba0969316542cb8c3b187a2fcc6218b9b0ca219ec3868b338de60c349d74b059b9216542cc93f31bd52c0e0e98ddf0b2e10147ff840b15e72bcc1f98dd0929318cc2ca862b0b2e18144a486b895e716542cc835a83a716542cc83a303a52a9e5538df4926324c49e441118de6044203ac5950b3201d41f9921f28ad170601e80f70b812bc61d193c8954f05dc6c94a918b2a16641ac4a798b2a165c6338c5f0ba317342e890d68f5303cc9e480610209023e3d4808e94eb1b7c373803d00821322539c1f505b9279609c89dd875214024ebc3a928012746078904e939f0fbca5f402d807600b24e6c2c109d517062cd8599005617024e5c20704fe419a4e4c7e11012049ca0d49b98db224d416449b781c644ea4a2c073012d24ee0fa81d6851f18cc3158945051e24ec35a428f854e0a3c19948a98dbe1b644548738936b173c2e681e6933f1a9c81f85a0925f1b7c2ca85970db224bc39c402d805a166c2cc807b01e600824cdcd591ac216cc6ad499192a628024c7c98f07320e5c6ec498fa59a37924c4c5950b324f124b3c9671bf1260632786f32916480a4b3cda90b66375a4b1cdf91b92167c6ce495f92a62c3c500830d1575254e4a98bf1061e28ba4a9c30b06122a6a4a4c20f0add22fe2ca859b1265182e10481ec826722fc49c8949272a22fc36f82d505a604cc31985950c56165c35c86b50756037410491070c1525360fd81ff1b2925162cb859b128925262cb88bf0dbe166c1698333128b0acc15381ec86af1b7c36c873a83a70fb41ab402f8b2a166c017820b21aa074a49cc6df05660a9c83382d292371c442db48bf923622fc36c90f2917f22fc49c8b60927b19cc33b8c6a9277082483349398b2e24e42ed85cd1a2124e62ca85972a1e341249bc6a31b5d24d62ca859b049624ce10581d2851f18cc31e828f271524c631d85950c5616641d183ff06b524be39d83ad229522fe45f891b8dbe22a416948f181ee502a45fc5951a02165c68686df0db21ce40f385cf1bf10a3e0bc828e91531b7c2ca85970db21814104873b112f0eb4304488f875211e20a5c14b0351)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x510c7f4483d8e220d9c33e83b9090620f4208444f889e2742415c44f1055096e227825a85fb113c17e4c49889e31220efc44f03bd33d6227925299e7113c8f14cf1889e41e23b0c44f0ec133be22795ae8b57113c2d54ced889e5512232c44f08c933a622790e699cf113c7d24ce5889e374a671c44f21b5337622792ca890f113c2434cd9889e45ea666c44f2265331e2279146998b113c8744cbb889e437265cc44f1ee532de22790d0878f113c1e343c5889e0f1245ec44f117932d62278fe28043113c0104065889e019244ec6831139328e5558acd061a27ba64ac74d2c29322e24584850705321e34b868f03d931b622783a92189319e09081088e03158c3804c618a925b4a223c64b088d317e00193fc820703ac08140fb807203ea62dc6512b3909d6323827498b319d4b62489d8e1e2272612c7471849315e37a916898ab1b9416c4b3388722cca629c75124210b6e01982da8ab31a0c2ac4c4d8de248da5fdc6f717f52dbe3768b6e86b30e1c1ac435b84fe0d6a623c555240930ee38992de98571c7c16a4c27816e5b0a611c00327090b3600182cc8593000c16441e1854607841444c1d80064d32471c74911c5087610e950a9837000c9ff4c158e124832200c6370801304e33b966297f31d0caca4bf78dde321a4d0c74713412fd632d960a8d3f1d1c34f4be78dde4d1a2bbc3ab0aed2f96325956c97c3113c1d6820f21b92f76186916297af04b4095873097ab454c87783c326fa474c864839d073e3fbc1fd85870cda521a5e8cfbf26e242ca303d15722c2181a5e7d0012ba52f2699d8bbda05a2b4a165c00305952eee2fc910a939301cca2a4031804600c21b4c12702c627247fc40078f5a2094052800706d12e8e0fc826728d92e7e1c78029018e04ac3ca4821804602dc3c343278212208419344c98e4a046c2644b7b86ce4b725b4c05d00b61832445c88b08212d96383870d198d2d26877943c805b02fc01642d982720b62599c3b10cee1042581d44302192bce3268213053608ea578ce7902c6389200ec019003a0552548c123021512762228439173d125624e86c3092929e62278065041e1ce24d5c6f52331266e32f868708ce17dc359498f8ff623443af498982c6055c703497b80064d624b9c68b08be14ec9c0494587722ef2484c65d0df21d9247cc51502a923c637c928485e70c9417948cb91b61e2c99d42fb8d0e0bea179c21705e5211618586ea8fdb1bd43f6482da72e425a411c0030e711fce33a86a686030c5c18047bd806a460a3dacf931f5217223d7c681275d1ea6324875e8f031924465444d816211322f5c3672031173637691b4811f019c05b808f2d851486377897a897b38f484a414382863fda229c725000616b2226c69929560a4a027c337009e20b497b836886b70344b1140d381a60d6a1bec209074216f4304435b873a107423a4305804600cc9f142db817a51aa16cc0031ee107f610382d08207047c6b540e1848a47fa03ad27f09a5012629b89ab0a61010e20c837c80574e2c01580bf017234740c28d30805701d406380490056010c53c8945007601cc4e5904f1b4203840fe81030f7a2034a108db483fb010c03a87af14f1040e01585c113a235040818d4a82831fa440382da808702e469e80430dbe170403a89cb05b1010e01d802b00e6413c03a89cb01e2166c2ca92c1008602d40fe835b01660984182844d06fa045407080050c761b9c2cb8d551aae35646ad899b1a8e06bc19b81d909a614840a087f086fb165c2cc837c889b01d403980b506b602cc13081fd007600ac82780e1139603c42cd8595258201240258d611b4e35dc6cd89d11aa2055c08187b50f6651b21adc073007600ac8278421032204540c44141800a00a42ca8597035e167c3c28141197503c61d580f083fb01d4039803b0056413c2cd8595258203846a381fc86b30cdc1b441fd80ea272c024804b016a36646d281af03fa02cc13087f3021107f62108dea80eb03146d74069871a1e6a002cdc929a237242ca859906b20012018c79521be00b60ac944a800b37246f685950b3200b4002803127e634ca018cdc91bda00b400286df0db21cf403a8a911312263c2ca859906b612f41e883f31a5634bc6968d2700721cac2b280c7035214ac292803127ee347c012806927d21132018cd2b007234bc36f86e709923484251897328e500b636f802d0402080c0fe8dab1b2e4fe44dc402d9b7607fc0fd8dad1b364fec4dc4005806201d45488dc91bda26244c78005005a01d405f80231b92165425e94671ba900b603a8dc902c605646a887a91aed001603a8dc9000a00b40b181591a8a1ea46b4402d9b9237b44c48005006201d405f80231522263c58194671b6500160188075017e008c36f86d90e7a2a446e48ded1312263c2ca8599000a114c6a693c906b612f403083d11b9e4bd49838d710f4a0564016445380ea02fc0118dc90b2a1cac034815902ce12f40d489890b2a16649e4835b00c20f4429585250f02113401c93d927ee3522226c5950b2e013c422882308a6113435085cd0bd6331c68786f722d117367d585cd0dea1fb465f47819a964bd46b740698e5601a403a4005806201d405f80230dbe1b6439e8a911b9237b44c4898f02c62c0c002872b00d324240d04005800a373a018c075152237246f68989131e) (ReplayFast.packedGroup 6 0xde408d81e90796121c266465d82364a6a328c655061e263c7cb45b9811a20d43fd928907b516960d381a300c9161614d95168aa71d1cb5c4539813a027c00a9286898b192495e8ad289371c4c39d44578bf638fa1dfc3a308e90ebe45a905322790d4e06b82b686071bec2fd95b706a632dc27b873e86031e2c8dd423d860e08e638c8c5e84431c6439f81ab06664464673858c8423172c8794171a72e42b20b7c1d52229054e0138153138608444c2890502de265c293817113821be426289511f4e46dc3b18307134a19ac3c6891482e308840b88950844308844e3823d137619d43838211130a054c4e1816f132e149c01491b7134a08e45fb887b12da133c21a85390b0908f6108898502a6270c0b789970a4e19743b442398dde00a401386510b4a221442784d50b7105c6108898502a6270c0b796a5132d05be0b7817112d905be108898502a6270c0b78baf12a105c60b889590442271c014802509a21254a3c884682e308444c28153138605bc4a88529078608844e38029004a3e844b6870f09a212544238f791086425c4de89bb06be1a2c22b83ae82df08444c28221138e05bc4e0817112b21c1c1e8856302a6270c0148023004e08e4426884f110620d446192a307b644c44d28435088a172c37f86631f6e26eca2883f482e3008c01484370b9240341ed416f82a6270c011802902e21f5c0b78307121226ec22283db106621bc18381531386009c9518faf134905c60a989c30046009c0148883106a0f6c21a8445086e26ec4ac865d0d161acc2fd92a3134905be48281531386008c0138029004a05c40b7813d11e224543fc884b047a3e5c3fe883707b6159424a423d82a6270c10a821309a60c0449342218422261411089c1044f1c4ca3a4221842226140a989c31f9608844a88227047300a401282c10929089e0a989c3120a089c18380270052212c3fc8321122908860a989c30442269437f821122e22612110c227060e08444c2815313863f2c4cb890511ca008c0138029004a1bbc11089bb0cba1a24849896d0812213442888830fb61694951816f0ca6254409e8915078614a465c4227842226140a989c31f96265c11c89c1044e26ec32e86891f5e1d949bb9093134a1b544a8896d0aa62f7c4ac4239842226140a989c31f96265c37c93a70e261d947d789510aa618a44d2895921262f7c4b64227842226140a989c31f96265c01480250442269437f876b12a2192c22282c12af6473424a4221842226140a989c31f96265c01180290dde49642ed8885110620dc46082a912da52244a8844507b508464828153138608441108fc509a508860a989c306123f4c48a421182a6270c10886f7134a198c110927109a5088636286c30046009409f816f279e1f42108c023004a08440b787d510961204aba4211827a04fc26084d282a7054c48a8657120a0c3c01180270dea1d5c46887fb0482084c493821509a6234c3ec8025215205ba0a9c153004e00a44c08c891349054e0a989590046009c01489270422254432a8221132e26047e089a5105e20d446891730d8208e411e42218442135c4e342218422254432a815312b2249c3429065130a3e242698217077d08460a988e50052001411089bb0c920c0c4e08211132e30ec4e3869b07be089c4c243df8cda126a108c2211376054c4ac8211138e58a43c0896c842308844dd86490cda054c4ac89270d0a00a4002876d20c21a6c4c2874f07863e2432184d304220efe1928d090dd50c0e11089bb060608840a983bf0d36271c4dd866d11ca00a400283df130a126e3a783c30a4a4b1c67643df8c92089a1dfc2211376135c181c6ed202e233c42582c10b710886336815312b20abc11089c70d125264b5486b5217e25b44c2922f0b96265c1dc889b1382219c3768881055108860a98959004e00a411089c10dda172446d878b120a26043ac89a5061a08f6abe84d28443009c01489810441089e0a9906112b10886a6489a482a7008c0148221044e254432a815319fe26120a9c3c9044e254432a822102a626ec3458023004e00a401286f50eae23444678883106a1fec42585a507b60f7c49889a5086a18944b682410a9a245421494512431089e113898502a626ec3458029000a08f432b89151fce249c4828fed09a6394433789c6847b1bd40a989bb0d1600a40028227130a3f9410882210046009c012875711a2233c46487fb109611dc120849b12622454368896d1fda3e7caab84d2844f088437a84812aea212cac24221920a0c3c18689152402134a0a9c22102a608f2110c9050606254411389850c92008c01480250ebe234446788d3106a212c3ec83db02de111409e89972cb611f437a849a82a70c0c4a88227130a009c01483071a12134c1108981134a054c333934e86071a741818cfd09a50c0e3ff830311a21bd467b85a086071bd43fd8883077e19240148005004e16944d2866518a6249c18187ffa4022452181c023004e4c4211eccf71229089e34e8cfd09a61924011802700520ed41ef882f107220d484587ff11a21d7c8b983070d86143409e8813060624541088227047a0a6c4934cfd99fa3426186890499fb26ec3248023004e33f44939265122a085412087fb11a24a9267fc3b50ebe411c1ef4cfd8c92394417989c699ef0c3c4824b678a522d9a4e8c12118ce)) (q (ReplayFast.packedGroup 6 0x80c5504aed807e019249dc1af12750e365768f5d071a3d22576c39707123d3a162c20b05892b8e5718aed018602f46fd4aed9c2602dc7214ae3817e031c05c8dfc90471c644114ad584160b2a564c3ad0a01267e32486ed133d2afe3499588956304940cb4069807201a2550c39927e929e606c847a8f6f1edc5cf49d181d62742004c009127529de3338a378df63eda4fbd0f5054e38f225bc39f096e04d428049e1894625ba36ec6dd05a9271e09d944c8f631efca01474b8e9e1d2c29847a58c5618ec1fe4437881650b43d88358849b030c3c387990f4e1e94a2084370121026e126809a9387065c87280a2900f03cc31047e983f6535440288070f7e1fa498d8108938304744209402937748ac010470189021c024d2c15902ae38124cbc1230f9d263e727840b1df92616982898182f60b524b6c4db10c5256630c832285f70bec26946c38cae084c3a183b90d0a256444a886911a24524361924092b31b3436093aa92a318141d08fff24f524c61d1847a924f13d444d48458906467482b43d98c96224c41a83d92cee1a92320c0030b2e1c8c37445bba4ba401c95245a7842a211217cc65705f1146e32086390a7a146a1b5c40b285a1ec41b541cd87da03641d1813728ca52fc9f78065003207349d1447581b20e8ca2743c581be1ac41d58474874f06d42dd803f074e169c7f995e1078a50da48ac13b09f52416240869b8de21a6a478c05f1fe923962688fad15a5230e2688bbf15a5226e27b8cd92061222e01e803f05a122162e59356845b0c7c116487b807e0824032485d99b20cca428cf1b2ba23c8a427d15f0a5d1186230845b00c920e698c8f5a9067111421b8a4c8fb729dc51b8439148d1f5e2bf84fa845b1be4879832d0df21d943148faf0fae083c3ed86090e2a562411647db865a23c43eb87db1057017403182b69033127494a8bcc893b12745c6843f170d1f6e7d787d70df21c6487991a9045a00f43ed48138052009c0118e188fff04fc5aa419d827e0672007c13505a90036006800f02a91ff6031805f09f51f5e38c82d5007a1f5a283c6150d86141a3edc2d12536082430447d78e3246a437c90f30faa0ccc16a82b5021e29e23eac1a3034e441a294c529266e19c69fb87da8a5319c457e9239156227dc2948afb061a2be43ea8aed24e619bc4678aa1205e2204b248ad51fee1f5c57b47d593ee48e4558852915f60c3457c86ed0ce22bf43838759205e233c4648ad511023de415494fb215a172c3ea8aa08a532be49b285290ff306ac18f832e8a5314a48d18af68a532bb43388afd0cea1fe45718529157e0b045e547f98ce22bf491c8ab113ee04fc5aa902f15a91f6e88a8ff305951a568d785d30d862312338c71f0ef61a545648f9d15ea145c57b93050ce22be42a5962928ea2bb456a8ae3087e136c41e46718e3e54e438f877b0d2a2b243388f9d15ea145c57b8c3b2c5251d45768ad515c610fc1b386350772222a3ecc217064a0bd23ebc5cb0ba61f569818af489431c2c815888124da16d4250872c8fa3052417f45a38dde21bc2d181bd069108b6116832c8f1b1d1ca884773aa4a237a3b5c20d05951da632a935f22ad07962b48641078e0794a674763a72e2b4a3a8c67b09f91af61e583328be317c4afd422583d6089230ec67b0cea48fa1eac64b11260f5444a44eb824613ac42e8a90823312142a681188c33187430c90f68cd3165437d86e8833b47640ce461f97a247848d542258d224b3c1ba80b1052608a41128021022a4a6a2a0c32d04160d2220ec7150be61bec39c419d833a3cda1f0c39d083a527a15fc13f07c108b637c914d0e762f84197422b8e2a0bec2fa835f0e6e133c252419d8ac61414298848111c21dcc35f87750c3a141c433884b2aea1a0c3878705210e187c115822d16ae4a7c484819d253e41bc2a0419d833a0afc09f8a4f14be422450a461f91c21dcc470870f253e2d5c0f3856320de1db499690870eea1a0c18c8b3d169a0c6e2ad8378863307ac88a422b8d7a0c1c4708b57253e41bc40c83190ee61dd4387822b0636134c30f91130cd108ae341840516ae41bc2b1876d265a0c6c1158b1e8d7b0c1c4708b5710321af418d831924e91af618388e1253e41bc40c8319210e1dd418d84d3174e444c49246118ac614c2116c5630a0a14c43088763062e08b218dc5630a0a0c6c298422d91c24a7c83784d316ae421c3b987750e1e187c1159113045919a68448bb48c3f1a0c4928b15164242ec58f46118ec6238494f87690d7a211c240929f16ae421c3b987750d7e1c1438786110d0655d44f0819d057e2edc591908917510afe15f8b2112122c7a15fc22b121208b65da9089174d08ae5d290891765067633886830c3e158c28285311f2a067459e8909167d06763a895890b2e06743348feb045624245ec422b845608b43a881e7169a1be424386e8833b06748178b4c833b24240ce892d16620afc5b6476991c241bc3b185630a0a1db43b487750cea4cb448485308ed3238493c906f09a63e545ba476391c2206493e88e10ee91bae097941e8dab04fc5ee46b581fa0b2234dc4e32b6907260e490688bf30814ac044cd88c64f42261c1e30bf257da1e5d119196d0de639186912b120f2a08cd27f20da08240f483790e461a44ac48c490986590408c8135078e20ac21943cba0da) (ReplayFast.packedGroup 6 0x118e15380b11962078472e84629c3b0754b0443658ba6267a12ec72d03e604bc1b2825c9c33003c0a545e38c921bb42f14e158e861bd423f92252c69003e38c800f2461384e9fb82ca9c1f0c1c62f4e0d86de32ca6b7c70f0c9235ba705c3250536345a704c31d18bd08be11782d09c0f1bb483d92a89c0b06f4328400f801e13e24e3c9c702721402701d1d9051938066a08d809bff39e476081571d5937f68938eba9bd70c343d44d839b065ada66fccdf2675235686188d50f51360e7cd87d88e6b360c794400f90461cd40078dea9bf716f4a128ab29bd7208c1d684fa98930adc059c31d065d01ee03d80d102fe31240594de1826a13ea6eec3a50e9e0f0ca38947c814f00cc0534ddb84d609c4773462f8c5e18dc3594dd99bb20eb448a4dd9904613e26ead13d205a58d2024c0491ed1270610189c09ba73a5c7898f0313a23ada6e8c74f0c5e18dc1e182ac9b9f1c446e6c3671089372e2718c409b9302dc3e74dc1911e02dc7224dbb8742508c43d47a5800a0d1c3d241bf89c606fa6dbc4d11b6d0186030805908f136de2718c0a907320e476945fd8bfe17f40324db5874652922fac5f50c1536ce38c8d3a845f06e413d822e9b5f23a42384dad85a60d6ca098bf51fe536a6116814a9b4f176c60e4da58bb619d464288df112640d26d0d3f70591367e0e283489b372d1c1a44d998e1e4ec26cac4d114bd36460638102800f128c0034095817e0252231c45d08c5362619290509b0f28a4549830b13f5360e76881651d0935fe324864d13fd35de17c89f0954304bc55044899f2a12223d8c7b10fb90d161d1839d068935d6377872e96ab19d45aa47b589c61ed26b8c64f275d35be37a93ae9adb060499b486590ca585a6b4c367199110be5c0832517d90276a15809d297e01e4217415d9d7238e40ae8e889ac31c1c4664d5d802e53ac05949498c6618ac4a486b292b312044ac44338d1610ca6adc0c5017e38726acc1392989271e1d289c699cb18ec672904a8eb300ec020842a8563222c65b42ab85560ac403245078ebe141c3ac446388c601925b1c65f16c5355e74d864f184a23421b9c37301c9355682e905f0eb135368ac9272833b12040ce42378d0208da6a5cbe9064a2df24d4c967135122864508e749a9319241794d45821a3a5a69ece8902c638e21ffc6370c5214c41ff4d3b80061ba269cc5950b2e1a744198b609a6708b4697436b87120daa697cd2f0a6d34c619b838706d922860b18e208f471e8c73940079142001c3e24d2fa71214c2696c2031de1065e08f8196805b00b47fc407d80fa0b42695c6ed20811486384852098a71d1cadd48f9810623e2266c68b0999043608f810c8b0b19342c24bd58a4a2f52142c6492cf501f603e828487830354629435187820d42072c68b01c931563708c5497bb08145ee4d278aae560a691c679245100c605f8030881f19cc2074249a8660922690c75f0dea576a000c00127b5347e1d6873509fd09261248fdc9a3b3d6c9848f04850b0a147f84d17a07240f43f94b918b32165c31d863317210a2e314863105152fde68b8bf71cda056c7334bf79a2e05945fb4d179cee3afc0ab8ea89a2b37040ad8d729a134ccc3554cff837a2bca67eced11c6e056475b4c53a7ba4c7a578c0bd0192393a125c24b2609030606080c31dfd26965788ec08d471a8c6294579a22226942bc8e6899f319243258a3e99ef059c0b28e0497b315f423849c787520fea4c4d26f03d91a8e351816317b1208600281a110420e1c6e6488f817202fc6ff46438c860cba3d1c1631c3d190eb6083328497092c0c08c2a8497152c125869d1e6a223c5f184f88abf055c0b28eac849319b41248642805b1e8c016452d9312383a125c4f90e26092c2ab8fd10a5a157c27c822d09f21c4c3bd853119ee271ca8d449d893a3c1a67bc4f90e261dec0c3813509f60e948d485312a3514b612584f90e261dec20183a50a5a13ea5dfc15d02be38922bcc1631c1914b609a8c2a893b3ba42d98efc85ff21ec168424b85fe092c19742ff84961a742bc84f91e6a08b41b48be30aae14b417f8f371e523adc7ac82e909392ebe5df8baf1d7d1a8e70f8e3b0d4638ca676c05700a614025eccbd91ce5092e125854b09f12f6674586a31d01092e125871317b204e42b884fb235214da5ecc24b0e261d345ec4cd99eb23c0c3518f6a97b337b416c425184a254724c2d5fd1da10da61d4847a84971c4c34e8be31fa2155c2a584710ffa3cd44c28cd9056e094412583210a5a0da47658e9d1cda38540ae87da86d31a742388bd90fb638c473f8f0f06d23b7266cc333130b1c4c4c24cb99d9a3a040ab8eb0990f39cc0ab8ea098a73f8475d4c4984fe0b425e6ce7b02c638aa5dfcbbf1c4605647544bbf82b62efa4c4cbcd131205647004c3b86b60b424ddd39f0fa226ea5fbc15f1d392f7e0318bde97c3017402c84fe8c1b0eb43068bdf80be13fa5eec1b5190d2f668918e6702b2380a5e6c9891cc92efe0b38e0a975f38540b08e9c812b02547fc49f58c5227d2419c69d175d1f6e34e87db106610fc5184bafa7ca4d1257ec39f07012bee2c8859319f52be632386ef26fe4e6249ec6751279099609290a0811f08cc132808e95ef3eac7b78cf88abf157c9f548218052031c1c781a0814f20843d380a695eb00fc10380649543))) (q (q (ReplayFast.packedGroup 6 0x326c3868fc705462d32065c30d0c920bcc1518728814731ec6aa8c3c80f704a403d80cb1a2631dc4f18bf11a32028c66b889b2906346a051c3670cfa1c442c984830772091c4348867107e223442b84150822304c45a84a509561a8421e85d5296a309462987ab0436028a1a2d05704bb21ac46992a881973864094807b019609740f38c711a1a0d9c3888beb08fe58d426a88d1119e223442b86350952075408382d084bb2fac1868c711a1a0d9c33e871113a62754393850d19a2120c1dc90570c2e2114434886710d620fc446885711a6104445a863509563a6c1cb80bd03ee048c2f740cb81962eac269825d178e1434a418bee84bb192462b40cb861a032c12e834506c219243f6878d19a90d8632487ed19950d160658345061a0974b1a88d1106a2234b238b2b0c6a34140ea938705a62c3437090432d9e30ca1a2c30d04ba192468886ed0eae234446788351096220438584d51fee31349cc85cb068e33ecb419249208630a212ec649127a31ac4b2896118ea1c4437685d3133e1d5c46888cf111a224c440957f0b6a1a9412e95728197143406542a58e861bd49128dea842319c49fb81ce81970c3432480cb0fda332cb1a88d1000622343dd90f281970c3449e8c6b0e221ea44688003111a44540ea82110b6d01ee09482a500f631bc3408be91c32032c667815395c2091a065cc6f1a160d9c364407b854a04a470c834500f62ea426987d517d901ee70c8129054a0d1449e807b0196054c89e83af11b6174c82d824719a5054e6648d0f048e3e1464240cb8ffe313a03dce1902520a941a288af00f60d9c29f913d075e237c2e9883f166630c42928bd51e9501ee4578d0f190a2374440885711c2054c4e2853f0e1e06ac23f887d2b823fdca8a8361020e2bdc10190cb031a06249c3941f014250ac03d8b010886356c14e8089019522be6398c69098b174c62c4345927a0d145d4850d0c4e2f121a2c93d0a1a131c387876f11b6416c46f888d068a091c66483af1656172ca638cc0868b1c3c6278fc705462d0219ec719253a0b648c242a5868a04a415284d3067a2e940f3913d06ce237442b887c867b134c19e83af0ba6131219ec4d30e1e2e9c2f185d3061e328c9c38c23067a2e82152c30d054a079c457913d119b236c3c592a8915f1bb4186870f18ca164c33d8cb118ba58d470a88d1119e23243fd884b11023de48608c4d1fee5454837800301fa04041c985d905da32bc322895b12ba4e1ca0f8acb059606f43f1434582520d14269889b0cf61c3c82488dd10ae2aac1b383af0b961cfc2679018913704a42868e188d9314fc0d583411e990d160948e190a1a0a9438c830d0e1e06ac15183330c3a0a541a2889b16b22dcc24183670d91226e19282172a7223321c1c7ff0cde2d621a2cc4b203e2cf2152c30d127a35ba151c71903560ccc44582a3054a3314918434195fa0e0c1a0838119160d142c6450d8e3214fc0d59507044213d444d82c2825338640948cff225622bc6538cad1772311464186490cee0c3409f83b913b232ac95488d11192224c845850d0d9a309444a963716a522be4578c81188632945db89d919523214465c8db20b65642457c8af18fa2ecc61f830d1aa922be32488af175a41845cd48af8c920c3417994f30e53192459b9061168904a60948e188a5b232c81c44c583ce337c5d3412993b206ac2cb84c5000604a463b8bf113ce346439182d3223207a40f58b85042e1ca466b874f0a7e33bc3208f7105fa38241658513161e062c14d8b491b5a14b2394c6770e9204fc1dc824710d221b439490c31a0e238c9c38b0e825304a45f48bed0e460b54642810711ba215cae041298e1e06ac4578aeb227a237442b872302513756b25832a95d731bc39182d30cea07540f58b41064a40dc46f8803205221fc14a8fcf159922be38781ab03ce31cc33a913d0e460b5416988df11b607540f5880320b63e645c0842f048e085c457902919a6028414a853f1f76062a54fc157218113164ec84c5153e2eac5f586f50c9245a467f8bc6953f000c54f81e70e460b54169963527ee07ac70488cf05962dfc584884b110206f47f98217195e19443328c2e953f2a7c18685b10c921fb439182d505a633fc9fb8e092b5a2bac1658deb042e0a6c0de88d10ff648ca67fc1ab0a7e541c3a7872305aa0b4c32093f703d207ac24587611c62062a54fc30d18e21c8c16a82d31bd64fdc0f58e0911a20b2c5a18acf0ff633fa262c70f098a2a7c0f38ba50e460b5423f84d5227a041c8394a9f953e337c555d3b317392a7e54f913d11b61e2c3918c5f060e1ea254fc1ab0a7e541c39182d505a64fdc0f481eb1c120b2c6778b13155606f45c382130ca1131626286f527723754625866f035614fca83872305aa0b4c9fb81e903d638241658cef153e06f459382150ca132f65729387197938c69f58578898b0c342624d578b22355a4ecc715083a19c699b8e090ce11e36b2393a525fd1b26388911513b24cda1dac3b50f1918963ab88c9211604fc28585090c4a1b443644e2f8d223e8a311c6230a1938ae464908b0a1133c608392be8fa30c4c8c287d1263e0cba279c15109e633c2711d43d0af1388611281e48c471d243114247827e091a3eac5d3075d1af638c873f111618043ea86bc9ae3172c87e44638aaa118a658c70f1ae1) (ReplayFast.packedGroup 6 0x4a45f88bc50356575c5918ba9176e1d541998ab90426054c269836720ae21a4435883f111a238492b863504e25ada0a9c2b312961c8c88c83cb19d2266c9348b9717b619642c889448253028c70c807b00b204a45c28cad18ee335c0d58363027e091c43690c3035621a444689e718721b3c3aa8c2506662c3c32c8653186a341c234956724d232dc689810f102a18d2094c07b1c3204a409f80cb02a6310c5a88ca907720c942ac870710c9054eaeb870f02a62d042638fc6825338646408c4f16ba04a42638cd30e1e53ec46d8f9911ba215c19282172ce61b443879031052a35840ea82d105a6041c3918d69095504a66278129060e0c242e18ae882531c3ca7d88db1f32237442b88df111a000c19296730da2208c11585cb116a3322051ce1900f6016409480a303762f1c5d58bef098e0d120ddc1bb038e493c5da41c7924a17143138ba683772e745e184c70549028e18681bb038e04fc0518b53188a32ac34283b90dda355c64c8263234a086460742638d9a1b1c367862284331bb423492691942164c3ae865726922b7a051c1ab0432415c435828d04c6028c9a48b0c84c70c3482b886b11a63a6c14680b30a5108661868c750dda086474d880118c64d245674219890604fc71541c78376016466a8c8318a22d7c3428217061a4aa446888cf1096220410c81c71985086644689930b220f3c5fc8ccb18321a1c391899b07965a8a0ddc30d0376355410c8c41166e1bb410b83250da90866186870f0b8a3f1c59f41bb80b206ec10c8b4505f21d545684219861a08641528b5a84331c3c186832529f6236c7cc96730d8a0c343c582a51d36200465f938715cd06ee1868b39064a0be4563831d1e2d04a670c807b019706ac35e833309ee13d41584059ac92032c0948c77043230d41d88bf10e922e143428217035614fc0dd80591a26164c197875520620c1c1318b0e8253032c0948ba9176e06ac29f81bb00b2134c1a0901c825306ecaeb8745043206ac29f80590252310c5a88c0d193e164c1b183b1042e1d548188add04c70a5432c93692a6904a60d5853f037601641a0826304da0d8c094426d864a5ac47a64129ad6e3b0c79788dd06ce5ac44258d0f153e04a2131c1ab0a7e01641a0821918e62d045fe8c6909aa0c94161875520622b34a8e96af011a043c9fb82cf1c52389c7088e1b1a3e16cc5e640cbac92032a10cc53f035656aa065c0cb0e8614fc0d581bb2b56016426983410b260d8c10c8b9b162a2e241d88655237623448028aef155908662c9874304322c945d58b9917de19fc1d883670caa1bb43ab88d1111a2fe480286351576098c13682af1de9086610c836086c70c1c19742198caa24942c9821906ce0a947978b210dea1d5c468888d17f209b431a4219974e26348dd8ba10432233a1b0d01d170d032eb2480ca854b23342e4425d8b96208a065c0cb037609745a98b4f166e1a04186853f035656ac59486552901097629f81ab2b5619bc6228c0f19561bb48d2859300b2328210dc7072561032e06581bb061a14fc0d595ab04362e0c5a18b350dda19543ab88d1119e0164441888d10962de455788b5189a2dc42e58347248d086e29f81ab2b560c343a1821b0d0201641a0825d0caa0ec4a408b750dea11fc2c983670eae3cbc46888cf112a0bb4a9d425da03a2cb210dcb3f164e58d44c688cf167608664258881038f196ca984129864a360a065c1bb0a7e06acad580cb025201640e3830d0caa1bd423f91a50eae164c36788cf11923444425847709aa30e4ac68d8c838f06ac6198c290e16135423f83670eaa40c456296af254e041c3be88ce80b306ac0e38059021e57aa0e3c6870e46562426181c6819714fc0d595ab042e0c34065866f18d631d45ff85930cfe1bb432a847f09aa1d743ab88d1119e220c4258aaf0926318c1e9865b2692000c2dc8ace819714fc0d595ab061a19bc63a8bff0dda195423f84d50eae233c391884b09260d340658c62838f471c674858c8377276428641298d0a085c186870f064a3e343b886c52b2d032e0018bf481470c3412e824680f7386426b8e19025201ec0518ca7195a2ee44bf8983188a328449e8649061a032c655850d190604fc1dc89aa8197164c3a186490dda174c38485a1133e2344467888d11262204abf85b50d4a55cc39681f306c6110c203812f0f2e22543fa82170432075a051c07b025238640518c43193e032c5db90ad11963202065d129193e25f46528c430a1a032c322864d0c96191c56e8c0d192e5b3c67781c70db6087c2d781ba81972edc654897d0196077667780172d9e1b9c37086db0a7e43bc29281ab0fee0774232858717c2377427f40cb8de2174c2c986810e8a30341d884392cd6229c45288a3110220c444c8f790e5a2f94837848f05da49b2051c07b02523864065836104360c3405182a518fa355461f42a58e1a19ec2c9830d0c920bcc1cb8c4112ae255461b85d3027e12044d5899f16de0a941de83bb03e60ae415d8788872f355420a8c7e86c30d845d984d3176a1bb40b8436186c2326c8f6963486c30e5c1b044158dda21621cbc30d23da1ea21b0c30d0c920bcc61e8c9d12de2d2c37685a111a220d41b08c072d9e33bc370963e86c317745f2904319220d1c90c8ad681971434065821b97662e6c3e58bac8197143418680cb18fa)) (q (ReplayFast.packedGroup 6 0x172c1af95cb09a5093e32f8715221a266c1e542478e8a1a0c1098f828487228c115cf791909089638386ed10590236222808d1eaa52fc71a42118dda192431241e5a472016204ec68b2856448404e41df89fe16320e3c01f06fd069632b8ae4833f56841654101852a172cab840ff8a7e13ca072c6570f5d02ce03d84d28157193414d8213047d016600e87f91c31011e2ed8af8803b016472880ff003a2edc02c8e1917e21c3c02380b12a3e2e5c03d84d30cf602ac5f486b7016502ae03d84d30cf6547c5cb8bb70e1e02ac059d60d178902ae03d84d3176e311c1af80ab17da174c7fb91b1113d02ae059956a808f03fc00e8e1900b22fc42a4804708aa02ac5f4868b29ea0392055cbb70156134c0a984c517d902ae4a585490d2202aa023c10117e22c8c0ef84d3172e2edc3878be90c96054c5f686f109aa174c6818ff7118222e44498f7903c9007602c8e5100b2011c70c807b003902ce38c845f00f60f246238c612a8e15f439d873f0df60df488a404780b238640238455038e03fc1088e190356386402c81c70a9202cc40882828167386402c81c7008e116c199845f03be409c22a80ff0afa02cc0cf8b85044a08aa0cfcd4b064a10bc5a88b7709aa4c4a059c45b0666117c19781df204e11541288ec51c5a3ccc7858f3d025a02fc0cf909f2971011e70c81ab1c32016407f81c70a9216345ef80470b1614d4123824322fa02cc20183a5034a528a059ce19008e01642a4824f016650aa121cbdf073e090a127c18d03160454aa641a5aa06069400d81ec848f15243ac86910a920844055c355015645f2023ce190356016470c854901fe071c023858c84571d2410b8325195a346c6898c351a3208ac2c9867f0c96230445d8893112a212435283d3189908ae7fb8cac844b346c68985d31a31077657b9528808f152402382250a921d64023824703ba08aa123cbdf0792152434589730bbe090e55994252a0508ae2a48047172208ac970818b18aa388a115c60d17be2f8426792ef287239f41158d4b18921a8a115ccad1a3630d468c847f22ea1a8c6838e3f056d011e1e487590d221c8c8e380470852043c057837505ae0862112c5490afe57b41e68175156610aa10cc761117908460ef8211170a2d445ae87410ffd084610b81df035608440808219027e089468c8cad1a2630d433c864b0906164c1da42258e8244a4192813f042e40dc46d905b1f320afc6c482f50da20c1ca90832b069230b456181d10486093c9408c208433335c6678cc916ca305c192864b0ba6345c14a829b1ba908466548d1b1702334c217813f113903fe02c8e5101fd069608781a50311078e6b88ff683c317dc70641c38dda1cb207fc05901fe040470c40e581ca17a4890926928562f3a080c45f0a9206ac2c6964901962f7c08080e521fa0e7c6fd95028203032c22f8549035616345ef964f0a6a25cc1cf899d2a06078ca12837e81ff016470c80ff02a604045f58bb917de13543ad81df09a5040607f8e1902a604040f089471766079c37a81dd172645cc0a188cf1096215c44090c12b822704a8a410181fe192437a810109a6070c80a41e5aa5a099c81c41e38e46446203dc72300f507860f38bb30b8a2f020e1c70d11923de484b40ff80b238640e3810101fd06ee38481c281ff06ec18685490356007407f8b7f042e0cbc18e8333161220ac14a88f1254e13fc468858d0ff61154a9a8c2e81ff15240d59507003a06ec186864903c21bb42d080ff11a232844498c792a5907862a481ab2a0e00740dd80ff195506ee18685490356541c00e81e10c3a1bd40dd81e707061c3c0ee821083c30c3400e880f03c500762a481ab2a0e02c434c801d03c23974230804683c70c3432482f30cea15240d5950726762d3c46888cf11921c3c0f1888d0a5a07740f241c38ce6174cabf85b503aa0d7c22641019c32077c02c40ff861a03fc4ea8b7f1a1a274c0f382172c6a234446787fb1096220400190c1189a3fdca8a80fd02020d1c2e589b50bb2175c1658d01283e06f40e8957915821f8c58440ffac6a233c4258881044a08640ee80ff0e1613547fb8c4d0eb64e642e58347249233ea07fc2190cf258d4468888d0ff623244678649061a277c4ed8cd51a22556437a89ab01fe56a41de83bb05720aec3c187e703864104133891a844b2de4ac38b82843358d4467888111a2224c3fd888311920c3410b82190e1613547fb875b2732172c61493bd2d05086610b86490e86277c4ed8d11186656a4a4a82b905760edc1d987830fce070c85985851a0a4e1c58641c3936a175468281c3270e2bcc58642118cde2dcc5978593196211fc26a86551c2a2dac8388d2105da4e1c07e82cb1c0a2a8a0f1c01d03c507963248743125a24ac5ba8b310dea56a415c82bb05da52541db83b30f0a1e0c3f887e703ca410448d81f303ad07964da85d516da070c9c386511549078e30e830d0ffe078c0f38b590dda32c417c8cbc83c7192417981e2803b15240d5950729fa0f5c00e80f703c9078e38785e316b502ae055872306de4464a7881e300c9077e39185490356541c16982d5223207a40f18461022a0f1c0ef41c782a638620ddc66f1699054e151812993b21c6488a8211266d01ee55f822480b301ec28b807b1c32592402c40a3896633c494d40599c3201ec02c912b0146) (q (ReplayFast.packedGroup 6 0x10060c0938a822b16349c58185022a33321adc52b250654741ad415f8356057a1fdc32906b5059e6c981671a69057e20093fb02bd056e6c98dc302b635e20afc3fb271617040af85950b3610dc166d2c10599113e01581d38c6618ac0e944378056001431985950c56165c35c8605270637942488d5088031e941ab43fba7f60d6c49a82ca86b700ac31985950c56165c35c860516090d5e2c6853f0a6900be0ff86ea80571b7c36c873906ae0eb46f6902f005604ec3eb402ba72a0d6c36f86d90e720d5c1d6892f00560b241a48139005d0dd600283470b2a165c4b189a886b700ac19a40f1824a0682015cded06ae40bc36f86d9005604e423084fb075a1ce2015c6df0db200ac078833280571b7c36c873906ae0eb420083fb005600141a3863b0c565b041fe835b045a00141a3863b0c565b044d3435b925e0d5c1ad80050b2a13dc21b8cb680570d5c31985950c56165c35c8897005640bc3fe402b86ae18cc31586b9115200ac2008375089d100631985950c56165c4dc820d0d72225a1fdc35b06ae10042cb8599205e2acc1fd80051b26377c6ce8d531af236f40fd87b7285111861ab845b8ae237d2200c357075a18cc31586b906ea00ac84d840111520d5c227c35b0b2e16642b184ef0ae22acc55380050052363c6dc8d4f024e20821fdc3fb13962a9a015c02b1b0a03246be443792060d34479437586ea25340fc8d9687f700e40198d3681e303c439c435b86ae0d6c1fd83a9205e13ec217c13527150fee411902f06ae0fec09c83ad06b613ea200d02f09f50fee1ab86330b2a18ac2cb876b0596225c4dc86b8876f128c21b4375929a36aa1adc35709de0af62b181e482bf38046a08d6702be350a0b0cd2906ea34940b08d668557158c2a28058850b007419740138026014c08242519a2a362a117c2d506920b4439195f483930a9c0dfcd9b0cb6000c6cd834905aa0b4439181c8826306a44ca85cf1331007600e817b037d0216098844f007a00141a3863b0c7a18ac155822f07fa1b4c0c28084845f119c0c286d328fd077602b80550add04ce6c98d5302ae058c6bc96c11a69007600e81bf026624d47094133803a1b7c319877b037e08bc18e831f003a0c1c0998ded139e060424741338b2a165c3028133126e2d840f3932d03ba2bfc3838750845f007449c8332837f4e2c00ec01d00fa0ca40bb8d7b1b6236fc4e8817b1ac9061e16a859105a101f603e87251a7612ec16a407d803a01f4041c17b185501f600e807d06520c7c18e8307030e14c470c817b0aaa13e4041930f09d206fc296868109fa1c1416a4187803a05ec1948dd281073ad474a8f1113a23c0203ec177003b0c7c86c8083003a094415e807d063e0c74117850d12f60ccc0c3833327ee0d6a0c3c50d056a527481785611fca4fdc1428d5d030d0a16320845b05a108be00e8251063a33f4a15859281131bb41424083803a094418f831d0a6e14e467e401d830230ac1288313030601f418f808903021b74a2c83330c86020c1fd8d590e3a40bc00e408381e610bc23081550106000c11784010c421994a6180451da2223c1db44618aa2155470c89c70e3a018497a442f8cbe10bc0aa86210d5a5432217c51911d21182044c18104a2060c15e807d063e0c7499e86d3066602243a7842e811338dc7898e971da2397c77084c50112047ca6a88050f7e4c5c6a28405093e1582217c0450da6060428c85510aaa38646d7871d15c6356409c850110262b241c28f13085e507c090812b1d190ede71b8f131ec2162c7b54251863a12b4a15831f0b5e273c19996c104a2061c1f98d2f1c3212d41db45af895a190c4c244ad8af212b4af145918e465604165407d80fa18e431f86310dfa0cca256c31f28b1020615a86390c6232dc2fe86b3074657ea03ec08106260c74256859100fa164e9fb81868b2318e431f86310a22201a256c31f010251642bc407d830a01f2040c08119f908be25689e4810318e431f863106260c740408181045e0cca2c5c02315410ede65c83b72d79157e9fb8c2a836f06dc165427b85a206e631f820704f606e432081ec8ab32c0c7f4452d89a2372a286c50f0a61100606f841f080236ba262cf131dc23a5c768811f0fd1123e69a8d9302b235e21ebc0db056d05a69f88d251b0205a46a1422385a24a3c0f64017802e004400a822319e90f3e6ff83d7079e39c2235c3ef08e111961f78de288c3197cade445b840e0a040f6444d9376053401044438e0e4d9c398443d83ee01a2217c1fb04063b92203c0c728d5100e2038403085e5b04784442f91423af2203cebd02ca39d2201cea31d790fdea5483d286b70b441ad818687af157c0af8e9e87a7269467b8e1702d239c21e7c15b1cd10f2e7428eb702be3ca21e3c1210f790ed61da8efe876f15949728eb4876b3bf47278efb086e3a82156c6312209035e06b80e105590ece2de860a872f1caca234383a09633946e84001806a1f743f087bf00021e6200dd50702361c9400d41179b7616f45b4401b88d6006c66e811702a90df62f98a3686eb34a46c0436fa73e006a1b0c39d08f1038606b80e107ed0d5634695fe868b1e6c1a0c7c518cd0cae38885ea85db0bb45f98445187d0bb621f92ae85af10fc47242bf88e23c82142c5d3202e40fc1424283887e25b2136c2a90b9a22ec30a969a84c7) (ReplayFast.packedGroup 6 0x5e0ef8573002e01ac0a68a6f04422a5cb0e916d14c10256afc88a280d7077c035845f08da11bc2b99109206257ac0878cb680d740bc00b81df0ac601ac292845503ca29ac52a8a7119be2912035c06b057a0c8c3a181df0ae60884997816911a2233c449884b1102025452e81d303ce1bd423f84d5218254546f382032b9e22ca04ac4350cea31e4355406b857a077c2b983230ac6088499788d1119e20d4449884b11022444520891314c62a540b38a9909aa54542f385e521823b3c09384470341005e0a4850503be15cc21a8017153614d422a84690606294454983b920ae21a4435883f112623842088c8506be2a5c257873f14c2172c1b38a8d066617cc14a8a850c8e1aa200bc14903be15cc12683d107de158c7698f651c7204b405f809503364f8432b87df265e437c4648091211601ac2854005800a005a03ec00500f9038600280e081af001406b433d800a0cf225dc0051b6512d60028d3a8493001412443a7800a0e9a1efc00507bd0f9e00283e6895b001464a448f800a3152229c00508a50b6600282d8850f00141434467800a16b2230c0052be1116e0028fe4889f0014a70407f800a01fa226c0052939105e002841684fb001413e4441800a50d221bc00511d110be002931c885b00149864401800a25ea1aec0050dd10d5e324966a8293077c126846908aa15cc2b181490a0a158c00d81e4829314140f2923d02910936282853483bf0d5c292814d03be29bc126852514e216342a48545148a29541ae8a6d06c60a921aeca7101962f2453541df849a05341ab923903be28b494e858d15362a5c3838481086e57cc50b83252bde10ba181c6830cea285caf98a9283bf48e40a683570606163424086f506ba481c21695f30a8a077c0b485492bde293a1aec545145e2a6424086f514c61c2c26a842d0a92294c82b884510d60d9c4698a8f10020d72181d239029a0d5c2c683030196151424086f5080228a452e870f0a92293482b95ef10d60c944698a1310020ccc14f89fa880319249d990610a92290a181ca2f08022a5432f83032be64f0c5438afb14322a3c32782170cfe1d1c2a4894514a510063248549080110de54b8a9b1526321446d905b20ae10be2a48a50885b10b47c5854502d110b654a85490c924eac527920714a5100662b8a528697172c22041f39102192437a86732a5a2dbc3ad95730ba607cc01b84e707f61a92126c54b0b19053681782bc82931304001831306963e44900814906de053412643fb81921baa1b6c8d1111a56940b7401b803642020b7c16f11550d4619b836c849b09342438c1b0c620d444a885aa87c719d433d8d0a86eb0ec45f28439105e20ec20943318ede42b43878a5a8647192432a8a3a85d729ac0f38a930b8a2972166c30d061e2ada147c5630a8a0792145d02d22e5097e32b865513d909369cf844c846b2fb41848b0a843b176cb5d41df94560c9450a41dda07e554a0e9c1e714762a4c0a18a5c82d31c1c12f416795322a6c53181431481058633a86811499057e129951c82b7138c5e5413382b24ba2098c0871b8104560908a72810b0c746cf405387c636d2027c029009d0146019824c807700ec19140438172270a01dc61b0c3100ae0d58cf280230a2c10e400d8cae169a002cded00561b7c373800500ae00ec008803f001a056c2bf930b05d605dc021928328a6338a021c005001a1b9c36f815b0afe00ac02b930b05d605dc098801d0982370c6e3823505d235e2006c00500a6015c01580430a0602149418005008604cc02880111fba003408a4085800a010c042813282b7001453a802b03ba010401f803d0b2e37a46b1896713c2375a099c02b03ba010401e86df0dce16542cb82eb19da357c4ba896b12de173c6f840858262001400880851a8e0032098c005005616542cb890f1216240c48381150dda480c38485cf099e41ea006c043000a014c028805500ae00ac31e801d02c23e44006411594ea00ac0ee8041007a16542cb88ff1216240c48385cf14450036288800c810b010c015800503ba015c227801d010a50040998330810b00ac0ee8041007a16542cb8a75278e25a40988a22808700ac00281dd008200fc01e86df0dce165c02182eb010a15f46af842c810b001402186e70dbe0bac02980570056077a021c02b000a0774020803f00ae16542cd85710ae625240218937010a0dd46fc8dc32582059c9c140858ae600ac00281dd0ae2015c4a48043126e010401f893506e9010e53a802b03ba010401e85950b2e25c44d789bf136a288a002cdf507f6010c31586d90eca057c21b815b005605a408a89d708b6001445f802b13ae00142ca859b258200ac69c93d703ce02149c5415f886e010c2ca859b06924b04200816082b7116c22780430c561b643b281690086057c0ad416980860b22099c5950b360b340b44043886e0ca421b81150056007422d804303a6275c49a8005805600141a3859527ae258c541404388b6074c0218437022a00ac00e813305660a3c230842f18d9118601580050b2e4f5c5458d530922368a0e9c115005600740e9845b80561b7c2ca85970c0a0a3c169443786660fee36f898082bf045489b815e86b7134c4fc830b1519057e3d286d2822b04542b98df4826700ac09993d4822b116c0af81150c561b641fd8764822b057c2c6835b022a))))) (q (q (q (ReplayFast.packedGroup 6 0x1984002405184260a6c691403380ce00cc05f802300a20682021c26b0085093e27785430b11057e2688cea81c313bc12540d781ae03840af423b8cae462ca6c823a849b092c91d4221a016316a108c67306c90716376870729ad03e607c856303ca28ca0c0c0170b0d03e6519824f181a06042f68b89061a300c07c813d2cde2fcc0e28abd063a084460782a50472302a108d6a90aae08420e2c24f181a195c0c080f9027a59bc5f98a330bda2e2418692a511a223244498f79038a303c17c82a5215a2ca46058319180d07160c08c032d52155c604924323e20884b3d40f9830203e4af28c0e82d71a3c16140f9946606042f68b8902d62af410a824f181a0c3495288c901f211dc5f982f70d021b2c27e416b9466093c60681810bda2e24186874f18060c740e28f271d5614540b5844f2d522ca47e48c0e82d728cc18e824f181a06042f68b89061a300c0e28eab1e4e144c60487a9119211dc108926516521f640b58c0e84230bb415f41c58aaa071417684711d4a1b4c78f41819466093c6068c010a660aac0c08b89061a0a3455e831d1e4e09340e28c0b04223022146c30d1fae085414682f710d60dda0c0c24f0a6628cc60684c10626489c1b79201157a0c3c7938181045d0aae519813d027e13045c4424d849a2e24260831302ee0cba126cd6d1466093c600813f181a14cc1268d73063a12ec55e847d1c0509462af82c8849f093c7e98abc849f468c604822d181628cc118926b063e29f43148c050bb63f145c4830906923cb4381860f0f3a1812110cc0b0ba6301a07cc2e301f2158c02c8a3281f328cc0078c031ca2303c27c8db701f2303411089791651088660586f11ca2303c03d956b188e301c1af94510cf6148460291810b9650ec70e8d0281f339446078555129e1d4c337966f0a6e06c459480f9079a38820f0d0ad2659066eb148a5e82b721ac3c8885b279615ac2b38d91213900ee8178149025a285c1168a15033600ec5068a0909b6468c9c382aa825b056c505814914324d54096419b829228640ad8a0b26aa066c50a822d142e04b69dc812c833727a40cd8a1303c2468c50b41e19406052450c870702b6282c9aa830b054a195c9dc93af140e282433d855b06f228420cdc14914324d5464288db0f16066c80b8a168337052450c8c8513d219340cd8a0f0bb60c7c60e419b8292286401d8a0d02b6282c64288dd1102212c38386630dfe24120adc149143200ec5068a030336056c50981e113d20c2c50b822d2bbe285450284531412136c5e541e182b6284c0a48a1926aa078450a822d142e1d8c2298a0883c3056c5098149143200ec506870718464e1c22981bd141e282426d804682b7066c18381e1142e2d9c0ad8a0483c3066c1838a03061627a40e4c08505924fdc117419b8336052450c8221142a3de42e48a07079215540e48a13099a23ac8568a110e46130c0f0911900c908860e48a1303363de40a48a1900764d54475822d142e5324507864f205e28242f0913d0cf6281c5089391049e1b6c0d841c983363de40a48a1915a604b20cdc8c924e6285c0ad95df1409056e1168a15237e00ec0a48a1902b628320a4d5e50a2e00ec5068a0b142658a450484d11ca2281c21f8862807700ec096d02f141100ee01d84d7143100ee0d5937b14064d54475870f276e4ed4505812d1426192433a803b142a4ebc183830b1b4a27a49c38a0e807700ec110412da76a282c9db81ab093e4dec5019355019656ac50a8a050392281c22f814903362f7c096818683931954387874907621a042e48f3b1be64ebc17388de80130484a108271100a1efc3d9800918cd07160e281c906aa19840bd82af23fa08ba11ac2cd046907260e2817b03920cb20e2c3f7038a4cf4128853917ed0946147828512120c0c29941c5851e0a1448481c5079e14ca0e2c3f7287a433c1478285088e09445fb80030e3212ecab4848f05a61cf40e285f4888f0a3c6b6828487ef111c1478285079e0fda223c28f050a242429983f79ada2eba1e7c53f050a0c0e3a7850f0975067e88a81b5033d0af60b48a630e162a62051c0a315110aae50c8a0f1426096450a424d861a04fc75441df89da13c465b41d38dda42420e7c3ad0c5e177a0cdc135136213fc43c83ad0c5d04e62b88016825b1d3c09c82d925ea123c68f862f0a4504a600b84f509ee2174094403b8e321d3c16c91150ce210740e7401b97624c8200bc017234600ec00b852b0a4e066c5358a35025a08b4536801b14aa11fc26a917514fa299a0b3d30314d104b6293852b146a29ac8178a5508fe08b453684d522ea45bc533403b89ae066c00b852b0a4e48e401d801b025a08b40a4816703a628f44388a3083a705a47df886b11c253ecb2490e082cf287c8c88a1c825b0524520812d1532006c3788a5314c61c2c8e484d5150e451442286ff068e0d9c2f88a8e825b1be4096414988be43c201dd2390336005c29585270292059c00d81690902074c51d8a1b147a28cc37884d516aa00ec1778f3283a7006c0e981e714ba472453e8a8083a7006c0b486752c19006e2a2801a80eb172c2e980748293066c00b929d153214ac54a8a41029229f4543419b83360aac2b18059002e149c00d419b9f8a005a0b3c22d002d05262ed8bd0825b1c64896861f150d01ae1fb83ce802f077c00b85732609) (ReplayFast.packedGroup 6 0x5421a80dd00ca2bb4774828904e2248c48f85510ab62484431891c802b3c140bb817d0032000400a80410b490056782817d1dfe0aac74781771d4203ac7278efd05da00543e2802d98ce3bc200cc3a9074a0e7c1da40158f5a2094a20942d06b2387c77f80d91df50026774828904e2247a000c0011d42075c18c400180023aec1558e8f01d6005478282ab1d1e3bc4090849f02161f1c3fa804f03de017c02d806302fa12c47278ef7001244e4106887b1dae3ba4138893a802b000475d82ab1d1e03ac02f805b1de207bc031801500120bfc89c401580023aec1558e8f01d6001c77881ef00c64c2c3938009a88a3a3a000c009000200541f78f02802b00b472780451de204ac0048001027a013c0f7805b000e3bfc0348e1900aa127c0188fdd1e06321c00a83f30032506401940699dfe001c2b28f051e0212c43fe4055800204f40038e1927123c0c7e985308067217c78092d3139900c624f80b921c603ea016c19100120004027805b1b6250ac3368031005a4fac2138249066900c61f48f02805b02c402780631b6210b4217869320ea0e0200cc3ef07e63bfc2038efa801300041e8813d1de2387c0048ebb1bfa04ac016400985ce387c000804f1de207bc72780191d760aac747812101d60024182834080130aac7478121016e002477f838f072a3bec78087cf080a474c2588f048013002477d83eb1e050026004828c8033393c0228e1f00020f440278ef103de017c02d8007025604cc9f08031080a10ec77f83610cbe2eec7ff8efb07260e447838f010aee3c12000c04f1de2016c031800700aa011472780c1000211cc20c8f0480033aec05c812b027a07bc02f805b00c63bfc03480190132000400a840525aa1eac3cc8025020a39ca00ccebb1c3e37f401940019d76027c04c801906f6127c00080fb9d1e12fc7824001817204ac07593db00021f1499492fd1de6095476b40c180aa393c022804f1de207bc02d8063000e36c41558e8f024203ac0608e1f0132006407d8eff15e204341bd849f02161f14a3582c2821b3bfc5788ef105563a3c0908e4f080a1f3a07dca791bc6106c14340c19de20aac747812100b6001c02781ef00c6008c05b80c11dfe11cc202945128823bec3d58009051a1e62060c0b700463bc41558e8f0242013c0f7834500d30e3c1614055809e3bc40f7805f000e50f41f08e1f1dfe008c06080551d760aac7478035024203ac63387c70f8a2034a35879b05be3bec1ca8727298a3c0202ac04f000e0f8477f943d1c3e07bc78281851d1e0684a2f404f80c63bf4027810d1d42015475d8ef105563a3c07580fb0f8a1eb40348e1f1e06001c6d889c900ce393ca168efe80d3043475080231de23bf402a8ebb05563a3c07580fb0f8a0484027805b00c6001c03480c1016e11cc72784211e0901a601c81ef00b6018c00380690f363c1c1c5838707123c0477d8eff2b9217fc23d40fb8556319c7474055821a3bf401c8ef103de04ac0c18e1f224e008c05f80551dfe0e24850405580c6015402d805f03de3bc477e804f021a3a840c18e1f224e03ec727800729423c1207dc0bf004604ac00383031dfe11cc07d840528c23c1a181c389006503ee01c800708e611ec202910725aa1eac3cc80fb070e3c04a628efa83073c0c181810d00b6015403180071b62019c1c18eff1c3215940c14303809e001c297410d869e3bf408681d71d750436747800706063bc4747812103de2104086434f85560c664d18eba809f013c7814303893e128c0c1c7fd1e01013e77e80391de207bc0278e1f0046060c75d82ab1d1e04841818eff01820e243cd81d70f8a3a840758c6686073bc40c18ebb05563a3c090804f1c3e008c77e83eb1df6075c75080eb060602dc1738e4e86070e1c01c81ef000e1e6c3e292fb02163c0424f87fc83af05dc7824183809e387c01183d11dfa00e477881ef00be04ac05f81831dfe0fac77d838700623a8497a8e730f4609920c1cefd00720e2401887c91d421e9c0eb94410306393a0ebc183131d013e1e88efd00723bc40f783ef07e63bfc77d838f00520c0c75d812b018e075c02787871dae10144c787b3041a08149f58ee9093a09840ed43039dfa3bc41558e8f02420bb402782e715e10bb64c782e782fa3c120ebcefd066e00a41c780391de207bc02f805b00c604ac0638b9f0f0e1fbc3d9834f1e0e21ec77481af009e10144c793eb04c2075a027c039071e00a40f787871052017c031800728920e6c02789b283af07bc0eb40d9800e11d498a868b01b1060e0c18f048013017c03180dd10f63ba41558e8f05ce03ac75081751c9e002477b42e785563a3c09081ef1082042215fc7fd1a66140a155c17b1e0900f61d5887a800f001c7814013840601a2003c00705ce3c02003c0071d1e00f426782ab002d001e08382bf1e06001c77f85730afa541400b400785da001c15f8f030026005a0ccc7b10331001e0038f0105db3c0c173c5711e09001e73982bf1d76031c21a8f030ac6133c1ca858d05ce3a840c180171c9e010477e898f000d0b9e2678e73018e518c0ab87dd21c61e9c24f84a32d7e3bf4166d41523a6393c578840525a90b0ea288efa857f3c0c155c5751e090a361c98f0683430e541c4838f1e023bf477d84250962474a06ccdb101b20fb414340679a8e273c9788465000b)) (q (ReplayFast.packedGroup 6 0x96c0178a6113e2445412c81eb14ae296c0a3836d2c61011e913825914ae011c50f867504b600bc53089f1061653bc4cf423994ae096452e91a314c21c1c8fd8a548433202c53140fb8a9606ac10c8588808f172c2e9930314b500be0238a5f063a4e1c9008a590c8e00bc2ed80fa808f0c7411c402f84b6298432486750eda23ec47e8a5f057a176c61183570d4e06f4064804717ce0e54017425b943e0c7c12c82c91b5203f47e9901b208a27c452a8faf01f2085412d8a5884b305a446d878b11be099401d825904e10996132816911b61e2c1368271a6762982136c325045a297c0b488df112620d49a980f90c964d5cb2285cb0ba6296452d9181068e5a14a288cb3148505a65ab816900760c94132d239143d05a633a8331212e07ac88a816884b3099452d825911264d5c9a980f884cb224c9a99303110a03e212cc5d3045a297a113c581002d065602f8a5283270eec1de8782811b00ec001902f162a089c1368b1909b61c2c0c98b2323462c7c0468b25212e096446e8b1b109622043318cae811b089c1368b1903262c8c8d18b1f000640bc58a84db250a092c9a98a9d011a2c420c9c26504da2c6411386ed205e2c5426d870b1232245c2b585670326065413888cf11021cc415482032add09c60c8822706c64aa2132c26d1632089c376902f162a21d443988810f160aa4901881b0b96099458d426d8ac640bc13842659c7e2a72113c227205e2c52113cb2104ca00ec5908227164a0a1c58c8bc9163e0a34953920304d90a3638788cf1192215c7bc89bd215a0d7c17d42878ac609c49268b2084e3016401d426d9636115c54e4227844e2f8c5894227844e2c5c82b886b11a6145c58f933b04cb08b4591403f807e052a12dc69f109a2fea047c64b118e1e4c047855284ab081416842498e4a12d211bc857065508a63a28236843306acb14824b002d083642982a883c31c7c16941df9126566a078c0f10afa160c74282651da103c62b18cd91d0215fc0788ecc83b74184536408b9536294c5389015119206ac045908083af1a0c60841c78dda09b200fc88b003d06064458180836b222c42e41a19116077a094c88b0251005e44580168103222c0404185911608620c1c88b0b4905de4458462828f222c493414591160f7a09cc88b05f900ae445802a8267222c3b0412d9116339a086c88b198d04164458cba8043222c010406591160192028c64d00a103ee2d188a681b3102c78e406b80d61cd2060c28f050902a633a8d08814b1db456981e0813f3d941638f4c81331dcc725406989061292031c65705e604b202fc6772cd9016e38d91da80af1c1c9c78e4a80ab1b9416c82ca809f0cfc90c404b837a08ea020c21506162354178403f85823652019c53d0a3e147431b86e126c500c62688f50805b1a2422d401f8aea04e200cc84b081100561f983c08017172c2678a2680130484a0f40078f622ac2000c33305563a3c78281771d4203ac00a82ab1d1e3c140be81771d423bdc004800b1dd20064780813b1c9e09c4144849f00da0004003940f184e02a405a8af11c3e101412d8eff1dfa0ea423c89dd06ce108c73589288033393c138849f0246128c96b8efd0f8e1f143fa87ad281e012c57881db1dfe16c4a5d400b803e002c0188f008017007c0058009093e0aac7478f0502ee3a84075817d0246128c77e81eb02120e043e287ad0031007e005826100120aac7478f0502ee3a84075817d1c9e007c780812309463bf41ce8eff15e2516a00fcf0502fa05dc7508e4f05563a3c07583a9073e3bfc77e942d002b1eac3e1802c80173c140be8e4f02ee3a84000800b1e02007c0f685b100620ea41d2839f002900c6004849f000e245200fc00b1e02002424f82ab1d1e3c140bb8ea101d605f47278035000e007c0d681b51dae009c0f48ab31dfa245403683a9074a3bfc77d942d066e461a00acefd1dfe3bec19b836a80173c140bb8ea105563a3c075812328ba002424f82ab1d1e128c77e800b1e0e048c78281771d4205f472780011b621eb400c91d31df600541ce8eff1a5a0b6a00ac01503da0dec1a186408033393c202841925aa2bc477f4015803e07a41bf400b87420ecc2de81c68013000478281771d420aac74780eb002a3c0454887c50f5a05f472780091dfe50b477e804115e23bdc03694311dd2503c130800b0b4a0e841b88f070bf24ab476b400b9e0a05dc75082ab1d1e03ac00a8f011522002477f817d1c9e1f143d6806d15e202942028ef728623ba4a168efd02460b3477d82db00160e846968f06801736c41bd8381068616fc25a40099e0a3bdc0be8e4f0032002c01f80088017002c00085a4801700641558e8f1e0a05dc75080eb002a3c0454887c5104a1f043e6817d1c9e01b477b80350002001c6d8838507560e8c1ce8efb1dfa00a419b835906a2002c20285b1093a06b44c485610a0a05140a382e9266e01f4779401985563a3c78281771d4203ac00a8f0115221f1441287ad02fa393c03680350002001c2ad801900ae0e141d583a3073a3bec77e8029066e0d4400585b1093a06b40f684c904c2121c61382291c3e43342358f0280333c142a880dd05563a3c0bb8ea101d6005478081231dee05f47278001034616945768ee9051209c449088eb027e0c9a00acf0502ee3bdc0be8e4f0002001c267813b0032) (q (ReplayFast.packedGroup 6 0xc602180f100662a6c0478a9700221ed410d80ff205e192c115808f008603c454b80110cee00cc54d83d10f6a1a74aa08a85029227fc51680990076086c530948300622a34aa394de82932a6c0a4867711be224c35285cb1c7d03c6021869d04560f44078813988e2205a078c64b002219dc11580e1a376234444994ef0d55023e0198043002208ac0478a9b0e860ec433b864b2376177407088d1150e172c41a88930df6525c1ee86ab068e34fc50082332aba1074547408f8086004411580f102d204e45378869076219dc41f8413112612040e586c7011d05a607887450e4e00441d886770456192c83285dd01c246ec53385cb11a220d4449949707ba1aac1a382210466557420e8a6881e303c4008913d205e05a40234149a27a40bc53040f18086004411588df11b620d482d878b237604e407884850e2e1d3c62d8669150904e682b8a6e81e323843c888db0f16237c449883f008600441d886770456192c1e8869d0d4a46ec2e58a6104de2c742088a8d04360d7c38a80310a7e171c0f481388067010c01983d10a6e007c98240e18c9607748dd403384560f4434e81910292010c0198a970e261d34008822b01c219dc32583d10d3a3d64b3f84412c020d1cae894970df620dc39b88ad273900ce0a480110cee08ac32583d101e246ec37a88d1106a224c5f286a5068e172c114803314da45ac0cd40338d3a3d6401996192cfe092c97a96008453038439f422194da299c53b89f282930044115864b07a21a743938149044211c40a582c1182a18b47a88a6923de13e2110c0110086052432593050a86092c7b084d514c2315c52a414984560f4434e8191008608ac29e8149081e58648f8824b2c0a296a0a4d61914c2092cb02406fab8a0522021c80b063e08b43a980110cee08ac32582391532088410d824315065ab4114834d105e20d441b83751ef221dc456806f0eea58cc3b3805f09ca010a121c75304360b5c52f83b10cee0f4472a83d90a5e21dc4309632844352442938a6d1f5e415c1108a82847308ac1e8869d04724d94018c031003e3d6a11cc75300220ec433b822b043608e41ec88770582159a11cc75304360044ae387b5150d06462388f5881e30f4434e847104563d62018c47117b2089a008c03114a209740188a510456192c1e881910472294c12d8a1d048627bc335801100760c94725933111be292441a88930dfe1aac35282950b96174c1908fb714960d1c39183db010e27d4a664011848627bc11c8a5300622944115864b07a203c4b3588a720560c8414f962f04b20042121c23904b6287452981910456192c04c803b01e2090cb354099864a0a6c04c425b8472294c383803114a208ac325920113de0c5c244829b015109660ea957f149508e6018880b14a106460188a510cea096a018c031149e1d4c11583d10d3a08e42388a472446234c3c882592c9a15b42b382650322133c299871c847300c452782590a9608e212cc031149e4c1411cca530456192c91c8a1d047200ec078966b114e22943c58f81060e0c2c1a485a313de074452442398062293c11582f9064a27bc9989387149103c62e585d32606292a018c22b0472294c01880f109de46ec46888932b4a0d5a078ca43006208e4529867511ee23d4115864b04b20d5c35585cb04020a5439f84cf23761bd423f898b119e2924425920f092e0d1c1c980fd14ee03c414e89ee84b322943c584c70ebd00c63a983d10a6e00c41e8869d08e208ac7ab4239a48600c63a9822b07a21a7412c8265093e08e429e824b08e2291c29b803084730964132823914a509962a88a4284b3485c522422b87a21f6c21c822b14a6152c21c822b260a294a115c259237610e41328a4f04562322132c43904b208e452183d10fb61c5c277873f0b961cec13986fb1491096621c8a5104b209761168a4e84b310e4528825904b7202c52942598872294412c8a450cea5b1a12cc3d120361f6a11ccbbd237505a683b8168843736a453d42198c824c0c259865d00f60d0ca6e41eb81ae107c235416f82de11fc37684db0e164054467884b10ae125c95b908282df195c3278a01028f4e1c5434047808e2974017851714c5011e0238a57005e298c07dc24b01f5011e0238a61028e00bc5318e511486158c52f86ed007e24fa0a3c02f049a298a023c02f043100862468020805f00bc52e91a3005e2974023865f028e0abc0b787d3221a290c52d86810e1a1dbc46d878b14c2115c0f5416f828e00bc52e804714c2287c52f816f00760c9410d88db0f164e1c0f5d20314b105be23095f30471051e4f88a1f14c20c2c031802f14ba011c32f95f3028e297c3768239231623247bc85c902ee290a0a3c30b00c60a9c87a86010c06060c199404794c200bc52e8a1f01f2011c52c86f303d600ec12c89f10616462c468888d028e444c52d825d02dd051e52f81470cf653cc52d4259805e297407c81eb00760a84330868d063a54220f5c04714b21bcc0178a5d143e0c9417c89f10cc20abc0f58a5f221a132c52d41eb943e0c940238a590de60a2c10d4047805e297402386830cf600ecadc8a5a808f00bc52e8a1f008e17ec52f81eb00760be49a489f083d7051c64489f0828f19541859480808f196c02390f50075011e17c8e3f13e100be023803b143e096c0178d7714c1011e50f804714be) (ReplayFast.packedGroup 6 0x11340d840b980ba13e4242874f097212d205bc8391ed223e421b40b58f720c42054c0170b1d02463f180910481026e2e580938b0a00ea047c5492c3d022e26b8032810b134441e40838a4a146a040ca3f00222a4a029c0531b0d01ce377881e80db15f4113406b865a004c19740678e3219c2032c74712b1017638c94c90ce1004e00980832609004e033832900260a540d1806b000601b416882d526f24cdc1a481d50dc21c8c0dc85f9054e0a7c13f828100ca08d4029805d00e6134c2e9957f2056229c46e87f315a619343248adc80e70c341848add16022b4c829957e80db000c194939f244e48048f9854106920f5c040893280d7019c19481fd0fca01b40358faf251a366a036d39f1f2a088a035c06703fa060c0d58033065201ac0368085045d01b60fe832901b606fc15b406b80ce0b440ea832900260a54153829f2536361c4c8806b06b635fc33a9379266e1c340238ad30152237c222888d123655fc2e594af147901ae194834880cb0ca47d7820b1fe60a4c032406786523682032c329250a429c1eb405d92a62aec1868b0e80a7014c1868309160d014e55a830f17d101362ed86750c9e1c1c90181112d7634ac0e988d1119e0e440fc889311020d5c1fd8d7480531c1c19288cd256100560fa81af0282221a009c0291b8a05f472980bd016e02ec7918e251de6004c2bd8f2901ae1ab40f54013805205f472980bd1e4602d400980151e52160402940299e12005400995e700523c94268804d1e460e540828e911cf2038c01280d3078d01360148563086a004c79280151cf2579c2488f2907d603344284029805201340098f25020a3a4400a8e7901c63ca4275805d058101360098f25020a3a4400a8e7901c604740268f0902161f1c40684e705b900a60098f25020a3a442518f1d093e0054af384d5005202fc0d440299e56007c7944013820a3a4400a8e79023a004c2b180291d8201cc0cc80130052005439a805d803e3caa014c149002700a40828e91002a39e402e839f075a3c74a018f2d1e46041474880151cf2047401287c51e5601940098f0880cb031c05e81c11d8101760828e91002a39e4071811d00ba04ec48a8503093e1c9c08587c7101a3c2408a8eeb011600040ff82e080bb0194756801500ba1cd47958003027101760148f231d82031c02e40659d82005473c815700523c8c063810502063a42014cf29075200a40338ec10276037415f806480cf00a475683a900ce041474880b90205019e75680151cf2371403383ca80530ea400a802900d604ec06e8065058a0cb2014c029093e005473c81050ba23a42014c4f900521be4484915f1e6a0da202ec1051d2200540038e7880533caca2c8f28802b0cbc0b481051d2203ac00a809b021100563e3880d00523c9419780151e46037409b83a900ca07bc0828e910136059c961872705be3c22014c32f03b200a405d8ef3002a3c8c1978137025a3cb43e3880d29723c22014c06d020a3a4409187c50f5a1f04075832f002a3c8c06e8137006a503c130805d1de604b479692ad1db2082c03283a3073a3c6c78e8029066e023c21e87850b623bac0d681ec80bb041474881230f5a0cbc00a8f2301ba04dc01a82691dd600f4796839904024ab4a0883051db23c6c0e68e24802b059c19781051d2206447568015016a036c06780d50002394c712805d1e4a048c1ca80d9080a102c78e91d31e3603c43e087c521be1eb41828093052e503a078c1911d5a017479281051d22048c96b40d9820a265c748405d865e005402e8dc501e23ca200ac167065e371400a8f29263e15fc07a84bb09f100567928395020a3a4401a80d90246005471287c90f7e064496b8eac802b03641978f291e4a0414748812303223ab407580151e36066c72982db28b9066e197817d82fa3caa06ccf291e4a0644756832f026e041474881ef01b2389400a8f1b03363cb465a8f1d076e076679581c182fa394a0cdc2031e1103660f7832f020a3a44792812303223ab407581371e5605f47298f09072e3cb46e48cb501b103c609b857f01e10646a69832e82d3534c7564167865e371498f80f5049104e6a2c8511109d03c607882d8818b0ea46f04073818e01cc79140bfa3a640047bd92eb266a38ba05cc0bf02723892039c0c5017e02e40b38ef31c4a394c22a807282cf371406280bf01723bcc7128e53287a4fac1f283f104f9019e0338bbe80a7579c02983a307d624c42399451086505262bf8f28820b3cac0bd832e81a73c240fd81051db103367d78536813704847844073a56608c403980cd1b8a026c12282531db2105c9f583c504c20a8413f8f2d077e034c7758f1b1e3a06bc0e092ed03b104e66e280c7018a02e47918ef31ca650f4a15866d07ca091420b827d27d504167848dc503ea07fc1018eeb1de63cb497983a681f72d7c5a28b5917922d72047d2fb0862023a078c54f09f5023e2518d308117081c082407d859e0b62021c74d00fa0942019d02f1c3100c6b1480fa802308ac00880430066023c01880f10d3a192c1e88149153229c4376916b14c6022c09c4149845600440218033011e00c4078906514da052401d816906ae172c2e98166829300c4008822b008600cc04780f120ca29b40a48169860222920a4d06504ea0d5c3998a670b9638fc4f940f18cee2a6c54b96c714dd)))) (q (q (ReplayFast.packedGroup 6 0x11c03a802f095a03c4027858513d5024e35a90c0805f28bc3838675110223bc47686ed00ea074c820966b081a1cba015c70726fa005e8fd8a20802b05543788015205e056a00ac01502ae174c33a83af041a053c01985492092237c4468893240206ec049815c802b0b8c2e9801500660834817802e802b00540c88647270e041200ac2e3035603642e987070cea40ac440957f0e5a07542679075002e011c45a814f0ede15240ef88de801b19d434e8649001a0054a4082e30e4e0c1c0d093870056168c53f40158c921bb446b400d8c921bb446b85d30c9219d438386ed10de40ac440957f2ac6184c0e1957303ea0e2c09780ab018607140068095060e005406494e70dd6239c8ca890081871bb4815957f03aa174c17186750e8a0b4408d804709420b9420a40ab8dda40acabf81d50ba6192417187070cea1d1468b899f05ca0b44250811b005d002611880d5027e1bb48c5864d0cf20a6c46888930d561fec05580c3119e220442b899f0bce17944898911205e011c0b880092a2905c6ae0804682d7050454a82f9145105a60ae89fb140235244f5403583ea00d209dd02f03c9033e09d816902e60be4067416982d22a6209dc169170604ec8178bc9021105a67ce87ea8213297c0f281090ac605a47ca801d227e05c20b4cb4f02e205a408492011ca2349c56d8c410d8631fa084c169176a0c340d78b4f0212232484581b119563944620959102d631fa0d8c217064a1a0c3b8416b835e05c438f816b2bb906be0b88e5118821a5c5da84012bba11f463f93a9021105c60b48cab24722ed40b888c921163de40f890ad03ae31fc64e8b4f0e9e08620b8ca5f021358d40b440f9a0b61e2c28340b3803a3d92046c171172606bc5cc810900ba2e5438386ed016602349d7864f0cae2e3c9c38aa881670c1c059902f01f102ce0d78b99021205c45c9805d172a1c1c376849f036e136c50d801f1f9a47d2046c1af17321a04341867b170e02cc0464171835e2e640848171179203e20b8c1b1170e042437a81af1732156c1bc817109a506c608486f5202e2324845905708a62e2a0d7c1b11716114c0dc8e5101f206bc5ca81b11716155c5c684db0efe2e4c40c847104963d4a0d7c1b1171625040d78b92836304240d980f9090639445c381b10a962e348a4886b11a606fc5ca81af1726250c9018b8e837f120c8a4886710ae071c96e8b7b04c506ce2ae81b183621dfc0d941b98ac606de02c8a1a836704245ca86ed172639443249169170d06c60d78779172506beb14824c82df04fc0b78a98835b480c80b8c9280431d3c01084b481ab03544c841a981aa257a040c0d50101057e06a815e834303541ad419b81aa0baa0ccc0d507c5064e06a8cf880a70354029419181aa35fa0bec0d51a9505ee06a83fe82f30354486417781aa310a0b9c0d5152d05a606a8ca882cf0354537415d81aa27fa0adc0d514c1055e06a8a2c82ab0354546414f81aa29420a4c0d5147d050606a8a92827f035454d413b81aa2e0209cc0d5194904de06a8c6e824703545be412181aa346208ec0d5161d045606a8be882270354667411181aa342a085c0d50a6d042606a8b96820b0354542410381aa14ca041c0d50a6901de1568077036500b6041802c8123405c4688893107e192421f93ab11b21b344d04035806a002201cc48310b600e443591570f220eec0c9878502b6044c3d084dd09b2512c048879503f208fa01cc039006a12aa013c02700460904473405b8e160a0c24091491b9a219c544868f00b503d607a81e681f74a4c38c8401246207845ee805481ef084c3fd83d50155025633a80950d4903d60088a3c80bf192480a88d30f222344449843f00be59ec49f856d04020e6426e965281e71c9423340f1a4de023206ec39d25f1036e06a853081b3237464240d782ee00ea06ac31f00d5033e91c8a2a81772b4c023407d8242156203cc28901ae27da024c11b02f2004c03e817b01aa033c024817300023bbc7308eb91dc602eca0786e3174501269fb807d02f2004c144817b01aa033c01d82d30dc205cc260808d222a07840d581a705920c7c0ae80491fbe01e475c8523027e03ea06bc03d097901f60bd8df702e605ec06a817900260004730826b1e2a398475c80bb281e1eac4048fe9025e049c7b2807d1d1103560bd8f3a809300748d1804881a72d1c1654025823a0092067cddb1c92099c7264025806a00944db40658902114445c88470de20b04380913100ca125c10182bb264103363868f8a81831bd48fb870f227a02f446d84090f16059493940bf919e23748f440bd908e212c7bc88cf23d102e68c78d1d03cd02de2bf8128805720cc9e981e6803f017400980c11ed2007c8d1861100ba052c00980170342079200fc0bd016e004c2bc80b7029e02fc00f85630171007e28a874f029e0a9c009805d003e13cc05b82af036e10dc02c802b029502fe00980bd016e0f4a05ec2af28565214009805d003e062a05bc0b70026017400f953e816f004ca1c80170e96004ca1c801701e6017400f80bd02fe468c298851309e602fc13d80b6817f004c00b805d029502f6009805d003e4fdc0c6401f803e0a1205cc2a706260abc0db805d003a0acc009814b017a055405c874f016d02f607b81868173017427c831323460a9c15a801302aa1d3c24280b92bd6) (ReplayFast.packedGroup 6 0x2b4c46d8f99006208f417b40318066004437a813f000e05045698191000a1d24360802d042a19d446f889515a6237442b86bf210616740758ad311c21e4446e885710961afc46184d1137a23942b58339089611240cb89ad0fbe470424a402d800e00440ae89fb17922802003c49f0022017415e803f005a001c18382c901fa11fc018804b8dea02f424b4007806600b402e849f007e004415e847f006249cc37a91f71a9a233c05e80c710ae125c0039082806300cc24f801100ba0af4002817300ca059c01888dd227a075c06b814e8063215c440958f2106055408380730fca041495b865b19b500b602e801102de00ca015d5f300760c94387815d029e05ccb5b88df11ba215c01581670e9e56fc077807707ce1354195868702a900ae3a483b904ae04140d5926901520554267836700d1005e360881c8023394428b80110e2651d47ce8017149a2a245358dcf099e48c200bc49f0499004628b8e51093e135c019801103ce293426d84f91eca155c02d8a6a8023004426b80331ca2005c3c08a4e802f004432484d700663e7472886ed0e16136c0278757119e220439685d30f02292a008ce51029e135c0198f9d02aa00440a0843f002e1c4ca3a808502cd005e0a083670cfa00cc0b984db0d290046728814f1f3a05541b3867d09ae00cc02e96a902e6059c26d8483107a181c462843506960522005c3c91f4215541e68568800b002c02e800b000a28bc01580031452092c24d400580161c6400280330016004450e802b008e1c3c3408157002e000c0658a290c922b4c46f88930dea4ebc183873902020cd2015c157000a00cc00580170252004450e8003019603cc1278a2914421f2c5174017800a06ac0194011800a00cc0058011002e02dc0474017a53a002a008c0050066002c2a38a2f08be28a433a815708aa286c191843501c1002e002803302ae28ac376800b1436195400b8a2f0e0e0044015845f145219d401793ae8057001401980110a92005c517800b1436055c51586ed000640bc02391bb0b8a26340a188cf144228942e59695079255ac314865b0cce10a401d8a2913d60cec109802f0536012a008c02b000a00cc00b8a2f0016286c0ab8a1d002228a43408a2b0e0e195437685c3060e4eba015c0050066005c517800b1436055c50e9065144214fc0088a2907621a0451587070caa1bb44f58df3275e091c18395a30075005e002808a80170014005808b145d002e0028033005a2874a8f854908aa00ec00b8a29001627ac14d81ab030240bc5ef8be1056e0002005c00b005628941839194802f001400b803280570014019802b145623bc0ab88ed009900b651587070016055c002803300a200ae00b8a288017055c51586ed001628740158e510b4228bc4648f79205e02ea015c005006628a40458017145d002e0ab8a2b000a00cc0058a29011600b4517924f1441002e0ab8a2b0dda001401985a1119200c47bc8a2f227a00ac0234005801600147288a2e801728740028a2f02ae002c51486f50f0201bc03a804680df19249d6809100de011a005c00b145628740028a2f02ae250c3bc8941144a1574510864f0de64eb4023400b943a002c5108005145e055c0df8047293200145178157145247bc04484d28017055c0058047011a1e04514408d800a145c517400b82ae1bb40028a2f0ac60b0449f8a290d12424a002c1570dea002c8fd8a21012a011c3b1847f09a247ac05e8fb9017e28a4249843510ae0d1c4de835f013a023432f83c3000a0ff44f5942b248259c446494791439027604a80470016055c37a80bf10ae26f41af91eb1f7210d43b18a2923f6288458e83f5143902560ab80950017055c001870f0e0e1c340238a2b09a6027451486492676234446988930f22002c18d8a1c801758cc005967a813b1c3426987071456000c9c8400582ae1bd40028a2b23f6288404e80470ec611fc26880bd1452124c2308347007616a43418891144902760ab8095a3f601d62298a20800b055c0028225145100160ab8005144a193c1578074800b1c1c0ab91fb14421d3c376866d0462000c04a8a1d089a001410f80bf07865a54023854d06e6061204ac56305821c1c37685c9054a594446e80bd1102323434d8bd701d202d203ac56305821c1c0ab932f03a623242e58f7916c6172450e4017819628ac3838157002e00b603a802d145d01d60408a1d26fa011cadf83c30e9e055c0658a2b0dda000c89e88dd11b6215c440878b00ea462c74d89eb144a13547fb832b0b96134c34392d080eb4df40238157019628ac18385c51442020450e913d11ba212c03a4081ab7e1a2c29d8145013901d60ab86ed01de0d1c26a847f0d6a1262028c649005e000c18391fb1442114c023913d11ba369c51286650d6a336a027c30704a100be0c983070d3a00bc0ab808106920b249fb8c2b027e005434894f30e4600ec532832511be369c028810503a20572017c307005e0044046830b13da0d249c381bd043a28e2017c193005e011c99788cf10960c1c049402f805e064c99788c91ef223444498883119e000c183825100ea0254006804f122207ca04ac72102320d740418dee80eb0c1c128884b0dda11f4aba81f3069206f4027927f0b96539c64281470351013e0068a8e805f064c0018307143646ec4bb88d1119e2894449884b0126)) (q (ReplayFast.packedGroup 6 0x1bb42d088d1112600340088295032900a6005801d001a2a62013c49f1c320034007801f001600740b740258016156c007801f003a00340128a6302de0c4c5e94025801e002c2ad801d05c60012011c00b003a003454a401f8016003c00e801f0282002c0f380230ab61c1c00e8307004a0c544fd816109f900960f386ed0016008c2a8855b0e0e0034183831d004e00946aa8ba4804b1bb43838025265a009c6aa80290cba2cf2013cc4b01ca2b92012d0ad0cf6236c9d780f90349008e005831d003a050401185550335008e0f386ed001600741838a5d13f605846cc401f8016003c00e83070066007c1898004803f19d42ad8551003e1924a4081db149d007e0b9814f0c5a059a007d02f001d0046324864d063a0472006c5172c52004418e8fdb105623c4006820f1f3a182437d849b06a6394472b922f0e26002c2ab874d00260b640bd81030fa2578c0024011862658a4008800a801b13ec39f400b8026002c0c4818d205e0c747b48025003e30ea005d02f063a00cc009800d00163da4012817f2d8238e40228131004620e4087812d004e058c7b68f1515424fdc74140279d7a3b3c5508ed4801705fcb608135018a3da4012943915aa003c14884b715920e3469e840300161b5c70b8e711c8a3b5413081270406029a012c0db02a20012006c31d0066004c0c5800d026a20e401282a70d5a1abc0138df700fd009e019801310721ac47b490fd021500960128060801b004c0c580270626004c0c580d1006640bc01681b5021a2bd488a85011072003472b402d8026062c1c2802d04fe02b475c8f151da63bbc095803703ea025c71c802302b259a2016c31d1055009e01980130562009ca0b904d005740bc00f8004804f1a2c22e81cf1071009605888f0804340bc00dc1ab1bb100560218f7e801b00340a588f1105613fc009801b15ea037c00a401b801a052c478882b09fe004c00d80159072005438e401b85a2037c15b93f715a900562aa80da80230074002400d8ac60164002c005008d002e00f82b6800f00148178046800b001c002831d0391002618e806a800f5234002c00702a6006c01080090e1e00440028749001600ec34183252562237c46d8f990f16003400a82f9019e0a6c0a4802f2b4e03da00ac15d237627b2006c16b13f5002e00d8021000a1d24005814113f6014c37a81e71476097c952847f0286233c2e5888126062a2493682bb004d002e00d80210012001c00294f30016003400a400b82e603d49d98a6d2ad601b4005401b804200240128141005605cc00a801b29e600ea00dc4d50de2002433a8005064a2994221898700ae237446d81050bce3e6400186650036336a015c021004a0504004815d0e1e001c0018191000a0a8c879803b0b96382a012c009000e0014015802505f20a8c01d40258056001c00280090e1e008437a93b3004a0a8c3a78011007605a4183833c8057001c002849f0022002438780210dea4ecc01285252a8e00ac4fd89fd001a1c8c016803b1c1e05a2016d51f29bd00ae00280090e1e11fc17c96310076233c46488571ef22b4c85680a2804b29ac4f986750c920c2c9d740218012001c002805d00420094af9803b00560be49d989f2805757cc01d870f064a4ac446e888108d205cc0f1802a804b008402e800700121c3c016808302ce072c7b48549029d008602e8009000a1d24010802d02ba05cc0a482150cb200940a7913d0762237c46e955d2b1e0552012c02100ba00b423f817309aa001c002815d042a002438786b712e602841af964900761a0c19292b111be2374401884b10ae220413c8277189a43042548ff703ee0a641c98024805b001c0048005005a0be4b24803a805b27f44f686f10286263467085cb0a5244044f740218e9e001c004870f000a57cc06584692b7e0204077803b00ee00ac1f3832505f21a1c95889fd13de13544fc823711b900260088a01027e03540048a9500ba2a64376918b119e000c010865b2d29009ea8a8ff709aa5764690402180222a1c0038009152a280406a805d1532001410a813f0dda462c4678881109640c414a8ff7189a167c11d40098022280409f80052c62001c004800300222804468889321e60a8c04d40098022280409f80d515321bb48c588cf1102002401d849f057a1a74489891129e6222454781c30e5e08445b784e109be07d414e941e800f004424f8033000e00b401082bd004e04fc06a8a99152a136c0048e07007653cc4444027805a001c00280270dea00fa013c033000e0084016800502f205cc0a08c85002a19d40c888df11ba53cc401889310ae220401d83250b0a21fc04c95c12a2a17942258034804300cc0108011027e001c0a0871915a6237442b870f0eee0b52010c031000a00b410a80070616195c8c588d10ff6009c0338011000a00fc54a89130616462c464847711a2200c3fd88d30cae0854019874900be294c010804105ea1b2c15d82b9027a445499b81d5009221fc01d949308b22a3c5389495077a00e2010c03f0616462c464908b119e212c0198749004229c424187690a122904177953b0cca2a3c60f837c80431c643a785550cd24cdc0cf848b0092008409980af031500fe185918b11923de432b870f00c61ebc56980a500f62932018c6f500621bdc08240318d8a00140168215000e004437a813f0282) (q (ReplayFast.packedGroup 5 0x22003c049031e069c0d180dd007a027c8c78108800701240d381a3002605d4001800729a60032001c00b00424a740ba804905a2075416a8723205e004c0018015002210ac36b809f02ee30f45b7810880070c740ba94d30346012416881a7007a000c00982cb001a034c1028e3d1f6e0e8c0c1400b80160084147929d0039002e147800a800b40bc91c8004802b1a7405c400780f2001a008c69d022d002635d8007802a001c0048e51002230fc82b886b11a6006a00ac00700120054b148c7c802b57940044011ac520022003c00700121c2c07d81e6800f001c268847f00221bd400a80190812005c42a8873094e15ac00f92b6802f1d0c3c58017116100663a1884710961e7c4678016802b001c268847f00221bd400a801900461024423884b108621d42538fb9023e03b40638d6a8047134495b80e7210626b442b80c726b50066268856b253221d495b8018802b004400386f5002a102400f80fd24160c1c049918503cd005600384d108fe002442388430029007e00384d108fe002400886f50812059493988cf10ae005625381071855002600880070dea002400a847f09a247dc387804b017a47ac05f8125104e3ee442b838f018e4064253833701c626b4060816524e623247bc90ad00e100568178007002200242b186f5002a31f42409189019a236c996923929e62ecc0eb8b4c802b005400885ed17660c3452e4015800e0044004927311923de481780150bda2ecc0d88b4d29e642b40b64015a05e0024008800724e623247bc908b0ac631f48568d5524ba4cb409e8015098206c45d94009801222dc5848011003e2fac2f684c119a22a5409e830f0b75007e00384d1093e004458486570dea0c2c10a880111a2233c46488d30ff6212c84587910812209c07e8347152a4f34668801f05963fcc0de8f97048230bc0438163078619941fc401b80221bd492081ad270e2b6200acb4d00f630fa003c0330276001c3e884d7152a03fc817819a802340bc008801b0246005409081390e1e008c08a94fb11ba215c4259083020e4cdc00694f903cd008e01185ed0225008e00a81210036050491c811502fa067200ac4d702721c7c07d815f0046050400a8bdd18be02cc02a84008047050400fc1e505a2158c024800e8037050400f81e7244e04e402c84db0ac6003c035801b0165007e09c94f30222489c08a8fdb222a04840ea8199028241243c788db06be0d9c82d8137279a311c089401183ca0502007c06b0017002c199400d830e0954165400b8016004c93b400b80560034005800f003a007c09f800d003e003c011800b003a00940148027002240bc6474011860e) (ReplayFast.packedGroup 1 0xa01ac000814d001d0006010929d0026002c000902f0092068c0d382d505a21c8c00180071e2a00241048cb5013e01f474c4009802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34606 : (runProg 6 (evenMask 217) (s34606,get4 s34606 0) p34606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h64 h78 h79 h90 h91 h96 h106 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u96 (R u91 (R u90 Z1421 90) 91) 96)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s34606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),(R Z4767 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z5672,Z1975,Z1975⟩,⟨Z2709,Z6736,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z218 65),Z3778,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1162,(R Z4890 u78 78),Z1162,Z1162⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5794,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 Z2820 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4025 u78 78),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R Z1497 u95 95),Z5185,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2293,Z5859,Z2293,Z2293⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4618,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1816,Z5310,Z1816,Z1816⟩,⟨Z2495,Z6310,Z2495,Z2495⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z4818 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2012,Z5696,Z2012,Z2012⟩,⟨(R u53 Z2731 53),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1212,Z5067,Z1212,Z1212⟩,⟨Z2191,Z5810,Z2191,Z2191⟩,⟨Z2871,(R (R Z7342 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z554 4),Z4224,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1541 96),Z5232,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2346,Z5962,Z2346,Z2346⟩,⟨(R u121 Z3039 121),(R Z7756 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4666,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1854 68),Z5536,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2581,Z6426,Z2581,Z2581⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R Z4848 u78 78),Z1101,Z1101⟩,⟨Z2039,Z5722,Z2039,Z2039⟩,⟨(R u117 Z2751 117),Z6927,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3862,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1333 90),Z5134,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2235,Z5826,Z2235,Z2235⟩,⟨(R u57 Z2916 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z619,Z4402,Z619,Z619⟩,⟨(R u65 Z1698 65),Z5266,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z6106,Z2432,Z2432⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7808 u46 46),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z887,Z4697,Z887,Z887⟩,⟨(R u117 Z1903 117),Z5562,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,(R Z6556 u46 46),Z2660,Z2660⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3732,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R Z4874 u78 78),Z1129,Z1129⟩,⟨Z2065,Z5741,Z2065,Z2065⟩,⟨(R u117 Z2783 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R (R Z1420 u26 26) u32 32),Z5165,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2252,Z5843,Z2252,Z2252⟩,⟨(R u121 Z2937 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,Z4549,Z660,Z660⟩,⟨Z1770,Z5292,Z1770,Z1770⟩,⟨Z2448,Z6226,Z2448,Z2448⟩,⟨Z3203,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u91 Z948 91),Z4728,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1950 u46 46),Z5578,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2680,(R Z6674 u46 46),Z2680,Z2680⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z4775 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1981,Z5676,Z1981,Z1981⟩,⟨Z2715,Z6774,Z2715,Z2715⟩⟩,⟨⟨Z242,Z3786,Z242,Z242⟩,⟨(R Z1176 u95 95),(R Z4894 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2125 121),Z5798,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4039 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1508,Z5189,Z1508,Z1508⟩,⟨(R (R Z2318 u46 46) u47 47),Z5863,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 Z3001 57),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4639,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1825 4),Z5523,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2503 u128 128),(R Z6334 u46 46),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3325⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4822 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2024,Z5701,Z2024,Z2024⟩,⟨(R u117 Z2737 117),(R Z6851 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3829,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u96 Z1219 96),Z5103,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2213,Z5814,Z2213,Z2213⟩,⟨Z2882,(R Z7358 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z561 4),Z4236,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1646 96),Z5249,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2382,Z5990,Z2382,Z2382⟩,⟨Z3060,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z793 79),Z4676,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1862 68),Z5540,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2607,(R (R Z6446 u64 64) u128 128),Z2607,Z2607⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3708,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,(R Z4853 u78 78),Z1110,Z1110⟩,⟨Z2047,Z5726,Z2047,Z2047⟩,⟨(R u53 Z2755 53),(R Z6968 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u92 92),Z5142,(R (R u90 (R Z1337 u89 89) 90) u92 92),(R (R u90 (R Z1337 u89 89) 90) u92 92)⟩,⟨Z2239,Z5830,Z2239,Z2239⟩,⟨(R u57 Z2921 57),Z7468,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4412,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u42 Z1720 42),Z5279,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u79 Z2436 79),Z6142,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7822 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u90 Z899 90),Z4707,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1911 117),Z5566,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2665,(R (R Z6626 u64 64) u128 128),Z2665,Z2665⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3738,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R Z4878 u78 78),Z1135,Z1135⟩,⟨Z2070,Z5745,Z2070,Z2070⟩,⟨(R u117 Z2787 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3982 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1450,Z5170,Z1450,Z1450⟩,⟨(R u42 Z2258 42),Z5847,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 (R Z2945 u89 89) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R Z2945 u89 89) 121),(R u121 (R Z2945 u89 89) 121)⟩⟩,⟨⟨Z669,Z4596,Z669,Z669⟩,⟨Z1787,Z5298,Z1787,Z1787⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z6250 u92 92),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R Z3208 u128 128),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4751 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1959,Z5582,Z1959,Z1959⟩,⟨Z2689,(R (R Z6686 u64 64) u128 128),Z2689,Z2689⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z4779 u78 78),Z1023,Z1023⟩,⟨(R Z1998 u47 47),Z5681,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2721 53),(R Z6784 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,Z3794,Z250,Z250⟩,⟨(R Z1180 u95 95),(R Z4898 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u42 Z2151 42),Z5802,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u117 Z2844 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4045 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5223,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2325,Z5867,Z2325,Z2325⟩,⟨(R u57 Z3013 57),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u4 Z1833 4),Z5527,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6342,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3672,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z4838 u78 78),Z1076,Z1076⟩,⟨Z2028,Z5705,Z2028,Z2028⟩,⟨(R u117 Z2741 117),(R Z6870 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3835,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1224,Z5109,Z1224,Z1224⟩,⟨Z2220,Z5818,Z2220,Z2220⟩,⟨Z2904,(R (R Z7387 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z574 68),Z4380,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5255,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6018 u47 47),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z7787 u46 46) u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4683,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1874 53),Z5554,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2613,(R (R Z6492 u64 64) u128 128),Z2613,Z2613⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3715,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R Z4857 u78 78),Z1116,Z1116⟩,⟨Z2055,Z5731,Z2055,Z2055⟩,⟨(R u53 Z2759 53),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95),Z5157,(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95)⟩,⟨(R u42 Z2243 42),Z5834,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2928 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4493,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1744,Z5283,Z1744,Z1744⟩,⟨(R u79 Z2440 79),Z6162,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7833 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u90 Z908 90),Z4715,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨Z2670,(R Z6638 u46 46),Z2670,Z2670⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3758,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1146,(R Z4882 u78 78),Z1146,Z1146⟩,⟨Z2077,Z5749,Z2077,Z2077⟩,⟨Z2806,(R (R Z7081 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),(R Z3996 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1469,Z5175,Z1469,Z1469⟩,⟨Z2275,Z5851,Z2275,Z2275⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R (R Z7642 u64 64) u92 92) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4608,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1799,Z5302,Z1799,Z1799⟩,⟨Z2481,Z6274,Z2481,Z2481⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z973 4),(R Z4759 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z5586,Z1966,Z1966⟩,⟨Z2693,(R Z6702 u47 47),Z2693,Z2693⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R Z4783 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2008,Z5686,Z2008,Z2008⟩,⟨(R u53 Z2726 53),Z6798,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3803,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1185,(R Z4902 u78 78),Z1185,Z1185⟩,⟨(R u42 Z2160 42),Z5806,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u117 Z2848 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4199,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u90 Z1531 90),Z5228,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2336,Z5871,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7744 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4656,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1838 4),Z5531,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3679,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z4843 u78 78),Z1093,Z1093⟩,⟨Z2033,Z5718,Z2033,Z2033⟩,⟨(R u117 Z2745 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3858,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),Z5113,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,Z5822,Z2225,Z2225⟩,⟨(R Z2909 u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4397,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1672 1),Z5260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,Z6078,Z2428,Z2428⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7794 u47 47) u95 95),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4691,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1885 53),Z5558,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2639,(R (R Z6522 u47 47) u92 92),Z2639,Z2639⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3721,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R Z4870 u78 78),Z1125,Z1125⟩,⟨Z2060,Z5736,Z2060,Z2060⟩,⟨(R u53 Z2763 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3881,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),Z5161,(R (R u91 (R Z1393 u89 89) 91) u95 95),(R (R u91 (R Z1393 u89 89) 91) u95 95)⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨(R u121 Z2932 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z654,Z4533,Z654,Z654⟩,⟨(R Z1762 u106 106),Z5288,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2444,Z6182,Z2444,Z2444⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z940,Z4724,Z940,Z940⟩,⟨(R Z1945 u46 46),Z5574,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,Z6654,Z2675,Z2675⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3762,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R Z4886 u78 78),Z1155,Z1155⟩,⟨Z2081,Z5789,Z2081,Z2081⟩,⟨(R u53 Z2810 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4008 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1473,Z5180,Z1473,Z1473⟩,⟨(R Z2289 u106 106),Z5855,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2973 121),Z7662,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4614,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1808,Z5306,Z1808,Z1808⟩,⟨Z2487,(R (R Z6290 u64 64) u128 128),Z2487,Z2487⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z982 4),(R Z4763 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨Z2699,(R (R Z6710 u64 64) u128 128),Z2699,Z2699⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z4770 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z5673,Z1976,Z1976⟩,⟨Z2710,(R Z6744 u46 46),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z219 65),Z3780,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R Z4891 u78 78),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z5795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2821 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4028 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1498 u89 89),Z5186,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2294 u106 106),Z5860,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4619,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z5311,Z1817,Z1817⟩,⟨Z2498,Z6322,Z2498,Z2498⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4819 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2013,Z5697,Z2013,Z2013⟩,⟨(R u53 Z2732 53),(R Z6844 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3826,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1213 96),Z5069,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,Z5811,Z2198,Z2198⟩,⟨Z2878,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),Z4228,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u90 Z1544 90),Z5233,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2347,Z5966,Z2347,Z2347⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4668,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1857 68),Z5537,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2582,Z6430,Z2582,Z2582⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3692,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R Z4850 u78 78),Z1103,Z1103⟩,⟨Z2040,Z5723,Z2040,Z2040⟩,⟨(R u117 Z2752 117),Z6940,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3863,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1334 90),Z5136,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2236,Z5827,Z2236,Z2236⟩,⟨(R u57 Z2917 57),(R (R Z7458 u47 47) u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4403,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1700 65),Z5267,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2433,Z6110,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7811 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z888 u26 26),Z4701,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1905 117),Z5563,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,(R (R Z6566 u64 64) u128 128),Z2661,Z2661⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1130,(R Z4875 u78 78),Z1130,Z1130⟩,⟨Z2066,Z5742,Z2066,Z2066⟩,⟨(R u117 Z2784 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z5166,Z1447,Z1447⟩,⟨(R u42 Z2254 42),Z5844,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2939 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z663,Z4550,Z663,Z663⟩,⟨Z1771,Z5294,Z1771,Z1771⟩,⟨Z2454,(R (R Z6230 u64 64) u128 128),Z2454,Z2454⟩,⟨(R Z3205 u128 128),(R Z7846 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 Z952 91),Z4729,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨Z2681,(R Z6678 u47 47),Z2681,Z2681⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z4776 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z5677,Z1984,Z1984⟩,⟨Z2716,(R Z6775 u46 46),Z2716,Z2716⟩⟩,⟨⟨Z243,Z3787,Z243,Z243⟩,⟨(R Z1177 u95 95),(R Z4895 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2126 121),Z5799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2835 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4040 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1509,Z5190,Z1509,Z1509⟩,⟨(R (R Z2319 u46 46) u47 47),Z5864,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 Z3002 57),(R (R (R (R Z7704 u64 64) u92 92) u95 95) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4641,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1827 4),Z5524,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2504 u128 128),(R Z6336 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4823 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2025,Z5702,Z2025,Z2025⟩,⟨(R u117 Z2738 117),(R Z6854 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3830,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1221,Z5104,Z1221,Z1221⟩,⟨(R Z2215 u47 47),Z5815,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2883 u64 64),(R Z7359 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4241,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z5252,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨Z2388,Z6002,Z2388,Z2388⟩,⟨Z3072,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4677,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1863 68),Z5541,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2608,(R Z6450 u92 92),Z2608,Z2608⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,(R Z4854 u78 78),Z1113,Z1113⟩,⟨Z2050,Z5728,Z2050,Z2050⟩,⟨(R u53 Z2756 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z358,Z3874,Z358,Z358⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u92 92),Z5144,(R (R u90 (R Z1338 u89 89) 90) u92 92),(R (R u90 (R Z1338 u89 89) 90) u92 92)⟩,⟨Z2240,Z5831,Z2240,Z2240⟩,⟨(R u57 Z2922 57),(R Z7475 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4416,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u42 Z1726 42),Z5280,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u79 Z2437 79),Z6146,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7827 u46 46) u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u90 Z901 90),Z4710,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1913 117),Z5567,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,(R (R Z6627 u64 64) u128 128),Z2666,Z2666⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3739,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1137,(R Z4879 u78 78),Z1137,Z1137⟩,⟨Z2071,Z5746,Z2071,Z2071⟩,⟨(R u117 Z2788 117),Z7070,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3984 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1453,Z5171,Z1453,Z1453⟩,⟨Z2267,Z5848,Z2267,Z2267⟩,⟨Z2946,(R (R Z7596 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z675 u46 46),Z4600,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1788,Z5299,Z1788,Z1788⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6254,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3209,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z961 91),(R Z4754 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1961,Z5583,Z1961,Z1961⟩,⟨Z2690,(R (R Z6690 u46 46) u47 47),Z2690,Z2690⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R Z4780 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2001 u47 47),Z5683,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2722 53),Z6787,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z251,Z3799,Z251,Z251⟩,⟨(R Z1181 u95 95),(R Z4899 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5803,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u117 Z2845 117),(R Z7279 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4047 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5224,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2328,Z5868,Z2328,Z2328⟩,⟨(R u121 Z3026 121),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z771,Z4648,Z771,Z771⟩,⟨(R u4 Z1834 4),Z5528,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6346 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3674,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,(R Z4840 u78 78),Z1079,Z1079⟩,⟨Z2029,Z5706,Z2029,Z2029⟩,⟨(R u117 Z2742 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3837,Z330,Z330⟩,⟨(R u96 Z1226 96),Z5110,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2221,Z5819,Z2221,Z2221⟩,⟨(R Z2906 u128 128),(R Z7388 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4388,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z5256,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨(R Z2398 u78 78),Z6022,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3078 u64 64),(R (R (R Z7790 u64 64) u95 95) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4685,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1877 53),Z5555,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2623,(R Z6506 u92 92),Z2623,Z2623⟩,Z3397⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3716,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R Z4858 u78 78),Z1118,Z1118⟩,⟨Z2056,Z5732,Z2056,Z2056⟩,⟨(R u53 Z2760 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95),Z5158,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95)⟩,⟨(R u42 Z2244 42),Z5835,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u57 Z2929 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z645,Z4507,Z645,Z645⟩,⟨Z1750,Z5284,Z1750,Z1750⟩,⟨Z2441,(R (R Z6166 u64 64) u128 128),Z2441,Z2441⟩,⟨Z3158,(R Z7834 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z913,Z4717,Z913,Z913⟩,⟨Z1925,Z5571,Z1925,Z1925⟩,⟨Z2671,(R Z6642 u47 47),Z2671,Z2671⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3759,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R Z4883 u78 78),Z1151,Z1151⟩,⟨Z2078,Z5750,Z2078,Z2078⟩,⟨(R u53 Z2807 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4004 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1470,Z5177,Z1470,Z1470⟩,⟨Z2278,Z5852,Z2278,Z2278⟩,⟨(R u57 Z2951 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4609,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1802,Z5303,Z1802,Z1802⟩,⟨Z2482,(R Z6280 u46 46),Z2482,Z2482⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z976 4),(R Z4760 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨Z2694,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2694,Z2694⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R Z4814 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2009,Z5689,Z2009,Z2009⟩,⟨(R u53 Z2727 53),(R Z6809 u95 95),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z277,Z3806,Z277,Z277⟩,⟨Z1186,(R Z4903 u78 78),Z1186,Z1186⟩,⟨(R (R u42 Z2161 42) u46 46),Z5807,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z2857,Z7295,Z2857,Z2857⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4200,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u90 Z1533 90),Z5229,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨(R u121 Z3036 121),(R (R Z7747 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4662,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z5533,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6394,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3680,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R Z4845 u78 78),Z1098,Z1098⟩,⟨Z2035,Z5719,Z2035,Z2035⟩,⟨(R u117 Z2747 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),Z5114,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2228,Z5823,Z2228,Z2228⟩,⟨(R Z2910 u128 128),(R (R Z7433 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4399,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),Z5262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,Z6082,Z2429,Z2429⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z859 u89 89),Z4693,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u53 Z1888 53),Z5559,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,(R Z6526 u92 92),Z2646,Z2646⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3722,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,(R Z4871 u78 78),Z1126,Z1126⟩,⟨Z2061,Z5738,Z2061,Z2061⟩,⟨(R u117 Z2780 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z5162,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨(R u121 Z2933 121),Z7541,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z655,Z4537,Z655,Z655⟩,⟨(R Z1763 u106 106),Z5289,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u79 Z2445 79),Z6206,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z942 u27 27),Z4725,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1946 u46 46),Z5575,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2677,(R Z6658 u46 46),Z2677,Z2677⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3763,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R Z4887 u78 78),Z1156,Z1156⟩,⟨Z2082,Z5791,Z2082,Z2082⟩,⟨(R u53 Z2817 53),(R Z7143 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4013 u78 78),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1481,Z5181,Z1481,Z1481⟩,⟨(R Z2290 u106 106),Z5856,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2974 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4615,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1813,Z5307,Z1813,Z1813⟩,⟨Z2489,(R (R Z6292 u64 64) u128 128),Z2489,Z2489⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u4 Z984 4),(R Z4764 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,Z5660,Z1972,Z1972⟩,⟨Z2703,Z6716,Z2703,Z2703⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z4772 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z5674,Z1977,Z1977⟩,⟨Z2713,(R (R Z6747 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z225,Z3782,Z225,Z225⟩,⟨Z1167,(R Z4892 u78 78),Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z5796,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2822 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4029 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1499 u89 89) u95 95),Z5187,(R (R Z1499 u89 89) u95 95),(R (R Z1499 u89 89) u95 95)⟩,⟨Z2295,Z5861,Z2295,Z2295⟩,⟨Z2999,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z749 79),Z4629,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z5312,Z1818,Z1818⟩,⟨(R Z2501 u128 128),Z6326,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4820 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2021,Z5698,Z2021,Z2021⟩,⟨(R u53 Z2735 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3827,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1216 96),Z5070,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2210 u47 47),Z5812,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2880 u64 64),Z7356,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4231,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z5234,Z1568,Z1568⟩,⟨Z2376,Z5970,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4673,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1859 68),Z5538,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,(R Z6434 u46 46),Z2585,Z2585⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3696,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1105,(R Z4851 u78 78),Z1105,Z1105⟩,⟨Z2044,Z5724,Z2044,Z2044⟩,⟨Z2753,(R (R Z6945 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z5137,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨Z2237,Z5828,Z2237,Z2237⟩,⟨(R u57 Z2918 57),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4404,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1706,Z5277,Z1706,Z1706⟩,⟨(R u79 Z2434 79),(R Z6126 u92 92),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u90 Z895 90),Z4703,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1907 117),Z5564,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2662,(R (R Z6568 u64 64) u128 128),Z2662,Z2662⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3735,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1132,(R Z4876 u78 78),Z1132,Z1132⟩,⟨Z2067,Z5743,Z2067,Z2067⟩,⟨(R u117 Z2785 117),Z7056,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3954,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1448,Z5168,Z1448,Z1448⟩,⟨(R u42 Z2255 42),Z5845,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2940 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z664,Z4551,Z664,Z664⟩,⟨Z1773,Z5295,Z1773,Z1773⟩,⟨Z2472,(R (R Z6232 u64 64) u128 128),Z2472,Z2472⟩,⟨(R Z3206 u128 128),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u91 Z954 91),Z4730,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1954,Z5580,Z1954,Z1954⟩,⟨Z2683,Z6682,Z2683,Z2683⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z4777 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1987,Z5678,Z1987,Z1987⟩,⟨Z2717,(R (R Z6778 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z248,Z3789,Z248,Z248⟩,⟨Z1178,(R Z4896 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z5800,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2836 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4041 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨(R Z2320 u46 46),Z5865,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3010 57),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4642,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1828 4),Z5525,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2505 u128 128),(R Z6337 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3333⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4824 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,Z5703,Z2026,Z2026⟩,⟨(R u117 Z2739 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3831,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1222 96),Z5106,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,Z5816,Z2216,Z2216⟩,⟨Z2895,(R (R Z7361 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),Z4243,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z5253,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨(R Z2395 u106 106),Z6006,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z811,Z4679,Z811,Z811⟩,⟨(R u68 Z1864 68),Z5551,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,Z6486,Z2610,Z2610⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3712,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R Z4855 u78 78),Z1114,Z1114⟩,⟨Z2052,Z5729,Z2052,Z2052⟩,⟨(R u53 Z2757 53),(R Z6979 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 (R Z1339 u89 89) 90),Z5146,(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨Z2241,Z5832,Z2241,Z2241⟩,⟨(R u57 Z2926 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4420,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u42 Z1729 42),Z5281,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2438,Z6150,Z2438,Z2438⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z903,Z4712,Z903,Z903⟩,⟨(R u117 Z1914 117),Z5568,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,Z6630,Z2667,Z2667⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3741,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1140,(R Z4880 u78 78),Z1140,Z1140⟩,⟨Z2073,Z5747,Z2073,Z2073⟩,⟨(R u117 Z2789 117),(R Z7078 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3993 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1458,Z5172,Z1458,Z1458⟩,⟨Z2273,Z5849,Z2273,Z2273⟩,⟨(R u57 Z2947 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4601,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1789,Z5300,Z1789,Z1789⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6266,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3211,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z966,(R Z4756 u78 78),Z966,Z966⟩,⟨Z1963,Z5584,Z1963,Z1963⟩,⟨Z2691,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2691,Z2691⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z4781 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2003 u47 47),Z5684,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2724 53),(R Z6789 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,Z3800,Z254,Z254⟩,⟨Z1182,(R Z4900 u78 78),Z1182,Z1182⟩,⟨(R (R u42 Z2158 42) u46 46),Z5804,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4169,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u96 Z1528 96),Z5226,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2330,Z5869,Z2330,Z2330⟩,⟨(R u121 Z3027 121),(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z773,Z4652,Z773,Z773⟩,⟨(R u4 Z1836 4),Z5529,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6354,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3675,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,(R Z4841 u78 78),Z1082,Z1082⟩,⟨Z2030,Z5707,Z2030,Z2030⟩,⟨(R u117 Z2743 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨(R u96 Z1228 96),Z5111,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2222,Z5820,Z2222,Z2222⟩,⟨(R Z2907 u128 128),(R (R Z7391 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4392,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5257,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6026 u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3086,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z840 65),Z4687,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z5556,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2634,(R Z6510 u92 92),Z2634,Z2634⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3718,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R Z4868 u78 78),Z1119,Z1119⟩,⟨Z2058,Z5733,Z2058,Z2058⟩,⟨(R u53 Z2761 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95),Z5159,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95)⟩,⟨(R u42 Z2245 42),Z5836,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2930 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4517,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1760 u106 106),Z5285,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u79 Z2442 79),Z6170,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7836 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z917,Z4719,Z917,Z917⟩,⟨Z1928,Z5572,Z1928,Z1928⟩,⟨Z2673,Z6646,Z2673,Z2673⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3760,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1152,(R Z4884 u78 78),Z1152,Z1152⟩,⟨Z2079,Z5751,Z2079,Z2079⟩,⟨(R u53 Z2808 53),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4005 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1471,Z5178,Z1471,Z1471⟩,⟨Z2285,Z5853,Z2285,Z2285⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7653 u95 95),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4612,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1803,Z5304,Z1803,Z1803⟩,⟨Z2484,(R Z6282 u47 47),Z2484,Z2484⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z978 4),(R Z4761 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨Z2697,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2697,Z2697⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3601,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z4815 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2010,Z5690,Z2010,Z2010⟩,⟨(R u53 Z2728 53),(R Z6826 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3808,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1198,Z5059,Z1198,Z1198⟩,⟨(R (R u42 Z2162 42) u46 46),Z5808,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨Z2859,(R Z7303 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z548 4),Z4212,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5230,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2344,Z5954,Z2344,Z2344⟩,⟨(R u121 Z3037 121),(R (R Z7753 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4663,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),Z5534,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,(R (R Z6398 u64 64) u128 128),Z2560,Z2560⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,(R Z4846 u78 78),Z1099,Z1099⟩,⟨Z2036,Z5720,Z2036,Z2036⟩,⟨(R u117 Z2748 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1331 90),Z5129,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2230,Z5824,Z2230,Z2230⟩,⟨(R Z2911 u128 128),(R (R (R Z7443 u64 64) u92 92) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R u65 Z1692 65),Z5264,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,(R (R Z6098 u64 64) u128 128),Z2430,Z2430⟩,⟨(R Z3102 u92 92),(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z864,Z4694,Z864,Z864⟩,⟨(R u53 Z1891 53),Z5560,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2649,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2649,Z2649⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3725,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,(R Z4872 u78 78),Z1127,Z1127⟩,⟨Z2062,Z5739,Z2062,Z2062⟩,⟨(R u117 Z2781 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3883,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5163,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2249,Z5840,Z2249,Z2249⟩,⟨(R u121 Z2935 121),(R Z7553 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z657,Z4539,Z657,Z657⟩,⟨(R Z1764 u106 106),Z5290,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u79 Z2446 79),(R Z6218 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3183 u46 46),(R (R Z7842 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u91 Z945 91),Z4726,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1948 u46 46),Z5576,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2678,Z6666,Z2678,Z2678⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3775,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R Z4888 u78 78),Z1158,Z1158⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨(R u53 Z2818 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,(R Z4015 u78 78),Z440,Z440⟩,⟨(R (R Z1495 u89 89) u95 95),Z5182,(R (R Z1495 u89 89) u95 95),(R (R Z1495 u89 89) u95 95)⟩,⟨(R Z2291 u106 106),Z5857,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u90 Z2976 90) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4616,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1814,Z5308,Z1814,Z1814⟩,⟨Z2491,Z6302,Z2491,Z2491⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u4 Z986 4),(R Z4765 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z5661,Z1973,Z1973⟩,⟨Z2704,Z6725,Z2704,Z2704⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3582,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z4773 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1978,Z5675,Z1978,Z1978⟩,⟨Z2714,Z6767,Z2714,Z2714⟩⟩,⟨⟨Z228,Z3784,Z228,Z228⟩,⟨Z1174,(R Z4893 u78 78),Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z5797,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),(R Z7170 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,(R Z4032 u78 78),Z493,Z493⟩,⟨Z1500,Z5188,Z1500,Z1500⟩,⟨(R (R Z2316 u46 46) u47 47),Z5862,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 Z3000 57),(R (R Z7687 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4631,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1822 4),Z5521,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2502,Z6330,Z2502,Z2502⟩,Z3323⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4821 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2022,Z5700,Z2022,Z2022⟩,⟨(R u53 Z2736 53),(R Z6849 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,Z3828,Z304,Z304⟩,⟨(R u96 Z1217 96),Z5071,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2212 u47 47),Z5813,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2881 u64 64),Z7357,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4233,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5247,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2377,(R Z5986 u92 92),Z2377,Z2377⟩,⟨Z3052,(R (R Z7763 u46 46) u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4674,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1860 68),Z5539,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2602,Z6442,Z2602,Z2602⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3707,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1108,(R Z4852 u78 78),Z1108,Z1108⟩,⟨Z2046,Z5725,Z2046,Z2046⟩,⟨(R u53 Z2754 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u92 92),Z5140,(R (R u90 (R Z1336 u89 89) 90) u92 92),(R (R u90 (R Z1336 u89 89) 90) u92 92)⟩,⟨Z2238,Z5829,Z2238,Z2238⟩,⟨(R u57 Z2920 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z625 u15 15),Z4408,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨Z2435,Z6130,Z2435,Z2435⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z897,Z4705,Z897,Z897⟩,⟨(R u117 Z1909 117),Z5565,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2663,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2663,Z2663⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3737,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R Z4877 u78 78),Z1134,Z1134⟩,⟨Z2068,Z5744,Z2068,Z2068⟩,⟨(R u117 Z2786 117),(R Z7064 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3977 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1449,Z5169,Z1449,Z1449⟩,⟨(R u42 Z2256 42),Z5846,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2942 121),(R Z7575 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z666,Z4595,Z666,Z666⟩,⟨Z1782,Z5296,Z1782,Z1782⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6234,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3207 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z956,Z4732,Z956,Z956⟩,⟨Z1957,Z5581,Z1957,Z1957⟩,⟨Z2684,(R (R Z6685 u64 64) u128 128),Z2684,Z2684⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4778 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1990,Z5679,Z1990,Z1990⟩,⟨Z2718,Z6781,Z2718,Z2718⟩⟩,⟨⟨Z249,Z3791,Z249,Z249⟩,⟨(R Z1179 u95 95),(R Z4897 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u42 Z2138 42),Z5801,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u117 Z2843 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4044 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1520,Z5192,Z1520,Z1520⟩,⟨Z2322,Z5866,Z2322,Z2322⟩,⟨(R u57 Z3011 57),(R (R Z7719 u46 46) u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4643,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1831 4),Z5526,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2506 u128 128),(R Z6338 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3335⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3671,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R Z4825 u78 78),Z1070,Z1070⟩,⟨Z2027,Z5704,Z2027,Z2027⟩,⟨(R u117 Z2740 117),Z6858,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3833,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1223 96),Z5108,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,Z5817,Z2219,Z2219⟩,⟨Z2901,Z7383,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z566 4),Z4376,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z5254,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6010,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z7779 u47 47) u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4680,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨Z2611,(R (R Z6490 u64 64) u128 128),Z2611,Z2611⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3713,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,(R Z4856 u78 78),Z1115,Z1115⟩,⟨Z2053,Z5730,Z2053,Z2053⟩,⟨(R u53 Z2758 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1387 91),Z5147,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,Z5833,Z2242,Z2242⟩,⟨(R u57 Z2927 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4480,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1735,Z5282,Z1735,Z1735⟩,⟨Z2439,(R Z6158 u47 47),Z2439,Z2439⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7832 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u90 Z905 90),Z4713,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1917 117),Z5569,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2668,Z6634,Z2668,Z2668⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3756,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1141,(R Z4881 u78 78),Z1141,Z1141⟩,⟨Z2076,Z5748,Z2076,Z2076⟩,⟨Z2805,(R Z7079 u47 47),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z404 1),(R Z3995 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1459,Z5174,Z1459,Z1459⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,⟨(R u57 Z2948 57),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4604,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1797,Z5301,Z1797,Z1797⟩,⟨(R (R Z2480 u46 46) u64 64),Z6270,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z970,(R Z4757 u78 78),Z970,Z970⟩,⟨Z1965,Z5585,Z1965,Z1965⟩,⟨Z2692,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2692,Z2692⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z4782 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2007,Z5685,Z2007,Z2007⟩,⟨(R u53 Z2725 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3801,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1183,(R Z4901 u78 78),Z1183,Z1183⟩,⟨(R (R u42 Z2159 42) u46 46),Z5805,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u117 Z2847 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4197,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1530 96),Z5227,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2334,Z5870,Z2334,Z2334⟩,⟨(R u121 Z3028 121),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4653,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1837 4),Z5530,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6358 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3677,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z4842 u78 78),Z1088,Z1088⟩,⟨Z2032,Z5717,Z2032,Z2032⟩,⟨(R u117 Z2744 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3854,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1231,Z5112,Z1231,Z1231⟩,⟨Z2224,Z5821,Z2224,Z2224⟩,⟨Z2908,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z583 68),Z4396,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u1 Z1663 1),Z5259,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6074,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3099 u128 128),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4689,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1881 53),Z5557,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2635,(R Z6514 u92 92),Z2635,Z2635⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1124,(R Z4869 u78 78),Z1124,Z1124⟩,⟨Z2059,Z5735,Z2059,Z2059⟩,⟨(R u53 Z2762 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z5160,(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,⟨(R u42 Z2246 42),Z5837,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 Z2931 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z653,Z4519,Z653,Z653⟩,⟨Z1761,Z5286,Z1761,Z1761⟩,⟨(R u79 Z2443 79),Z6178,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3180 u64 64),(R (R Z7837 u46 46) u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4722,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z2674,(R (R Z6650 u64 64) u128 128),Z2674,Z2674⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3761,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,(R Z4885 u78 78),Z1153,Z1153⟩,⟨Z2080,Z5752,Z2080,Z2080⟩,⟨(R u53 Z2809 53),(R Z7133 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4007 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1472,Z5179,Z1472,Z1472⟩,⟨Z2287,Z5854,Z2287,Z2287⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4613,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1805,Z5305,Z1805,Z1805⟩,⟨Z2485,Z6286,Z2485,Z2485⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z980 4),(R Z4762 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z5657,Z1970,Z1970⟩,⟨Z2698,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2698,Z2698⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z4817 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2011,Z5694,Z2011,Z2011⟩,⟨(R u53 Z2729 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3809,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),Z5062,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z2865,(R (R Z7306 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z551 4),Z4220,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5231,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2345,Z5958,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7755 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4664,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),Z5535,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2576,Z6422,Z2576,Z2576⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z4847 u78 78),Z1100,Z1100⟩,⟨Z2038,Z5721,Z2038,Z2038⟩,⟨(R u117 Z2750 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1332 90),Z5132,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2233,Z5825,Z2233,Z2233⟩,⟨(R u57 Z2914 57),(R Z7449 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z609,Z4401,Z609,Z609⟩,⟨(R u65 Z1694 65),Z5265,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2431 79),(R (R Z6100 u64 64) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z885 u26 26),Z4696,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1900 117),Z5561,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2659,(R (R (R Z6532 u64 64) u92 92) u128 128),Z2659,Z2659⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3729,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R Z4873 u78 78),Z1128,Z1128⟩,⟨Z2064,Z5740,Z2064,Z2064⟩,⟨(R u117 Z2782 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3884,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5164,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2250,Z5842,Z2250,Z2250⟩,⟨(R u121 Z2936 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z658,Z4547,Z658,Z658⟩,⟨Z1765,Z5291,Z1765,Z1765⟩,⟨(R u79 Z2447 79),(R Z6222 u47 47),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7843 u46 46) u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z947,Z4727,Z947,Z947⟩,⟨(R Z1949 u46 46),Z5577,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2679,(R (R Z6670 u64 64) u128 128),Z2679,Z2679⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3776,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,(R Z4889 u78 78),Z1161,Z1161⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5793,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2819 53),(R Z7159 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u42 Z447 42),(R Z4016 u78 78),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R (R Z1496 u89 89) u95 95),Z5183,(R (R Z1496 u89 89) u95 95),(R (R Z1496 u89 89) u95 95)⟩,⟨(R Z2292 u106 106),Z5858,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2977 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4617,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,Z5309,Z1815,Z1815⟩,⟨Z2493,(R Z6306 u92 92),Z2493,Z2493⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u4 Z987 4),(R Z4766 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z5662,Z1974,Z1974⟩,⟨Z2705,(R (R Z6730 u64 64) u128 128),Z2705,Z2705⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34606 ok34606)
