import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s25297 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 87421577519247) (lf 855760901658624012) (lf 87421577519247) (lf 87421577519247)) (node (lf 516155) (lf 7969714097152671875092) (lf 516155) (lf 516155)) (lf 108203214782563847118798918)) (node (node (lf 10403029131) (lf 1026940570734198874) (lf 10403029131) (lf 10403029131)) (node (lf 7046897705) (lf 138001460740158) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 8117450180428713984022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958063)) (node (node (lf 1812127763) (lf 8412553054010376405022) (lf 1812127763) (lf 1812127763)) (node (lf 97318524510375) (lf 6789122472035066576908) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062962225558880396) (lf 7010591498306157215776) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3416479)) (node (node (lf 120407194820755) (lf 112162668904506) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 7231799294908138962958) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8117423177522647384120) (lf 1794139) (lf 1794139)) (lf 3391803))) (node (node (node (lf 1597579) (lf 783713205641134110) (lf 1597579) (lf 1597579)) (node (lf 123156108132504) (lf 137998239514638) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015642808479) (lf 7969840197942238478356) (lf 105015642808479) (lf 105015642808479)) (lf 15638257833)) (node (node (lf 95117487743115) (lf 138549068546076) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234467) (lf 5460875833932270125068) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 7969714100451206758426) (lf 5973286983) (lf 5973286983)) (lf 811091)) (node (node (lf 83572884127876) (lf 16912728094) (lf 83572884127876) (lf 83572884127876)) (node (lf 8781505959783715651726) (lf 792710505600253964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071970524325265550) (lf 8117540257918819696672) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3178773)) (node (node (lf 33537051025429) (lf 126456320278586) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015642742935) (lf 7010555459613533536270) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 8117450202418946539582) (lf 1810525) (lf 1810525)) (lf 3178833))) (node (node (node (lf 581639) (lf 12214902838) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 1130524463084568602) (lf 11611185315) (lf 11611185315)) (node (lf 4094107681) (lf 5903651740395191353366) (lf 4094107681) (lf 4094107681)) (lf 1958115)) (node (node (lf 113810124972175) (lf 13690830876) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238059478307651620) (lf 6789068428839538032652) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996995) (lf 828747000140202010) (lf 5167996995) (lf 5167996995)) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 15033794604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 846753702068322316) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 8117396146029278461990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 138552290213966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11584834534455804051498) (lf 8117450176030667472910) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376087631) (lf 990899676470018116) (lf 6376087631) (lf 6376087631)) (lf 3440987))) (node (node (node (lf 1187973) (lf 963883578881130574) (lf 1187973) (lf 1187973)) (node (lf 127005875298467) (lf 1130524464560963632) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161600707) (lf 738672808569372694) (lf 14161600707) (lf 14161600707)) (lf 1941677)) (node (node (lf 2214731789) (lf 138553095569436) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 7305586270103599759372) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 972862188216320026) (lf 51132727140421) (lf 51132727140421)) (lf 16577781975)) (node (node (lf 10805780631) (lf 1135026964542472238) (lf 10805780631) (lf 10805780631)) (node (lf 12685041829) (lf 76972122832908) (lf 12685041829) (lf 12685041829)) (node (lf 135804116066455) (lf 8117414165925346115632) (lf 135804116066455) (lf 135804116066455)) (lf 3440941)) (node (node (lf 34636696870927) (lf 2064468) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224218816401005428890) (lf 6125012668180596998164) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1859779) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 86870478536732) (lf 286731) (lf 286731)) (node (lf 720663361889681550) (lf 137998105182220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 516143) (lf 8117306064141126238228) (lf 516143) (lf 516143)) (lf 128108608413863)) (node (node (lf 11476787339) (lf 1835143) (lf 11476787339) (lf 11476787339)) (node (lf 15637749927) (lf 1022438074846249028) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 82469680971798) (lf 118211393151171) (lf 118211393151171)) (lf 16040927409)) (node (node (lf 14161191059) (lf 112160789856286) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 720652911562194956) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 8117414157129253093408) (lf 1695823) (lf 1695823)) (lf 3383707)) (node (node (lf 120409073868947) (lf 12482936890) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 7010456380421731205134) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625000986) (lf 990893079400251448) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 927828393717252126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 124804502634516) (lf 2617548835) (lf 2617548835)) (node (lf 105015575691422) (lf 7305766418486741418004) (lf 105015575691422) (lf 105015575691422)) (lf 893003)) (node (node (lf 774698310208405636) (lf 927837185984806940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550791339) (lf 7010402336126691033100) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 8117315074638915878938) (lf 7047028805) (lf 7047028805)) (lf 2023669)) (node (node (lf 84023517438318590189256710) (lf 7600896322462261133356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719405) (lf 7010591487311040937996) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 6936768495413189017636) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 51131384569883) (lf 1135020369485873228) (lf 51131384569883) (lf 51131384569883)) (node (lf 7010591510958326464662) (lf 792711606051405838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995575837) (lf 990896377800818750) (lf 51132995575837) (lf 51132995575837)) (lf 3342673))) (node (node (node (lf 1630343) (lf 981886979388424199) (lf 1630343) (lf 1630343)) (node (lf 15369347237) (lf 1022418281220735008) (lf 15369347237) (lf 15369347237)) (node (lf 499745) (lf 7010456384819777716246) (lf 499745) (lf 499745)) (lf 1859787)) (node (node (lf 113811198697611) (lf 981897974504865820) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915728511147) (lf 7969660049559096819724) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 846761398649716762) (lf 13893214411) (lf 13893214411)) (lf 2007157)) (node (node (lf 1253401) (lf 100067235512366) (lf 1253401) (lf 1253401)) (node (lf 1499315) (lf 7969849200743446724620) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 855775194034716710) (lf 52232775720983) (lf 52232775720983)) (lf 3244321)) (node (node (lf 18144022454287) (lf 1135024767666667598) (lf 18144022454287) (lf 18144022454287)) (node (lf 11584834533905444192282) (lf 78071634460686) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376054815) (lf 118753564754000) (lf 6376054815) (lf 6376054815)) (lf 3318163))) (node (node (node (lf 1253521) (lf 13825531982) (lf 1253521) (lf 1253521)) (node (lf 8486322021408760414342) (lf 138001058086968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 7231916392896497319958) (lf 55531042086981) (lf 55531042086981)) (lf 16980484301)) (node (node (lf 5436088337) (lf 2064412) (lf 5436088337) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 675616916227932172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 738678306127511584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2072827)) (node (node (lf 12416393365) (lf 102266795671606) (lf 12416393365) (lf 12416393365)) (node (lf 16443220153) (lf 990868890144440332) (lf 16443220153) (lf 16443220153)) (node (lf 1108004270018969750) (lf 855780692532379696) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3359023)) (node (node (lf 52228882882575) (lf 15034138710) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094124061) (lf 7010456383720266088468) (lf 4094124061) (lf 4094124061)) (lf 107598678076773038304280644) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 113258623778844) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 1022398488803180558) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 6936768486617095995412) (lf 4228341807) (lf 4228341807)) (lf 9076870068535266394278)) (node (node (lf 7453250302387237781643) (lf 2064517) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 1022435875957178438) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 6125039693076896153626) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130857723297968)) (node (node (lf 12013756563) (lf 1135020366398865438) (lf 12013756563) (lf 12013756563)) (node (lf 96218744414351) (lf 7231862344203410636812) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 855771895499833376) (lf 52232104501263) (lf 52232104501263)) (lf 3260681)) (node (node (lf 981886983952621714) (lf 8412679170193105797178) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107957911) (lf 6936696425724523053070) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 7969849227131725791292) (lf 121510733439179) (lf 121510733439179)) (lf 3227975))) (node (node (node (lf 565253) (lf 10604290078) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 1022425977131155478) (lf 11476983971) (lf 11476983971)) (node (lf 516157) (lf 8117450179329202356244) (lf 516157) (lf 516157)) (lf 811051)) (node (node (lf 1171471) (lf 927841584031383580) (lf 1171471) (lf 1171471)) (node (lf 6862972516324592599178) (lf 8117206980551277395980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 792718202181648410) (lf 13490512069) (lf 13490512069)) (lf 2007219)) (node (node (lf 100615985504407) (lf 918828887621337132) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 7969822179145682452492) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 7010609514903689986084) (lf 14698602707) (lf 14698602707)) (lf 3326231)) (node (node (lf 33537319477261) (lf 117661435084876) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361651826838) (lf 8117414147233648443406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218701) (lf 990896377935134782) (lf 139103322218701) (lf 139103322218701)) (lf 3424599))) (node (node (node (lf 204817) (lf 1026922978682372154) (lf 204817) (lf 204817)) (node (lf 56628540203047) (lf 1022424878290599968) (lf 56628540203047) (lf 56628540203047)) (node (lf 401441) (lf 6125039690877872898070) (lf 401441) (lf 401441)) (lf 1663147)) (node (node (lf 7600842263877932630150) (lf 117653516222492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460059277) (lf 5903633720499123699724) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198019) (lf 855768597904474138) (lf 13893198019) (lf 13893198019)) (lf 2007269)) (node (node (lf 5972893719) (lf 7600977388355065577518) (lf 5972893719) (lf 5972893719)) (node (lf 12550856883) (lf 8117450174931155845132) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 891803991993270310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227941)) (node (node (lf 34636831121431) (lf 15034073166) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648923) (lf 5903633724897170210836) (lf 103916399648923) (lf 103916399648923)) (lf 123709823844512) (lf 3457381))) (node (node (node (lf 1646745) (lf 15033475156) (lf 1646745) (lf 1646745)) (node (lf 2751782949) (lf 1130524465366270012) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 8117396137233185439766) (lf 918844288368394372) (lf 918844288368394372)) (lf 909415)) (node (node (lf 11879456911) (lf 6862972508620426952734) (lf 11879456911) (lf 11879456911)) (node (lf 1433647) (lf 6789095450437302304780) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 747685505382268960) (lf 112713566560397) (lf 112713566560397)) (lf 139104127525053)) (node (node (lf 14564139161) (lf 1135024766056054838) (lf 14564139161) (lf 14564139161)) (node (lf 12684927125) (lf 7010429358823966933006) (lf 12684927125) (lf 12684927125)) (node (lf 48934106603545) (lf 891809489551409200) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 86441664369572614550798350) (lf 126458467762266) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 8117261028144852451348) (lf 16980091067) (lf 16980091067)) (lf 130307766132901) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 1089564) (lf 1204359) (lf 1204359)) (node (lf 10625473221738958618640) (lf 1130507969604599822) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4228243487) (lf 7010591491709087449108) (lf 4228243487) (lf 4228243487)) (lf 1621353597059530792)) (node (node (lf 42334217805837) (lf 837756396002066460) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 127558583386192) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489704943750) (lf 7010483408616565243930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 958563)) (node (node (lf 10182728842672787832836) (lf 1008926173902356510) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 131404458745999) (lf 747674510265991180) (lf 131404458745999) (lf 131404458745999)) (node (lf 130855776895174) (lf 882793494203629600) (lf 130855776895174) (lf 130855776895174)) (lf 3244301)) (node (node (lf 18143888236557) (lf 119859250413626) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 720654012013346830) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241050) (lf 8117450201319434911804) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3457357))) (node (node (node (lf 1613957) (lf 819750793317302279) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 1130491477735243802) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228259873) (lf 990873288056635412) (lf 4228259873) (lf 4228259873)) (lf 1941731)) (node (node (lf 81605370723245044590043142) (lf 102260219002908) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941055082509) (lf 5903624713299868942348) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 7231952423892539605018) (lf 15638012101) (lf 15638012101)) (lf 2023603)) (node (node (lf 118208171532435) (lf 11543412780) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702673) (lf 7231970430594467725324) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 855774095462613028) (lf 14698569875) (lf 14698569875)) (lf 3440925)) (node (node (lf 51129237020685) (lf 15034056780) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416639145) (lf 8117423154432903200782) (lf 12416639145) (lf 12416639145)) (node (lf 138553499295948) (lf 972885277557784644) (lf 138553499295948) (lf 138553499295948)) (lf 3277145))) (node (node (node (lf 1187975) (lf 981896877879017548) (lf 1187975) (lf 1187975)) (node (lf 100617059377319) (lf 1022424878559035428) (lf 100617059377319) (lf 100617059377319)) (node (lf 13356277955) (lf 7010483406417541988374) (lf 13356277955) (lf 13356277955)) (lf 7315497005)) (node (node (lf 1140973581) (lf 981902372551442460) (lf 1140973581) (lf 1140973581)) (node (lf 130304812916909) (lf 6789077436038792790028) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 891797394923503642) (lf 14698504331) (lf 14698504331)) (lf 974903)) (node (node (lf 3825475609) (lf 1135020367472607278) (lf 3825475609) (lf 3825475609)) (node (lf 12550824083) (lf 8117459182130410602508) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 7010591507102250238000) (lf 135804250415303) (lf 135804250415303)) (lf 3260711)) (node (node (lf 52231030448159) (lf 138552827101268) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015911211163) (lf 7010438369321756573716) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 3309929))) (node (node (node (lf 1006739467) (lf 981902375571374166) (lf 1006739467) (lf 1006739467)) (node (lf 3288670245) (lf 1022435875420307518) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 7305766419586253045782) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 909359)) (node (node (lf 792721505079378060) (lf 7527109338470707314718) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 34637770711055) (lf 8117261023746805940236) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 792721500716531744) (lf 130305886822541) (lf 130305886822541)) (lf 9335178535360133824700)) (node (node (lf 50031738724379) (lf 126456051843126) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098981675520901268) (lf 5682272792713718054926) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 123709622509769) (lf 7010609525898806263864) (lf 123709622509769) (lf 123709622509769)) (lf 3178809)) (node (node (lf 105014166282395) (lf 2064608) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 6789122476433113088020) (lf 1564735) (lf 1564735)) (lf 9003056068993060733092) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 105014032031895) (lf 1022421578413490188) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228309039) (lf 8117288049742616723476) (lf 4228309039) (lf 4228309039)) (lf 108203214782563297027211302)) (node (node (lf 11476770955) (lf 1026940568519524359) (lf 11476770955) (lf 11476770955)) (node (lf 11342766245) (lf 1022425980218163268) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 882787996645490710) (lf 118211393167559) (lf 118211393167559)) (lf 16040911055)) (node (node (lf 10134659219) (lf 102265185058846) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155307) (lf 6936696424625011425292) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097464460) (lf 8117396142730743578656) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3449251)) (node (node (lf 102815008776331) (lf 113262180548666) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638441930791) (lf 8117243010447808053262) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 855785090578890808) (lf 52233044189211) (lf 52233044189211)) (lf 3440955))) (node (node (node (lf 1335443) (lf 837756396002066439) (lf 1335443) (lf 1335443)) (node (lf 123156108132496) (lf 1022421578950361108) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015844192430) (lf 8117414150532183326740) (lf 105015844192430) (lf 105015844192430)) (lf 15638241481)) (node (node (lf 112709673787531) (lf 819749693805658140) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550774955) (lf 5534662810227242549260) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 8117288053041151606810) (lf 7047028807) (lf 7047028807)) (lf 811059)) (node (node (lf 1237015) (lf 1135002775152082988) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715618958) (lf 7969786150348663422988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 990879885260718112) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195157)) (node (node (lf 51129237069845) (lf 16912957498) (lf 51129237069845) (lf 51129237069845)) (node (lf 135802505322663) (lf 7305703364793423233038) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398294605) (lf 882809986878046270) (lf 51133398294605) (lf 51133398294605)) (lf 3211601))) (node (node (node (lf 1171591) (lf 918836587625283642) (lf 1171591) (lf 1171591)) (node (lf 15369281699) (lf 124804905287706) (lf 15369281699) (lf 15369281699)) (node (lf 499769) (lf 6493947550754970746902) (lf 499769) (lf 499769)) (lf 2056431)) (node (node (lf 113811198713999) (lf 138552155930652) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421238059478307651596) (lf 6936642381429482881036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 7010609509406131847194) (lf 6107537483) (lf 6107537483)) (lf 1859763)) (node (node (lf 7896026202252887867526) (lf 138553498894380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959873587) (lf 7231979437793722482700) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 828753597209968678) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3522847)) (node (node (lf 85837127663781805736230924) (lf 8043744299713359953998) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11584834534455804051482) (lf 882783598598979598) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909873183) (lf 990900775847329862) (lf 52232909873183) (lf 52232909873183)) (lf 3473755))) (node (node (node (lf 1253509) (lf 981897977524863054) (lf 1253509) (lf 1253509)) (node (lf 127005875364007) (lf 96763667791920) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161633475) (lf 8117315072439892623382) (lf 14161633475) (lf 14161633475)) (lf 16980484325)) (node (node (lf 3288473613) (lf 1835036) (lf 3288473613) (lf 3288473613)) (node (lf 130304812884109) (lf 675616915288408076) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 990876586725834778) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943)) (node (node (lf 12416393367) (lf 15033810990) (lf 12416393367) (lf 12416393367)) (node (lf 12685041813) (lf 8117540246923703418892) (lf 12685041813) (lf 12685041813)) (node (lf 1108004270019068102) (lf 846773493277622320) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3457325)) (node (node (lf 52228882915343) (lf 1008926177660452950) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227823600260169882) (lf 6493947549655459119124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859747) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 100064618266652) (lf 548875) (lf 548875)) (node (lf 855771900802187414) (lf 1130522263121756172) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 516127) (lf 6789149498030877360148) (lf 516127) (lf 516127)) (lf 131407143297191)) (node (node (lf 13624270987) (lf 15301910628) (lf 13624270987) (lf 13624270987)) (node (lf 11879653541) (lf 124807723860036) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 990874387702579222) (lf 127007486173379) (lf 127007486173379)) (lf 15906709681)) (node (node (lf 10403111059) (lf 7896134291938117009438) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 7969714092754625363980) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784583) (lf 846764697184600096) (lf 52232238784583) (lf 52232238784583)) (lf 3178761)) (node (node (lf 120409073868939) (lf 138550948036666) (lf 120409073868939) (lf 120409073868939)) (node (lf 93696104730989123407855654) (lf 7231817309306648477710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765570287955624935450) (lf 7231979464182001549372) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3350935))) (node (node (node (lf 106501) (lf 86870478979102) (lf 106501) (lf 106501)) (node (lf 3422855203) (lf 1130488178931875862) (lf 3422855203) (lf 3422855203)) (node (lf 4228358201) (lf 855765298430066708) (lf 4228358201) (lf 4228358201)) (lf 892971)) (node (node (lf 918813498284261508) (lf 11677319196) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452171) (lf 7231763265011608305676) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 747682206847385626) (lf 5973352521) (lf 5973352521)) (lf 2056437)) (node (node (lf 84023517546404981246148614) (lf 7896044227642150830124) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288719401) (lf 7231952416195958210572) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 8117360116132747804708) (lf 5839167571) (lf 5839167571)) (lf 3227927)) (node (node (lf 18143888187405) (lf 981896874993287244) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 8117396132835138928654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977997) (lf 104459913527358) (lf 123709890977997) (lf 123709890977997)) (lf 3424597))) (node (node (node (lf 139271) (lf 981886982408585274) (lf 139271) (lf 139271)) (node (lf 8412490009117514285188) (lf 1130506871300915232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 3825606689) (lf 7231817313704694988822) (lf 3825606689) (lf 3825606689)) (lf 1859755)) (node (node (lf 113811198828687) (lf 123159127375900) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390292621) (lf 8117234002149041668108) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 855768596964950042) (lf 13758980291) (lf 13758980291)) (lf 7852564565)) (node (node (lf 1677910037) (lf 1135007173332877358) (lf 1677910037) (lf 1677910037)) (node (lf 1532083) (lf 8117423153333391573004) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 8117423167627042734118) (lf 48934106488855) (lf 48934106488855)) (lf 3277089)) (node (node (lf 34636831121435) (lf 1008926177123582030) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559979) (lf 972855591146553358) (lf 105016045559979) (lf 105016045559979)) (node (lf 6375989279) (lf 1044953867785797712) (lf 6375989279) (lf 6375989279)) (lf 3514795))) (node (node (node (lf 1384593) (lf 138552290615374) (lf 1384593) (lf 1384593)) (node (lf 8486322024707362447494) (lf 1022421581634715708) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713432342723) (lf 792716003158392854) (lf 112713432342723) (lf 112713432342723)) (lf 16980484269)) (node (node (lf 5436219409) (lf 6862963501421172195358) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 5903651734897633214476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 6789149504627947126816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056411)) (node (node (lf 14563877013) (lf 1135009372893036598) (lf 14563877013) (lf 14563877013)) (node (lf 12416491669) (lf 5534689832924518449166) (lf 12416491669) (lf 12416491669)) (node (lf 1108003719927611542) (lf 8117450194722365145136) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408175)) (node (node (lf 52231030431767) (lf 16913186902) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064438813) (lf 7305604288900155785236) (lf 33539064438813) (lf 33539064438813)) (lf 107598678076773038304280612) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 119855693643804) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 1022399588314824718) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 792714903646765076) (lf 4228341791) (lf 4228341791)) (lf 9076870067985174806694)) (node (node (lf 1155085) (lf 2064391) (lf 1155085) (lf 1155085)) (node (lf 15637815465) (lf 124807858077766) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 6493974574551758274586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15973843120)) (node (node (lf 14161240211) (lf 8043744273325080887326) (lf 14161240211) (lf 14161240211)) (node (lf 105015105904783) (lf 747674509326467084) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 8117423164328507850784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3293449)) (node (node (lf 981886983952621706) (lf 117660227125306) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015777091751) (lf 7010483402019495477262) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439131) (lf 8117423179721670639676) (lf 121510733439131) (lf 121510733439131)) (lf 3260743))) (node (node (node (lf 1155205) (lf 837764097751072812) (lf 1155205) (lf 1155205)) (node (lf 12013854883) (lf 1022435872735952918) (lf 12013854883) (lf 12013854883)) (node (lf 4228325425) (lf 882786897133862932) (lf 4228325425) (lf 4228325425)) (lf 614443)) (node (node (lf 43433863667727) (lf 100061195714588) (lf 43433863667727) (lf 43433863667727)) (node (lf 1417261) (lf 639588119208902668) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 7969786158045244817434) (lf 14564270279) (lf 14564270279)) (lf 2056439)) (node (node (lf 118208171548823) (lf 113261241024556) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526737) (lf 8117396131735627300876) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134467) (lf 8117414159328276348964) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 51129505521677) (lf 1135024767532449868) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653868811560468630) (lf 846754801579950094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155916) (lf 1044939574134685758) (lf 123160135155916) (lf 123160135155916)) (lf 3178841))) (node (node (node (lf 335889) (lf 12483338298) (lf 335889) (lf 335889)) (node (lf 88858040197222780681601030) (lf 1130524463487221792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 6493974572352735019030) (lf 1597507) (lf 1597507)) (lf 9224444023323630321834)) (node (node (lf 7600842271574581174406) (lf 126450682986524) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 6051207673089068548108) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698537163) (lf 8117450182627737239578) (lf 14698537163) (lf 14698537163)) (lf 2023543)) (node (node (lf 2214797333) (lf 1135019267960963118) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 882782499087351820) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038389123694614) (lf 990883183661285414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309861)) (node (node (lf 52229017165847) (lf 126457662455886) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399583387) (lf 6124994653782087483412) (lf 103916399583387) (lf 103916399583387)) (lf 15101296800) (lf 3506533))) (node (node (node (lf 1646761) (lf 1089620) (lf 1646761) (lf 1646761)) (node (lf 3288670247) (lf 124807186989116) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 828744801116946454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927759)) (node (node (lf 10805715085) (lf 7600842271570151194654) (lf 10805715085) (lf 10805715085)) (node (lf 34637904994343) (lf 6936669403027247153164) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 6789194540624220913696) (lf 121509793849485) (lf 121509793849485)) (lf 1139548161054703836)) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (node (lf 16443220133) (lf 7231790287708884205582) (lf 16443220133) (lf 16443220133)) (node (lf 12691760790363645214744) (lf 990888681219424304) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244337)) (node (node (lf 86441664369572064459407374) (lf 16913219674) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021037) (lf 693635712783958036) (lf 139100906021037) (lf 139100906021037)) (lf 128108474179749) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 1105948) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1022424877082640398) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309487) (lf 8117396136133673811988) (lf 105015911309487) (lf 105015911309487)) (lf 15638257893)) (node (node (lf 80999653353768227677749252) (lf 927828389891653660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959791659) (lf 124809066037336) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 7231844337501482516506) (lf 1646665) (lf 1646665)) (lf 974947)) (node (node (lf 83418980732527781374738436) (lf 119857371365406) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010555477762724118670) (lf 6936768482219049484300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 8117459193125526880288) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3162383)) (node (node (lf 33537319477275) (lf 1135026965347778618) (lf 33537319477275) (lf 33537319477275)) (node (lf 135802102669479) (lf 8117306060842591354894) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820175514) (lf 891816086621175868) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3490125))) (node (node (node (lf 122887) (lf 837765192095219719) (lf 122887) (lf 122887)) (node (lf 10773096719422698307588) (lf 1130506870898262042) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516145) (lf 81370169344020) (lf 516145) (lf 516145)) (lf 2056429)) (node (node (lf 87420906365067) (lf 12482723868) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538393350157) (lf 6051198665889813790732) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 828746999200677914) (lf 15638143177) (lf 15638143177)) (lf 2056419)) (node (node (lf 118209782145171) (lf 117659287601196) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879686313) (lf 846753701128798220) (lf 11879686313) (lf 11879686313)) (node (lf 981902380672499858) (lf 6936768496512700645414) (lf 981902380672499858) (lf 981902380672499858)) (lf 3473693)) (node (node (lf 51131384569877) (lf 16913104972) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416639129) (lf 855762000834707470) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 107758448410692) (lf 52232909938767) (lf 52232909938767)) (lf 3342681))) (node (node (node (lf 1253511) (lf 1026932871938015239) (lf 1253511) (lf 1253511)) (node (lf 127005338443943) (lf 1022424878693253158) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713411) (lf 7231844335302459260950) (lf 13624713411) (lf 13624713411)) (lf 1941733)) (node (node (lf 2214731791) (lf 14362001436) (lf 2214731791) (lf 2214731791)) (node (lf 130304007577741) (lf 6936651388628737638412) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 990876586591518746) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986798679)) (node (node (lf 5972959257) (lf 11677630510) (lf 5972959257) (lf 5972959257)) (node (lf 12685090995) (lf 891789698342109196) (lf 12685090995) (lf 12685090995)) (node (lf 119311441649815) (lf 8117396151526836600880) (lf 119311441649815) (lf 119311441649815)) (lf 3309863)) (node (node (lf 17044242358287) (lf 14630469716) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029098) (lf 8117243013746342936596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811075) (lf 3359083))) (node (node (node (lf 1812045835) (lf 123159664713814) (lf 1812045835) (lf 1812045835)) (node (lf 3825541157) (lf 990896378270679102) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 855766397941694486) (lf 1630279) (lf 1630279)) (lf 7449731119)) (node (node (lf 1204243) (lf 7600896314765679738910) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 693631314737446924) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 8117360113933724549152) (lf 130306960629901) (lf 130306960629901)) (lf 778303)) (node (node (lf 50031738740763) (lf 16912924726) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098979476094877844) (lf 5903633721598635327502) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 123709622509721) (lf 8117414170323392626744) (lf 123709622509721) (lf 123709622509721)) (lf 3277113)) (node (node (lf 88521357582479) (lf 16913301604) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341815) (lf 6936696429023057936404) (lf 4228341815) (lf 4228341815)) (lf 9003074083391570215076) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 105014032031887) (lf 1022424876948422668) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 720657310548230164) (lf 4228309023) (lf 4228309023)) (lf 131407277777095)) (node (node (lf 13624254603) (lf 14630821978) (lf 13624254603) (lf 13624254603)) (node (lf 11879653543) (lf 124807723745348) (lf 11879653543) (lf 11879653543)) (node (lf 127007486189767) (lf 891795195900248086) (lf 127007486189767) (lf 127007486189767)) (lf 16040911023)) (node (node (lf 10403094675) (lf 1135009371282423838) (lf 10403094675) (lf 10403094675)) (node (lf 97318524510351) (lf 7010483400919983849484) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 828750298675085344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3514795)) (node (node (lf 120407194820747) (lf 1135020368277913658) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638441930775) (lf 675618015739559950) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909905947) (lf 891813887597920312) (lf 52232909905947) (lf 52232909905947)) (lf 3473723))) (node (node (node (lf 1597587) (lf 837756401169678366) (lf 1597587) (lf 1597587)) (node (lf 123156108083344) (lf 1022424877485293588) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015844192414) (lf 846758100114833428) (lf 105015844192414) (lf 105015844192414)) (lf 15638241449)) (node (node (lf 112711552835723) (lf 11543085084) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234443) (lf 5903597691702104670220) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 720660609083113498) (lf 5436416069) (lf 5436416069)) (lf 679987)) (node (node (lf 47832447049751) (lf 7896026213243641315372) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959233624260750) (lf 8117360102938608271372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010252492816) (lf 7010510435711887654948) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227925)) (node (node (lf 33537051025421) (lf 1008919579919499340) (lf 33537051025421) (lf 33537051025421)) (node (lf 135802505322647) (lf 792711605111881742) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398294557) (lf 891817185193279550) (lf 51133398294557) (lf 51133398294557)) (lf 3244369))) (node (node (node (lf 1237127) (lf 927843786880041018) (lf 1237127) (lf 1237127)) (node (lf 11611218085) (lf 137999044821018) (lf 11611218085) (lf 11611218085)) (node (lf 4094042145) (lf 6789095455934860443670) (lf 4094042145) (lf 4094042145)) (lf 1958091)) (node (node (lf 96217938911371) (lf 113255335444508) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238057828838834188) (lf 7010429357724455305228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 7969840201240773361690) (lf 5167996939) (lf 5167996939)) (lf 1728691)) (node (node (lf 7896026205551489900678) (lf 126455380754476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840803) (lf 7305766414088694906892) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 8117414160427787976742) (lf 1761367) (lf 1761367)) (lf 3178785)) (node (node (lf 1302559) (lf 1008923978100293710) (lf 1302559) (lf 1302559)) (node (lf 11584834534455803985946) (lf 8117459183229922230286) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087583) (lf 972886377472131142) (lf 6376087583) (lf 6376087583)) (lf 3490139))) (node (node (node (lf 1384581) (lf 1026933973664432206) (lf 1384581) (lf 1384581)) (node (lf 6715398561535624495238) (lf 1022424879901212728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8338874188302428700867) (lf 747680007824130070) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906676941)) (node (node (lf 5435957261) (lf 16913268764) (lf 5435957261) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 7969669056758351577100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 8560280126788628873242) (lf 51132727140365) (lf 51132727140365)) (lf 16577650871)) (node (node (lf 14563877015) (lf 1135033561612337198) (lf 14563877015) (lf 14563877015)) (node (lf 12685090981) (lf 972854491634925580) (lf 12685090981) (lf 12685090981)) (node (lf 972895731106496662) (lf 855780691592855600) (lf 972895731106496662) (lf 972895731106496662)) (lf 3506477)) (node (node (lf 52231030431771) (lf 119861129461846) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548349) (lf 6789095454835348815892) (lf 1548349) (lf 1548349)) (lf 1876069) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 102263641554972) (lf 286739) (lf 286739)) (node (lf 855771900802187406) (lf 1130524462145044492) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576148527) (lf 7010510426915794632724) (lf 34638576148527) (lf 34638576148527)) (lf 135805189808295)) (node (node (lf 11476885643) (lf 138553767010404) (lf 11476885643) (lf 11476885643)) (node (lf 12416524453) (lf 1044959921273897028) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1044917583902130198) (lf 127008023044291) (lf 127008023044291)) (lf 15973843176)) (node (node (lf 12013723795) (lf 8043708244528061857822) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 8117288045344570212364) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 7231979448788838760480) (lf 44535523106831) (lf 44535523106831)) (lf 3211529)) (node (node (lf 837756402512576650) (lf 8043744288718243676218) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730988573316399126) (lf 8117261024846317568014) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765561280206010400794) (lf 7305766440476973973564) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3547567))) (node (node (node (lf 172037) (lf 981871586225405959) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 1130507970141470742) (lf 11208532131) (lf 11208532131)) (node (lf 4228358193) (lf 8117423157731438084116) (lf 4228358193) (lf 4228358193)) (lf 909387)) (node (node (lf 918828891447050372) (lf 837769590141796380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550758563) (lf 639588118269378572) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 6789194537325686030362) (lf 7047094345) (lf 7047094345)) (lf 2007267)) (node (node (lf 84023517546408279848181766) (lf 102266124582956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3288719377) (lf 7305739392490930634764) (lf 3288719377) (lf 3288719377)) (node (lf 6107603027) (lf 792723700679311396) (lf 6107603027) (lf 6107603027)) (lf 3277079)) (node (node (lf 33537319477269) (lf 13690896460) (lf 33537319477269) (lf 33537319477269)) (node (lf 9076653869361651925142) (lf 828740403070435342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 8117540274411494113342) (lf 139103322218715) (lf 139103322218715)) (lf 3473749))) (node (node (node (lf 204807) (lf 123157785665594) (lf 204807) (lf 204807)) (node (lf 1368103) (lf 1022421579755667488) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 8117261029244364079126) (lf 466993) (lf 466993)) (lf 2056395)) (node (node (lf 6420178585566483398790) (lf 13825064988) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460059301) (lf 666609716973174796) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698520779) (lf 7969849208440028119066) (lf 14698520779) (lf 14698520779)) (lf 16980549861)) (node (node (lf 2214797335) (lf 102266258800686) (lf 2214797335) (lf 2214797335)) (node (lf 1466531) (lf 855760901323079692) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 855775194974240806) (lf 52232641372183) (lf 52232641372183)) (lf 3178789)) (node (node (lf 52229017165851) (lf 119860592590926) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 990869989656068110) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890961569) (lf 120952588042320) (lf 123709890961569) (lf 123709890961569)) (lf 3375461))) (node (node (node (lf 1646737) (lf 117656670355540) (lf 1646737) (lf 1646737)) (node (lf 8486322024707295297670) (lf 1022424880169648188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 8117360108436166410262) (lf 125907840311491) (lf 125907840311491)) (lf 15906480301)) (node (node (lf 9731956877) (lf 774706002963824670) (lf 9731956877) (lf 9731956877)) (node (lf 8707709974640019669132) (lf 6125012663782550487052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 7010510433512864399392) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056379)) (node (node (lf 12416458905) (lf 8043744286519220420662) (lf 12416458905) (lf 12416458905)) (node (lf 16443187365) (lf 5682263785514463297550) (lf 16443187365) (lf 16443187365)) (node (lf 1777753) (lf 882802290296651824) (lf 1777753) (lf 1777753)) (lf 3457327)) (node (node (lf 52231030431759) (lf 15034171482) (lf 52231030431759) (lf 52231030431759)) (node (lf 4094009373) (lf 693635711844433940) (lf 4094009373) (lf 4094009373)) (lf 107598678076771388835266596) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 125353251864604) (lf 1597573) (lf 1597573)) (node (lf 18144022470681) (lf 1130488178395004942) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228309039) (lf 8117360107336654782484) (lf 4228309039) (lf 4228309039)) (lf 1908841)) (node (node (lf 42333143932939) (lf 2064519) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637881001) (lf 124809065988176) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 6789122479731647971354) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15973810352)) (node (node (lf 7748434236364146507923) (lf 1008923974879068190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 7969741114352389636108) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 855771896439357472) (lf 113813078204559) (lf 113813078204559)) (lf 3326217)) (node (node (lf 981886983751221386) (lf 1135024766324490298) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015777091735) (lf 7231844330904412749838) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 855787289602146364) (lf 121510733373595) (lf 121510733373595)) (lf 3375437))) (node (node (node (lf 1220741) (lf 918828887084204039) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 124804636852246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228325409) (lf 8117459186528457113620) (lf 4228325409) (lf 4228325409)) (lf 13355938164704931299370)) (node (node (lf 81604190059559036492267526) (lf 981884780365135900) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055131685) (lf 5534689831825006821388) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012103) (lf 8117360110635189665818) (lf 15638012103) (lf 15638012103)) (lf 2023651)) (node (node (lf 118209782161559) (lf 1135020367338389548) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702701) (lf 828739303558807564) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 855774094523088932) (lf 14430134419) (lf 14430134419)) (lf 3375389)) (node (node (lf 51131384602653) (lf 119860458373196) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515577) (lf 7305766415188206534670) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 891820483728162884) (lf 138553499295962) (lf 138553499295962)) (lf 3211609))) (node (node (node (lf 598057) (lf 138550948454458) (lf 598057) (lf 598057)) (node (lf 88859811120682653817520134) (lf 124805307940896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4765294659) (lf 6789122477532624715798) (lf 4765294659) (lf 4765294659)) (lf 7315693645)) (node (node (lf 7600842271574514024582) (lf 688156) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 6124994649384040972300) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 882790195668746266) (lf 13893197963) (lf 13893197963)) (lf 974951)) (node (node (lf 3825410069) (lf 8043708253324154880046) (lf 3825410069) (lf 3825410069)) (node (lf 12282388627) (lf 891789697402585100) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 972868785286086694) (lf 119311441748167) (lf 119311441748167)) (lf 3162407)) (node (node (lf 34636831121423) (lf 16913121358) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911276715) (lf 6493929535256949604372) (lf 105015911276715) (lf 105015911276715)) (lf 15101264032) (lf 3424615))) (node (node (node (lf 7379454317793767374980) (lf 16912523348) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 1022424880303865918) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 8117414151631694954518) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449927727)) (node (node (lf 11879456909) (lf 6863008537417445982238) (lf 11879456909) (lf 11879456909)) (node (lf 26941189316623) (lf 7010456379322219577356) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 6936768493214165762080) (lf 130306960629957) (lf 130306960629957)) (lf 1139548161054703804)) (node (node (lf 32437673631771) (lf 15033876534) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777896962130068) (lf 8117234003248553295886) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1549287205854838808) (lf 96763332132912) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3408183)) (node (node (lf 88521357615255) (lf 15302656100) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091053) (lf 6125039689778361270292) (lf 16980091053) (lf 16980091053)) (lf 9003074085041039229124) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 16912523292) (lf 1204363) (lf 1204363)) (node (lf 123705863954577) (lf 1022435872199081998) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911309471) (lf 828743701605318676) (lf 105015911309471) (lf 105015911309471)) (lf 128108608659625)) (node (node (lf 81000833945388945089052676) (lf 981871586225405980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959808043) (lf 124809334472796) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 7305631313796454940698) (lf 4899528773) (lf 4899528773)) (lf 974931)) (node (node (lf 10182981044251920580612) (lf 1135026963468730398) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8781505959783715651750) (lf 7231916387398939181068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855776895118) (lf 891800693458386976) (lf 130855776895118) (lf 130855776895118)) (lf 3244303)) (node (node (lf 51129505521691) (lf 15033909306) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015642841239) (lf 8117315068041846112270) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224362949183415074970) (lf 990895278289190972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3539277))) (node (node (node (lf 188423) (lf 11678031918) (lf 188423) (lf 188423)) (node (lf 10773348921001831055364) (lf 1130507970409906202) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 516129) (lf 8117540251321749930004) (lf 516129) (lf 516129)) (lf 1941707)) (node (node (lf 96216999387275) (lf 138550947823644) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538124849165) (lf 6124985642184786214924) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 7969822186842263846938) (lf 1663051) (lf 1663051)) (lf 2056403)) (node (node (lf 118209782210711) (lf 1135024765384966188) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879686289) (lf 7969840193544191967244) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076821) (lf 8117360117232259432486) (lf 51133264076821) (lf 51133264076821)) (lf 3490077)) (node (node (lf 51131384569869) (lf 963883575726997582) (lf 51131384569869) (lf 51131384569869)) (node (lf 101717040758936) (lf 7305793436785970806798) (lf 101717040758936) (lf 101717040758936)) (node (lf 6376087639) (lf 1044942872669454404) (lf 6376087639) (lf 6376087639)) (lf 3359067))) (node (node (node (lf 1384583) (lf 13691297868) (lf 1384583) (lf 1384583)) (node (lf 127005875314855) (lf 1022418282294476848) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161584323) (lf 8117288050842128351254) (lf 14161584323) (lf 14161584323)) (lf 2072813)) (node (node (lf 3288473615) (lf 123159932780572) (lf 3288473615) (lf 3288473615)) (node (lf 103915460010125) (lf 7010438364923710062604) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 84668704227354) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 5973155865) (lf 1135024765519183918) (lf 5973155865) (lf 5973155865)) (node (lf 12416606373) (lf 972854491232206860) (lf 12416606373) (lf 12416606373)) (node (lf 135804250415255) (lf 828759094768107568) (lf 135804250415255) (lf 135804250415255)) (lf 3375405)) (node (node (lf 34636696870935) (lf 138553095569492) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150620029082) (lf 675621314274443284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1876195) (lf 3391851))) (node (node (node (lf 1812062219) (lf 14362386518) (lf 1812062219) (lf 1812062219)) (node (lf 7046766629) (lf 1130524465500487742) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 8117423158830949711894) (lf 56630687899719) (lf 56630687899719)) (lf 1958119)) (node (node (lf 1543675923) (lf 837756397747126302) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 6125039685380314759180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 792721501656055840) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1720439936224313406)) (node (node (lf 85232590831888008332066826) (lf 7600977394952135344186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675118133396) (lf 6936651389728249266190) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 119311374549144) (lf 846777891324133432) (lf 119311374549144) (lf 119311374549144)) (lf 3309881)) (node (node (lf 105014166282391) (lf 16913317990) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341807) (lf 7010483405318030360596) (lf 4228341807) (lf 4228341807)) (lf 1892455) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 105014031999119) (lf 1022425976460066828) (lf 105014031999119) (lf 105014031999119)) (node (lf 516151) (lf 7231862348601457147924) (lf 516151) (lf 516151)) (lf 135805324288199)) (node (node (lf 10403045515) (lf 1835141) (lf 10403045515) (lf 10403045515)) (node (lf 12416524455) (lf 1022435875822960708) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 990874387568263190) (lf 127008023060679) (lf 127008023060679)) (lf 16040714415)) (node (node (lf 12013707411) (lf 7600977379558972555294) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155303) (lf 7231844329804901122060) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097415308) (lf 7010609512704666730528) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3547567)) (node (node (lf 120409073901723) (lf 963872580610719802) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 5903651735997144842254) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955625001034) (lf 8117540271112959230008) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3506491))) (node (node (node (lf 1597603) (lf 918821194462494750) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 1130524462681915412) (lf 1335331) (lf 1335331)) (node (lf 105015844126878) (lf 7231979442191768993812) (lf 105015844126878) (lf 105015844126878)) (lf 1049465172316979368)) (node (node (lf 112711552868493) (lf 138550008184860) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452195) (lf 6936615359831718608908) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 8117306067439661121562) (lf 5973286981) (lf 5973286981)) (lf 13651122103079349665842)) (node (node (lf 84022336846697872777953286) (lf 1135007173198659628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 792710506539778060) (lf 1450033) (lf 1450033)) (node (lf 1513254010118275088) (lf 8117315080136474017828) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3162391)) (node (node (lf 51129237069837) (lf 113263388508236) (lf 51129237069837) (lf 51129237069837)) (node (lf 135801968320663) (lf 8117360104038119899150) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398229021) (lf 891817186132803646) (lf 51133398229021) (lf 51133398229021)) (lf 3260753))) (node (node (node (lf 1368199) (lf 102263641767994) (lf 1368199) (lf 1368199)) (node (lf 15369314469) (lf 1022413883174158368) (lf 15369314469) (lf 15369314469)) (node (lf 499761) (lf 6936669408524805292054) (lf 499761) (lf 499761)) (lf 1958059)) (node (node (lf 113810124955787) (lf 963883575726948380) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390292645) (lf 666609716033650700) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 8117414153830718210074) (lf 6107553867) (lf 6107553867)) (lf 9224480056518695862450)) (node (node (lf 7896026205551422750854) (lf 16912842796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 855760900383555596) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 846767995719483430) (lf 52232775721031) (lf 52232775721031)) (lf 3211553)) (node (node (lf 18144022454295) (lf 117661569302606) (lf 18144022454295) (lf 18144022454295)) (node (lf 11584825526706189451290) (lf 990869989521752078) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376054863) (lf 990900775981645894) (lf 6376054863) (lf 6376054863)) (lf 3539291))) (node (node (node (lf 1646725) (lf 13825515598) (lf 1646725) (lf 1646725)) (node (lf 8486285992611741450374) (lf 1130524465097834552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 6936768487716607623190) (lf 1613893) (lf 1613893)) (lf 15906676909)) (node (node (lf 3288604689) (lf 15301640220) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 8117243009348296425484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 8117306070738196004896) (lf 51132458639373) (lf 51132458639373)) (lf 135805122822326)) (node (node (lf 10805780629) (lf 16912859182) (lf 10805780629) (lf 10805780629)) (node (lf 12685090965) (lf 8560262104693537964044) (lf 12685090965) (lf 12685090965)) (node (lf 1108004270019068054) (lf 8117423173124600873008) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522861)) (node (node (lf 34636696838159) (lf 1135026967226826838) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094124077) (lf 6936669407425293664276) (lf 4094124077) (lf 4094124077)) (lf 57731139018789) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159112134684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802154638) (lf 137998105296908) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228341815) (lf 8117315071340380995604) (lf 4228341815) (lf 4228341815)) (lf 9076870068535266394310)) (node (node (lf 13624369291) (lf 2064389) (lf 13624369291) (lf 13624369291)) (node (lf 15637749925) (lf 124807857963078) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 6051252716781923729434) (lf 127008023109831) (lf 127008023109831)) (lf 130857723297968)) (node (node (lf 14161207443) (lf 1008919576832491550) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 720652912501719052) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784527) (lf 7305766425083811184672) (lf 52232238784527) (lf 52232238784527)) (lf 3227913)) (node (node (lf 981871590588432522) (lf 1008923976758116410) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091763) (lf 693632414249074702) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 855787288662622268) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424579))) (node (node (node (lf 303109) (lf 981871589245796382) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 1022424877619511318) (lf 11476967587) (lf 11476967587)) (node (lf 4228358177) (lf 855765299369590804) (lf 4228358177) (lf 4228358177)) (lf 909355)) (node (node (lf 918828891648401540) (lf 918834384642424860) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550758539) (lf 7969633027961332547596) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 6936768489915630878746) (lf 7047159881) (lf 7047159881)) (lf 2007251)) (node (node (lf 84023517546408279781031942) (lf 1135009372221947948) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11215841098488869093392) (lf 828739302619283468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 8117396144929766834212) (lf 6107619411) (lf 6107619411)) (lf 3293463)) (node (node (lf 51129505521685) (lf 138552155996236) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076626847213796245654) (lf 7010609502809062080526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139103053766861) (lf 972881979425620030) (lf 139103053766861) (lf 139103053766861)) (lf 3490133))) (node (node (node (lf 598023) (lf 1026922976333217799) (lf 598023) (lf 598023)) (node (lf 30239724216359) (lf 1130507970812559392) (lf 30239724216359) (lf 30239724216359)) (node (lf 466977) (lf 693636812295585814) (lf 466977) (lf 466977)) (lf 2056363)) (node (node (lf 7600770206283894702214) (lf 138552290164764) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 5682272791614206427148) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 8117423161029972967450) (lf 13758980235) (lf 13758980235)) (lf 2072821)) (node (node (lf 3825410071) (lf 1135009372356165678) (lf 3825410071) (lf 3825410071)) (node (lf 1466515) (lf 882782498147827724) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 8117450189224807006246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195173)) (node (node (lf 18144022421519) (lf 1135026966689955918) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648939) (lf 5682272796012252938260) (lf 103916399648939) (lf 103916399648939)) (lf 15101296856) (lf 3424613))) (node (node (node (lf 1384601) (lf 119855693643860) (lf 1384601) (lf 1384601)) (node (lf 1384489) (lf 124807186874428) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 792716004097916950) (lf 125907840344261) (lf 125907840344261)) (lf 1957999)) (node (node (lf 10805715087) (lf 94568603549726) (lf 10805715087) (lf 10805715087)) (node (lf 8707709976289488437388) (lf 6493947545257412608012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 8117315077937450762272) (lf 121509793849541) (lf 121509793849541)) (lf 139104664395965)) (node (node (lf 14563942553) (lf 117659958689846) (lf 14563942553) (lf 14563942553)) (node (lf 16443187349) (lf 5903624714399380570126) (lf 16443187349) (lf 16443187349)) (node (lf 48934106603593) (lf 891809488611885104) (lf 48934106603593) (lf 48934106603593)) (lf 3522863)) (node (node (lf 86441664234464075638292494) (lf 125358956118106) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685107373) (lf 7969687075554907602964) (lf 12685107373) (lf 12685107373)) (lf 130307766132933) (lf 3473779)))) (node (node (node (node (lf 1138823) (lf 125351036682247) (lf 1138823) (lf 1138823)) (node (lf 2214846493) (lf 1130491476929937422) (lf 2214846493) (lf 2214846493)) (node (lf 4228309023) (lf 792714904586289172) (lf 4228309023) (lf 4228309023)) (lf 57731273498697)) (node (node (lf 42334217707533) (lf 819741997224149020) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 15234482256) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 6936696432321592819738) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15839592624)) (node (node (lf 1220629) (lf 1135024764445442078) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 8117315066942334484492) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 8117450185926272122912) (lf 131405532684431) (lf 131405532684431)) (lf 3195149)) (node (node (lf 18143888236565) (lf 1008926175781404730) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505339063) (lf 720654011073822734) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020867820241098) (lf 8560145037491505184828) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3440973))) (node (node (node (lf 1351813) (lf 11543814188) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 137998776385558) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 891794096388620308) (lf 516153) (lf 516153)) (lf 1958125)) (node (node (lf 81605370651179753903570950) (lf 918836583665713180) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 24741897609229) (lf 5682263784414951669772) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 792718203121172506) (lf 14564270277) (lf 14564270277)) (lf 2023635)) (node (node (lf 100615985488019) (lf 981879282807242796) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702697) (lf 7010609501709550452748) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 8117423166527531106340) (lf 14698569923) (lf 14698569923)) (lf 3391773)) (node (node (lf 33537050976269) (lf 1135026966555738188) (lf 33537050976269) (lf 33537050976269)) (node (lf 1405154423445192728) (lf 855761999895183374) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 138553297944780) (lf 891820484667686980) (lf 138553297944780) (lf 138553297944780)) (lf 3227993))) (node (node (node (lf 79791760605869320014184452) (lf 927853682350473292) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 127004935774371) (lf 137999447474208) (lf 127004935774371) (lf 127004935774371)) (node (lf 97322144410151951708749891) (lf 6936696430122569564182) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 7315693613)) (node (node (lf 1187857) (lf 16912121884) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 6493929530858903093260) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 8117459189826991996954) (lf 14698504387) (lf 14698504387)) (lf 974935)) (node (node (lf 5972893717) (lf 113261375242286) (lf 5972893717) (lf 5972893717)) (node (lf 12550824099) (lf 7969885229540465754124) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 6936804530807277813808) (lf 119311441748119) (lf 119311441748119)) (lf 3227943)) (node (node (lf 52229017165839) (lf 14362001492) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015911276699) (lf 6789077440436839301140) (lf 105015911276699) (lf 105015911276699)) (lf 827491) (lf 3457383))) (node (node (node (lf 1138699) (lf 981902375437156438) (lf 1138699) (lf 1138699)) (node (lf 7046766631) (lf 124807321092158) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 846759199626461206) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 909391)) (node (node (lf 11879587985) (lf 7896026205547059920926) (lf 11879587985) (lf 11879587985)) (node (lf 34637904994319) (lf 7969687071156861091852) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 7010555469509138186272) (lf 121509793800333) (lf 121509793800333)) (lf 1139548160517701820)) (node (node (lf 50029859676187) (lf 125356540198966) (lf 50029859676187) (lf 50029859676187)) (node (lf 1098981675520901284) (lf 666610816484802574) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1549287205720621080) (lf 990888681353740336) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3424567)) (node (node (lf 88521357615247) (lf 15436873830) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551150198956) (lf 6493974571253223391252) (lf 138551150198956) (lf 138551150198956)) (lf 9003074085041039229092) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 774706006386376734) (lf 1335435) (lf 1335435)) (node (lf 88521290481808) (lf 124804099981326) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 7010609506107596963860) (lf 105015911243935) (lf 105015911243935)) (lf 15638257865)) (node (node (lf 81000834017446539126980612) (lf 10603446300) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 138003474006108) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 720660608143589402) (lf 5436416071) (lf 5436416071)) (lf 974899)) (node (node (lf 10182981046451145187332) (lf 15033679902) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8781442908838841073806) (lf 7305703363693911605260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855776862350) (lf 990879885126402080) (lf 130855776862350) (lf 130855776862350)) (lf 3260687)) (node (node (lf 15944730714125) (lf 125356808634426) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 6936768483318561112078) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020317460381850) (lf 990895278423507004) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457359))) (node (node (node (lf 319495) (lf 837769590141796359) (lf 319495) (lf 319495)) (node (lf 10773348923201055662084) (lf 1022424877887946778) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4094107697) (lf 990873288190951444) (lf 4094107697) (lf 4094107697)) (lf 1941675)) (node (node (lf 96217938927759) (lf 112155823800348) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 6493920523659648335884) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 8117396139432208695322) (lf 5302231115) (lf 5302231115)) (lf 2056371)) (node (node (lf 6715326495144419672198) (lf 119858310889516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 797232803100295312) (lf 8117414146134136815628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 792724800190939174) (lf 48933972254741) (lf 48933972254741)) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 981897974504915022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638710399003) (lf 882783597659455502) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909938719) (lf 8560262135479863541828) (lf 52232909938719) (lf 52232909938719)) (lf 3391835))) (node (node (node (lf 1646727) (lf 113258623828046) (lf 1646727) (lf 1646727)) (node (lf 100617059360931) (lf 1022424879364341808) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624729795) (lf 720658410059857942) (lf 13624729795) (lf 13624729795)) (lf 1941709)) (node (node (lf 5435957263) (lf 14630469660) (lf 5435957263) (lf 5435957263)) (node (lf 130304812884133) (lf 7231799293808627335180) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921869) (lf 8117540254620284813338) (lf 44535388921869) (lf 44535388921869)) (lf 7986667575)) (node (node (lf 10268893333) (lf 119858445107246) (lf 10268893333) (lf 10268893333)) (node (lf 12416606357) (lf 990868890010124300) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 7010609521500759752752) (lf 118211661586583) (lf 118211661586583)) (lf 3391789)) (node (node (lf 52228882915351) (lf 1835092) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150619963546) (lf 5903651739295679725588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892579) (lf 3441003))) (node (node (node (lf 9597722763) (lf 14362402902) (lf 9597722763) (lf 9597722763)) (node (lf 3825606697) (lf 124807321206846) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 855766398881218582) (lf 56630687948871) (lf 56630687948871)) (lf 1958095)) (node (node (lf 1812111379) (lf 8043618172535514284062) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943849737030778894) (lf 6493974566855176880140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990904631520952460) (lf 6936804522011184791584) (lf 990904631520952460) (lf 990904631520952460)) (lf 3162371)) (node (node (lf 102815008776339) (lf 7896125300132025040954) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098981675520786580) (lf 7010438366023221690382) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 123159866572952) (lf 855785089639366712) (lf 123159866572952) (lf 123159866572952)) (lf 3359035)) (node (node (lf 105014166282383) (lf 1022420478901846028) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 720657309608706068) (lf 4228341791) (lf 4228341791)) (lf 57731273252903) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25297 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c6c2e385cb122d3c6e4888f198b92272278bc351083a15a278ac6751e271b5437e4f11867a3bf2787c44d08a23412786c1ff0ba9259633c867112c926de26a80c7012126be0b7822491af12cc25b84649187235c46189af0b4a26da785c19703562be2784c67f099214725b8cb71185614346144c3b98762ddc2868c369e0f2eec6d5850d1b4d3c1602280470765316e5ca8c5b03b6326a4eec5a908d21dfa470cb8f16ee067c55948d791ae16a42d389dc91af235c2d188e08eff30c4669819f16a11c26384877e9e070c9c34947638fd21d8a780c0330072141a648cc9317ee067c57f451f8cfe147a5fac29d1c912bf66488afd033e2fd277fc2c90ca53bf633f86929b2f14bc2de85889b17362c6cb479f8fd21e7a6c5c5e71b153bee01a80330072309e6138d0d03562d0a77ccef71606067c64b4ef7832e06ac5794ef597be2dbc0f18c049daf14fc76b4ef38aaa1b1a526c0350066288c50181ab14993bc614d83e71c913bbe0198037066a0a7c1744ee586523b92776c6470d2537fe3b687848ffb37fc35347698ffa1da2775c30506160f8a774c5170d193b9e33e86109dcb0a6417d4ee38cfe1a323e8c7e90fa13b86376830b084d180633886008e1f1fc438780569d7b149475e80569d83015c760823a9dbf058c03a4edd860e099a76dc55b041d3b663d987278fea1c9a762c16d1d891fae3fc87eb0d4d3b3e10c8ecf0e553b5e76b811b0fef1ed4391c7f70e453b5e25385769dab03f409449e38b7a17044e249cb9396171c4f14e3782ca04fa38bce370e2d1dde3f987769da70bac1b282e88fdb1fcc3f686a68f6f1fc43db471b8fea1c6a768c2190f6e3b3e3f887489d6f3b3c75b89e69d9f16f42e389ce92d71004203896a9d9b03c47084ecb8fee1c5a764c13d075d3b1e0b78ec581ee01d2761c40f0822252a760c74f0e191c4602b87110f713af675e870e9d7f149c3db8ebd8fe21e9275dc04306493ae638e87518fe21d423e2c17100e9064e36b85bd0a5e16243e287cb0f0e20141e2862f0df906460c9801d03213ade2e089c89d6b0cd4759c68106413ac61e286df0b1d3abe1d983ab0216058c0a04ead84f208ea3c4c35906ae397a36fc7890f1a1f1a1c6c6df07191ec63f987b09c0705e42d38e029d571e343c447d78fd21f5a754c32905f939261fd8e489d4f396c3294e4f8bb2393a752c0f1019d0e36092838c9d4711fc3004ea18cba1bd274fc19d035e2fa274ec09908d213b274dc4c909f93a6625c80749d2f185434647338fea1cca74ac71100ad1df63e4877c9d2731bc2268c729d2318243134e8f826201d2384c7090eb93a3632f868c9d171a0434947e18fc218d2730c6ed0d8a0d5c1ac8e610b3d3a2629b80289d0f0aa43294e859cbe194a741c0cb0a391ef63fe87bc9d03123c1114e7f8cfe387a73ec10b028d392e37683511c9539ee3768351083a0f7273cc2931cef030419f4e7585260cfa729c6ed1ca515a6372813d076515962b486b70ac939ce33f85189ce319fc3294e6f89aa134401446038bb2180a736c5df0d06123c37086129cb3132472c4e6b85120a0c2fb4e698bbe178c13347db8e121f6c31a47058e0a1f12733c7f90f7d399626c8e609cc7023c0c48e6189ae00a272fc4cf099600a2380c7010f7d3976012818e88c7023c23181130051396e2f085e300511e663f487989cb319b470f4e578a5a168c2c34e558dca04f41d64e53830e37523b7c6c50ad51c1e383876e8fab1fcc3ea4e51853a0bea3eec7dd0c69393e23f86029c831bf472082fa9c9b18d43e187e90fc1392e20e83da9be737cc37e4e4986860f022a7c52b0a9d391e29886e5027a15aa722c5cd041d1db63f4876c9c870a7420882ff0dfa39063b687e9100538fe06a80d3003a01a40a04e3d84ca1a1413447118fce1c421bfc45909250dd61ba86b106fd38ee07b8224815300cc16b80a89c731c8c71bc7f70e8d38d62988598820f042408386c69c670d2c1ed4e31827e1b940a04e2f8d0202bc054865f010a0aac3294e2d86920eb2111c6e3044538ae35c86c50ac538a601a816900e9385630484b51c29389e2ef860b0ca53896116824a9c47012422f84c90921388625884fc9c3f1bb415186529c3b13243294e15808e385270dc047050e01d270cc29f0cda385e26686529c2b09a401384949c2705b410f4e11809212d403a4e0f9c1602ac33682e69c1b03cc10f4e0b806602a23a7c7f70e9d38261418047045a09a2703c3071c0b011c142826a9c070f1c352858c9c031ba433186cd0de9105e36c84170df937fe3f687f30f05376e2098de70f2f376c37e47038b5211a436580990bae17b43e787030ec21e5c162863309d91f8e3cd86350e0a1f8a6fec6870a4137ee0c081850051375e29886eb1bae167c26b84929bf31ff43bf47018e021ffa6fbc13d0421373e6e7859e9beb362c59b84e31b1d0b1632c82c49be7376c1e24df1827a159a6f7c34b06f937b6105830b041117d62ee85f49bd71cac3f8871c9bd31b943634de7882605d46f2c3eb1bc70a6c1e24de182f60f226efc6eb0a62134c2cb4ddd8dd6375a6edc7ff0f031fe43c042c581320b126ecc71b0fea1e826ebc4d31bab14c42cf47dd8ff21f726e9c17b07891fee3fe87fa9ba30fb404c81c09b9f14dc29c80288447177c34282630c25088611080690445) (q (ReplayFast.packedGroup 6 0xe540b183bca0133c9c2b350078d7240163628566a0070a7417e4e438962390a800c2a10ca53ffe114823a9ffb0b541254ffb861603c419f4ff987260c1c7cb4de98dda0d446f44ff785460f7a7fac09903853f761a88fdc9fe703cc057414582c205127f8c0ef01a53fbe34182610c253fb608c87230e513fae34186529fd302040c74fe7810e063a7f2c4191fc719e437e4fe18d9e0fc41a586f50c7e0f827efc27d1d293f0e32a8fc29fbb106c15483e29fb7130c2764fd98f7a1cd21f9c66b07e61bd27ebc26307653f5608581409fa70d443634e418cf239027e8c6830dc2123c3074fcf8d3e1bf27e6c6cf0de93f2e14f82ea9f930a7c1904fc7853e194a7e2c52d0b113f0e23485ec9f830d2c7948e329f7f39bc3294fbd816612fc17f87078e0e18d27ddcf2907c13ee637086c69f6f13247b8c6831ee13ed603f80289f6705e40c944178cee105a7d8c15f027d3ebe1a583e09f5b09242fb4fab84a20bea7d4c6e10c213e9e1a583dc9f4b0abc1ef4fa3816619ec17e4fa18e1e1c721c6c34307193e7e1a183c29f3b05940a24f9b8e861f1a7ccc0f30a013e5e143826a9d4f062c0c483d91d4d3e560b683bc9f27122c0144f9186960de27c7cd0b1a2a32947c6c3cd03213e2e16f86529f13058409f4f878492199c2fd4f858cca11d26f1c3e71bc53e0e1e684249f030d2c3634f7f87c20aa42144f7d811203527bdc2a31c653de60418e0a9eef09041734eeb899a3baa7bac5ab0ba53dce39e81c09ee3123c28c4f6f88ba11c27b6c78d0f493dae22c84909e8716c47a14f698976183a7b3c6df1e6d3d9609f801d01a938c603885311bba120c2bc85630aca042c7184f639cce161a7b0c21f0ba93d7e33186cd0de53d76701851a9eb70aa41924f458cc63d12762c4691d893d6604380cc9eaf042c7aac163027d3d4e389875b04a53d4615483da9e9f104c3cb8f369e9b021c06a4ea38caa3a8a762c5a31d8a38fa7a5c7ff1cce38fa7a4c12b1e8f1c9c3854f458d9a17d27a1c6690de53d060438ea49e7f021c0674f3d8c7a1bca79dc10b03193cd626485188f5f17a42a087af0fa53cce2d986f29e6319a42d786f29e17134c2d685969def1e7c3e14eeb8b56165a76ec52d1dab131c2c34ec58a821eac3e04eaf8aca158c29a813e9d5b14c42cb4ea388d217a21e4c29d0791395e07880d29c87116424a4e3f8986395a717c0411e69383e0208f329c07010c7984df18986380a6ebcf051d5d373e0198e2e8ff31bac6e747f58066383a3f9c6db1d451fc633c8e428fdf01246eb47038cb21c0a3f4c6e51be11f9e0d78f0a8fcb1bb477547e1835a3bda3efc03d1da918062ec86008fb3011c76e47cf85223b123e5c02f1d591e9e0228e3e8bd3175c2f44119805a046211ec02f047908ee017823a813f00ac04f409b8056026a04ec02b013904ae01e812a825300f4094412f807a04ba096c03d0259049e01e8126823b00b408e40b5807602d205bc03b016d02e601d80b884ab00fc12a4253807e094a08fc02d023d08fe017823e823700b408d4481808212023afc7f90ebd1cde3fc87368eb31f9c3ac471f8fce1c7a3c9c7e70f4d1e463f387928eaf1fc43ab472b8fe21caa392c7f10e491e363f887908ecf1e343b347438f1a1d0a39fc78d0e7d1ebe3e587ae8f371f2c3cd47418f961d0239ec7cb0e791f263f487e088af1fcc22b47ab8fe61eaa3ddc7f30f9d1e2e3c587ba8f531e2c3d4478f8f921f623adc7c90eb51d4e3e48752801f1fd400747558fea1d52353c7ef0d4d18d63f286348e2b1f7c31a44578f1e115a02bc71500ad1c4e38980568e1b1c3402b470b8e16015a79cc4690caa1b2c276809305da08dc2f64df3882219e40bc829d1be53cde2e2841302f60f0c35283c50c661a7c31786fd0f7f1ffc3fc87bf0b1d17ae2eb85ea8bdb175c2f64f2380923c8a790c0431e413c463308f1091af178446b4e37808a38da752c0431d493b9e2ef8ee69e03197c77e4eef8cbe3c0275ac29f1d693a863748ea09c6301147184e3d808e38f2054c0f5015139ae2ee8e6a86ff01241bf4e7d808a39f26eac6eb1ba938d63758e349c671bb47194e258506389270ac2891c290996023826484cf011c1334269808e09a2136c04704d9125602484948933012424c44938092124a248c0490921125e024849684d7011c135424b806e092a2cdc6eb0b351666375859887c71bb41f1459f8dd6167a2cbc6eb0b2d1676375859c815b00cc05640ab806602aa11ac5e3046911962f08464824300d409040d18086034206ac04301a9184e2ef8612828301140a04143808a050a0a3c045028d0516022814481a7010c06940cd80860332067c043019d02be01980ae827f011409f45f78bba17da2fcc5dd0bf118462ef86108c1f177c3074473807211ca238c03908e111de01c847688eb00e423a4479807211e21edc6ed07b50f7637683dc87bf1bb41ef43e18dda0f822fdc5dd0bf51be637486f88def1ba437b46f58dd21bd2379c6e90de539a63308eee8dff011c734400f8dfe003a79ac0eb1e67127c75e4f31819a0224797c08b0ca53cb624a85e108c21b1a795c6c7022a3c92794c64b055e0ab43638f278a6614d40144f258c963c9276bc15700623b5a792c6490122396a791c45f09253c8604580ce9e3f0aa420d83209e3b010c023831e9e37) (ReplayFast.packedGroup 6 0x191c18d46f98c7e1be2390c72109f93e167c2850289ff13fc2818665216545a61a88f508e831d040f8516781de3cfa3a0c741100904260b38121205604242ce516581e637260408e0a9b8b197c1498e9909f92f2e05282a501211cce5e58dc90a1a3712390c66d1c16141a0bec17d0e661c828b1c163072a04fa8b0ce950f7215d2711c51f1c8644ac71186830a39457e238912b08b614628aec65b0bed456e1478374a24b0edc8928126a2b312443088494a063044c818409d80f202728abc0d916354556037806b0449027606c809ca2a719942fb5151859e194a893c455224d453e2859126a29b01bc035821ea29708a412951498062129474a5147896601d28a2c4bb0d29450e25d914085df1514864411d8e460472172c2e50c7e0bba829c14b20a537ae6f58126a28305bc881513f8cc21a4a89ec5f30c4d44ee32d85f4a273182413450afa15e086289bc171077944d625c8474a26712d424a513182e212ec2be512f81e602aa896c0f31c1544ae22c84b108e144a607284e30139449e24f84809d9f05340e38ecf025144963be872e9fab07d47ea512380f2036405b5121a0c205021cec39d074a1b1a88fc07f01da02aa88ec2011139446e1cb838f0d8d44661478e10a22f041487b5033808240ca009c013003201d2008c011002e01d288ac10702410d761b6835d0d8d444e24f850b0a4540b6765902c8e4b1e943d187251d960464003809ca2230a5431346118d061842887c083010a194a886c50f03ae02da814c4b92051442e0ed82f5016944260ed9010a20f08147ac50c38cc2430a44ec1651fa9226e44d85c1113944160768e0aa20700cc079807487630fd41d8447788ba11da880c5150a2e194a87fc305061e194a87ec54b025143ee07f81189fbf0ae404f4f23804e122c13347f7896a182479145ff807e128c2ff87130eb609522b9c02f02a200f42578fde8237046c3fb8572a1f3042c71b50f782d6048287ac26721e7007c066423d84e208a411e50f1852a0a342fb50ef81120c140684e39843238e408d50ed8612099c00f80d0a1d701f405a47e18fc22adc0cd8ac2a1d319ac35690e787ea1bd2872c2e705da03d405550e3810e396a870c14b01fa049a86cc6b50d8607fc0fd83b29533436454684a51531437e076807f019901ee03d809aa1bb057c0818120a01f403c1de50db806200bc52c50d9895a12a45424ec184523b02816c72320593f261c98fc8a1af005c02c80aaa1ab01fc0684a9d8e5a04a238bc0e100f61c5a521ca9d033a290a514c53f1451434e0b090d183fa087a511ca230a7e29d21e1c3c3037e1cf43c350cf82a215240948ed90ae543360cc80e100f6071c38bc09b0e2e0862865c01d015543260a68128a18f12ec31350c5818214723d7c65508d21eba861c33d0d251e3e3c78712a17b00d485e4a5d80c2018c1124a49830a060472d49cb93c6272a523ca5d149211345234a5d889e114452e50c195262a6c2a58a34a17f0cd43474e2f8a1a38ba85ec1050102396a85dc7c71d560f0a7d6c6d11f59263e2de898e9d2312d474847118e2215ca7b6cf6d0a4542e631b863f064142de0b2855b216b12cc2be4e9185123a42859c45908e942c6269851c8abf157c2b086c6a15f1d1c3918118a15b0a1c13450ab81ea382a854c3510dc60eb2853c357055a0f6a852c5fb051e17d2851c66508da17ea850c66d05d9427e07a8500a13b03bc7ac509b808a010c1085097830e398484b5099899a16ac2cd5097830e42541f14e618d8a398284ac651055a0abc3fc50938cba1a5e1f88fcc8d2b1a5c31b86948fe717643f9509182c20502847c069027d39862cf84d91cc142362988562a117123c3708562a11309841d750879ca6061c32883e29fa71bb47e95085830e406a841c4d30a314206145833ea0ff04f42b2507d86921b941d6507b8c3619f43465079843615ec2ea50778fb61d72353c7c90d4d41d610e85d4a0e71f443e147d38f361f4a838c65d0de541be25c8478a0db0d24363506b845a0992834c6b906ed419e1a58def06ee05a40904fad8cce3eb27e0c6ed1f814196083904a9fd712542488e231fd5418e0a19061821e0434363505f80fe03b470580ab203e033482ec4c90d0e40da82dc023003e03bc0fd8161019a097c09f505981de07dc10f5057a0921c2a82ac1650ab60502829c53f01fa0472828c6370c8a1402283c5070c7a13fa827c4fb09e6194a826c357055a0f82825c1670241387623a84710cca3872824c7270eaa049c12981c505e20332823c02b01ca1c2a302c6050a2e124a822c6070ab21252821c4bb0c4e17ec820c65b0c4d321636885fa9077010401e8c84907320ec2078838a07f049c0068252a07b05b4112503b896a125a81cc6370c8a140a81bc66d1f8d40d607989aea067128c387476f8dca04f43b785688def1b8c34282630c210ec633586f687530ec435c83a880a3014402983b690df217c2e0886e888f111c683503182221b1a817c5590af940b608c8007013540ae0828120a05317cc23a5027810202aa812c7530e5d408e680844d19ed40861a68028a03f01fc07680cea03b1b0c35a83aea037134c2cf50199cde3faa80bc28d049517f6114823d04aa17942fe86269d3300e474c50158be611e2809c101024d404603e80b6a01f05a41be500d81e20c2c7708e02a017))) (q (q (ReplayFast.packedGroup 6 0x1cc13352218a5a4882938c6d11f0149869308d66837f085c0bb81bea4df08b4133526d8866112c68950af81fe054c857526b82f6483a8dfc353237d49a6269859aa4cf40c40c6526589a63a0a931c4211fad39562108e54a4c310d467d43fd87fa0a741e240bf817e03e292fc3e90536489c1f480991bc610e40e0525d87f63e7a747c20d041602fc74747d38fa6494a92dc3e907fa0a7492cc1792486495e36f83c4a4ab14c436352538b463f6a928c13d0415493e1aa8028a49b399c3c0924b8b1a18cc1e2524981020652923c74d0eaa094a922c2630755490e0bc9208a4831b8c13183aea47f0074090523d83f2087a91dc6870a3148be8188194a1cb42648db8dfa872f0e5c0b44249849248bc01090e4a473067c2a14e89a1323bac0c281811d113e1e1a68f86a46f0a5c3e45235896e11c2904c5a324114886263858ca36705ec8cec5a3098648827c3c2a12365116e14f845b0cda0a7c2ee8f870492467222dc5dd0cce3e1c22d922ea45b131c758519f8a0e12c427f4dd38a5a05ec2d184c3233e374a2fbcc85245a17da919c3e907ce229a918c021004a0632917cf871f5a48b625c8470a45713242814e178cbe385a914c6e11dcd489e04c8659058548960378069067d488e2878d6883e3085c05985c303e1488672692089927308c59f81ab1a11314e67e8c9303be314a90fcfa3241e399c3b547078cae1c1a90ec6590f91486e148833e97232e4462b81e91a1548660859162a42f06dc0dc8d08a42b484c63b8b7d83ae2df2909c1d3039e2eca5e8cc951a0a077c62a4b6fa42606dc5e88c0503d22dba909cb0f154a07a4568521185460d2c1f783e09ef70fbc7bd520f8a5a170c906c4c70b1d482e03580690779305615483de89f3305465a819f164913c627884f90ca54826296920789861632902d10f015535e66bc8d59088a3402901d0e501020bb2900c4c91d05116e22d8652a3ff03d405751fd8c6e47ee32284fca3e30a441de51ef88ce13f237cc6f907c12fde8f78bf7035e47c28fcc243005145a620d9168995f32bc67a4e5d804239727bfcf7f07b947de20f91c4a3eb324c0d28afe995f2c6c0cc8caea3e701b4038821ea3e32fdc0d18c9297ef2f8c0ce8bf6a3df33ec60a8197196947b660d8cbf033e2cca246c049091a00a28f5c28704cd3da62be90b51ed13d76323864b0ca23d728f4c1650281479e07b821e9faf1b8c7eb51e5808a010c107461d8c3a0a2c2fb4ea5863a3a941924e6b9cd609a28f1c35723060f8a70ec4d11c3947862be816502e20ea28efce6b04cd477628385030072397a8a9c02522a5476e1de837aa3b301bc143812106f5398684a8e6107c5475e1a8841d07c5475636b89d6a3a7197c33f84c91e12146488290b30a013a0e3438e82a3a30d2c8e7818302fe396c20f8f171caa1b9412f83691e4e3e028e7c2a9083e0f8a8e6c4c90cbe3c2488285028c6b130c31a87c91d561f0c6f84f639ec61ffa8e5c7850f0e1d8c39e82c308a207028e4c0810159419e1a59067020a37bc80b8378a0cf0d2c833824b00de0a340908378a0d31aa48344f7785423dda8e3c163028147161548e32a387030428f51c182060502383c67b06520a6438351bf854e097c11a51bd91aa26b404c8938a3770c9c34a51b9899a166a732c6c5069e39942cf51b78a6e135c2cb51b5a01e0dda8d9c241046946c632f84cd1dd61b0432951af8cfe1472383c4c70e0e3e8a8d6d183209946ae29887e8a3530a7c3308652a34f088c37b91a5896a124273fc66109a639fa3a0c6790b9602cc3a086fca34314c47755183803e008c0c745fd84e217f27dec67b1f7940662ef90189f771bb47dd4ea78dda3a9a71cc1531c7144960a791248bff09dc2ff4f298dda3ca2796c0491e59442e25791828647076c1914ecf82023b3a4cbc07d2215263e4c789968e2f066438b5043852a410a7a7c5c51e9d3b163658ec4a3230d0c8d0518b82a24642886c4a123153f7e0718fdea1fb037c88650ed82a243f2866c14d219940be07890ec8bb712ec81744578bb6115a8c9c165232544f6147913ca30f12d48c34bcb899e2f2a89cc28922713ffe1388ffe8c0b12d430247f38ce61fca822c4bb208941ee32d907a9fdf1b8c7f74ffd85163ff220bc5cb082d1f7e0a587de8c031b5430047d9850a1f628c7c0ed231d441603f9104a0d70a0c835502b82ce40aa877c0f121dd42ce25890b2a1ab03b486a4f878da23e1a7b5c4b11ed50dfe258837e9c4b00dc71251a38d0e032c19251a18536103c1e05021869e40828cfc7870e0a16328ced03709e20ba208dc15702353f2e19a8fca87e71b3c1f9519b8b82162a8ccc7010df9465e3718612a32b12ec2bf47c585221f128c9c55d028505a60b4836f22290e6e143839b0779454e238915308e91c2e25580eb0e1544f625c913ca323152c080812aa31f01fc80f8687019946363438f58a317151c2858480a31300f40a8870e9e5f03c406890ef1e5d461e3048492a30b18f428e5015897240528c1c28102ba1c3a8c0c6610d2145fe07a8dc89bb303c47ac45239bb2148a8bec6370c8e0b9a8bdc45b08e145e6047808d0ca545de26e912aa2eb19fc264865f0ca545ce3fc818900513e063768f80a2e3197c2648f0922df43fc8b6c0f11c0545ae25f84e89bd7059c10f4323a21204046f5431b8646) (ReplayFast.packedGroup 6 0x2a0453f8305043238e43a291710e4e44ac8768da6860b2a0453f81cf038e2eec6688f3f060a387487f48098cbe196c23c4725887a113c6c184511ad211246ca93390736058c63f82b305ae2d348668cd105b24ccc0b88a8114fe1c9419a88a10aaa073c5dd472584264b7c471471985ae2d322aac0f122da19fc069439b873619ac21e84491b2a11446b4844f1b064ccc474439b887a11246ca844f1b0611446b483651a720d6c1b4933306ce30bc0a9880900da03d40788b4d1b564cec40a8db31b562a0453f839b0956127c6d78da708b24114363855522610e6e40a8db31b5600b45408a7f0e3209c46a6839b0d8e117470785250e4a13747b74e0f8a12461c7834719977600ec6d5870f1d7a1c642848f07013a0dfc22c84dd08e741ec2394815977601e401d8dab005a09f4256870f1d7a1c647839129013a45dc6d1480986ca34e41ad829126660d9c6178153005a2a0453f833f1b9e1a045a68e0f177600ec03c8809267a36cc13e8e970c7e196c19288151b56386c256870f1d7a1c6478391290962368a99ece991b564cee6d184e3094a1c942934809808a20240e78c7e902b00e440a85e71b45383e5408a7f06120c146a6803f04e24cec87f8f211b5614248808e0f1b4d4cee32e868b07ee36cc6d583e3095a3cfc2848ebca67303a46d55337896e00e402180f10f894cce999933586ce30ba999c197035633445a6933185ae45fa71cc0fd043238e43a2853f0e4e368c09490ed0a8a3dac6d352df8ba216b496f8190a65f0d641f1532d8ab2147a995cea308d21f4a3c4c65f239e1b0c3c48e86a65314bc2dd8ed49fb7169c7ed51cb8cb202642d391caa64f197c3494e878dda3a1a94ac3ed2529485e0d59216a3c70ab48f14e178dd6385a4cbc0dd132d4ac632d92b0a5f31b5c97c47778dd61dda938c5dd24e13f0e3658fc2a55b197c956529b8c964a6a751c6cb1d454c9636589e0a647384403a93218086147a82bc03f20ad47de8fb80f1041d0e2e1a1838b17e9116e340833508b54c7e3408661066a1a4a318c65d0b5a1b3c37943c78f821f1c3f68eab0c620f1a6e2c65f0d1a3714349531d846209b298dc6cf1e854a9633192a4a633019401b803500c60ef41ba531789a63dc298ad1c9015a13646ea4dfd819637f23f1c4bf0fc54c4e14e83c0a6230cd421153018dc24c02982c3e926094c3e22c8472a17f198434090bea56319f49584fbf8cfe3efa986c5d70caa19e414e87c89f731ba47dc530b8cc2134c33f8efd1dc6146419d8e10a3f715f432f84bb096e47ec7464f4b9e961bf2380d2fd0b821c024f3c5c913cd4c2614f8681066a0c72983ceab100e1e1c382852f0b7a1bf4316858ea60b05e47cf53038cba3bf2903c5a7240d4c06247856aa5ff19fc74652778b4a49da97ec6770b821bf297dc5990b361abc79e52f98cee171c37e52f789a637746ec91ae8c1f19e430752f5853e0c7a7b9cf730f0d1c2638492268c1f19dc4ac44878c3e1b8433e84870c1d4bce2b685d488db199472f846d0051057e0af814288db11b427e52f185460cfa977c65b23f31b448fc52eda5b61e12975c09916713f1e340868c9f731a1c7e347778bbe1dda3c1d2b70de5043608681468eef14c47dc438b84a21e0c3bb838aa5d3008c0c652e7a0c2051a972c13323294b8e30f8074a43b0a6c25f921ca5c30a2413542bf856e0afc3e452df87e238cc31f86969f831b3c1f88fc0a50f1b8c94352dd810244ba96dc7d10ec63a8c91391bb8c2a46ea8bcd17903194b662e28f4b1fc94b5e741865106411a9e2ec86710d4d4b5671283a8a5a702c4192467b8cf612fc3ed52d18cc20ba2967d0d504194b3633082eaa05f0a14817524fa54a01d2873c0ef019d0d4e1a9924e8cd71b3c33590e6949b102c52652cba3fe1a4a8fcd2a523f14b261b086c69f570a641948faaa46f1fec3ae51c1806e00d41be494382be4702472c94307da239279cc79509d937de3cc87d10bae195491b8f38868f10846fb400f868e0d14007874d04754b1e32e8fcca58b061c8e7460384a2180a961c5c11db94ace3c092b2a5831b8c77352bf82f216940c952bd884238b270cc6eb0d023862380c7011da947de107820b010e0342742c0470dda197c3408fdd0552097c0bf929b1d093a1e3408e86a3a347448fb51a98d0246a295dc5670aca14cc24952b9850a0cfa8b8d1711e014ade3578596a56b05e475852b3a50a1faa958c61b0d214abe1ff83c4a457197c91552ad89921402955cf47025148be8bc922ea55306dc5754fc78cd643a47e3516b896e11e23f1c7e322d54a9e36686630bf5374e14d83e707fe374a952c039006e17ea8fcd1f90bed3b162968ec4a15f065c85752a385521a0419a8f1d1cd21bac20d8fdd063a062c0c4825f1cb6398c8d452a1827614d408a529f8c361bda764c6e51d914a763408428a5371ad41a8841d23ae060c782817f1cb54a663728f28a52f15b42a0529585320ca49135293a21e02b2948c175042e0702947c6490d8d4a362579160a517061c84c4e65869a3992944c1790b194a1e341860ea50b18c435183c0a5070d2c1f15281a4c2356a93fc4ad0e1d1676357859ca4fb067c5864a79830e475a511ca2314f149ee1a591cea4f3076c5e6527782f24882925cdf90f7a14b40bc924aa4eb011c02486128eb3094c3ac872ca4e7)) (q (ReplayFast.packedGroup 6 0x268a15ac1f10d9e27844488a7f0bae1ac435482a9056a0fe420584071ef60f6c1f1892112f6251c1b48173258a383c1d5865713e627f47428671064346744dd42b58d9e07c44f08a7f0bae1b4436486b10d5a0ad44dd84690caa0c844f992c511d224842d485eb0c32275433b84bf0fb61f243ca880309da105c04c897b2546251a30cc6cf11d226ec35786ad1cfe134c4a383ed013246bc30c911f1699186626991af0b3e447c1e68b408bd7248447489bb0b9617244ea89eb13f239fc6ee8e31128e472423c83ed01322ce41e68b42864327844dd84691126223c2c085a3056e17142e0892113aa107c065851f216616dc6d042b78986168c296865508d2175c4508e3f1d8a1f0c3e087d10f321f243d58ea309da13a4338854304fa12b407281570c310ad6154868103e21b3c4f08a7f0bae1ab435591751c2e27544f985c10cee131c29688e90b4a1f4c76e8f7b0f86251c32b87c883e31b3c4f08a7f0d921ab435582970c560ad44f981f1128e0a644b3868111d2169419082b7013226ec8ba89d50b823b743e187d10bd6185474643218d9e278415a89f303e2251c14d89a30532259c47485a50642224444a86b10d521cec1b4863307f2102c203892112f647441d589eb1d0a16f42db8b688c671cec1b486cf03e2251c14c89670536268c14b862f0c660ad44f989e10a5a23a41f685a506421ac43e983e3165205cc2c687c70e7e113c0e047d38836107c4bd89210db217147b186fc8e771b3c0f889470532259c14d89a3052e0ad44f989e10a5a23a41f685a506421ac435686ab1ea245a459f83f912f616dc36c91750e0227521b9c58f0db24662190c6cf03e2251c14c89670d020a6c4d189e1056a27cc296862f052e1ab435588e9220a373c2d283391e3e0c844bd83f9083e1b6449087010b8a27547a5873a83e31b3c4f082b513e614b431982970d6219840f88967066a1f4c1f2836906e60fbc17489a311d2024c0bc85a5080216340c9924b0f8e27ac39a8eab25223e7c4908e5512f51f4e36781f112ce0cd435586ad0d0219844f082b513e614b4319862b052e29fc36482e705d608dc04987d3137645d44ea88e9230217042d286150b0e41cc2f547d388d21f4c7e141f18d9e0ad44f989e11dae1b3c0f8897b0db20a744d1921102e63dec1fc83ef0cc2278415a89f30a5a18cc317829714fe1ab4355858d0e0229e43e141f18d9e0a744d1921102e63dec1fc83ef13c20ad44f9852d0c6618bc14b841d124217142c787c30f8e1d0c47486610d9e278453f86ad0d5616940f88a799bee275439dd17513750ad614b86cf13c2224444a8a7f0d5a3cec4d182b514f22484205873b128e198473f8f7b24220fbc95189d511d205cc4b382170e821b544fe867d1c2e387239dc2990e763f744b342b58d9e3cec4d186330c560a5c4f08a7f0d621abc356897b056a0fbc474894705321cec4b38681239e385c49089bb08d216a404c84ed0f2a1fec20b901b13a90ad63678f3b13460a5c4f08a7f0d621ab41f083db030e0ad439d8947066a10a239dc8e9030e24840b986330c560a5c14c89670d02385c4dd821707da11a42d48099038213b43cc873a856b1b3c79d89a30d620a5c1f088e913c229fc3568e63128e0a644b386811c2e26ec8e483ed01321c0c15a8b1a9cc71b3c79d89a30d620a5c1f0818707b6224444a86ad0d5619847bb8e63235210a279dc6cf053a259c14d931f128d1ff61a187fd1c913b5e2d288e89d9b49dc4744ec182ea23a2753c68304c2147428c80c71f253a5e8e985b68c2719f43094e0f883645a41b48e0e9c733f4484592e5260138761ec8ea7240609047314e0f8d621aa49224dfd8d16194a6d5c65f1d0d29fe36886cf13f5232e2de91991b2d1fae29586d706861faa3c7c6cf20e118663c78618914338fc8398fc2902b021c79d48098a321dbe25984948e9700740a0474789a637f212cc1950415023609e86e50d0e032c2108347041e1d1c3a5825f04b21dbc804907f0ace023424186c506421f3c1d6476f82de01d4259851e8e9710843b785692346122415583528e8f032c34380f725ad1d161498ecc8e4b15940fd851e8e33007c011819486030a14118830104c911ce1388ec087371cac3ab903e860b01e405a411f8d8e40c42c981948233114421e8449089e35a46c18d9526660c140e2811900da035c07a80f1169a36ac5dd807906ce30bc0a982190e8a1d1c38d8ecb016e027489485091e0e13746d1845908e60dfa08cc21323ca071499982911b5603a41cd8daf0baa056c10c87470e460d9c6178719023e046429f80fd1b4631fc01c8ede8e33056c6d581c501d208641b38c2f0e8e1c8c08f8119215e14fc07e8cd11b4631fc10084b10a3e3c1c465439ba66a05c46d580e9042647940e29333052200b40a982190e8a1d243a5871b07361c6499b8da3094a1c9425d84b31b66369c819827d06ca34e2392c01100ea034401b83091a723534138803f1d291c668f281c51776083c38c8f070966156c03a801509211c6605c80b705e201e438c833e87371d2c3c987450e3605c46d581c5052214241cd8bbb0a3e02dc259807900ea00cc5a6439b8a124cdc6d184a50a490c1621e84511ad211246ca844f1b064ce49998367185e0e6c038806902c605c463f8daf01fa3b5c6d18725244a202434080fd02a6) (ReplayFast.packedGroup 6 0x9f447489f9124211a4449888f0a1239fc2698ddd235e38c498b894723923d64077847913fa026458380d70c2e2d3c10a8ebc86d31b3c4908a7f056a26ec32a89e1012a259c33c81f10bae1abc36b85c91fca200c3e887c91d4612f425f861513aa46bc2cf8dd90d290ad6367800f13461b4435682b51cfe474a176c46725590ad6367800f13460ad494589f8856b1b3c04a89670d5e186449089d511d2133436b82170bda1d02007c6cf012a259c15a8921001e27ac2e486d71fca1ffc3c081f11d82115c1e2400f8d9e07c404a82b5001e24844b389e111d20bb42f589f285db05d42e285a51f8a1f1c3828eab100a378434f8fe4801f1b3c15a8921012a259c33c81f113c2224c4478a7f0bae1b4436489bb0caa46cc4f982ed13aa134c474800f13d6377c6ee85b906bb46bc718931725ee3d64035832d8c4e1a52007c6790bae1b5c29585c91fca376c40188010fa24c343f68fc31d461314260827d001d0bb632a86790bae12fc33d87dd0f9a1dac75191bb1f450ad6367809512ce07c44f08a7f0d920ad44bd82ed13760cb447486d91122175c1f4925b06d239243fe89f3097e1e1429589d525b627ac33f894720f2430c98542ed8db21b3c0f889e114fe175c36486af11d20fa43fe852d0c6627ca15ac6cf08ae0ad4367809512ce07c44f08a7f0d921abc17689bb06ba27cc4748369097a12fc2cf89d5040a0dbe33f90b086d316a432a84690cf2175c98687db0f0a1eb43ca83fd078213b4352923886bb1b3c4f08a7f137611a404a896703e2224c44786c90d5e14b415b85a3098616f498689eb0f5a4a5c3f4432d8d9e27e2176c6cf13f2197c17681f10d9e278436886b10d5e1aa477589f311d24afc0bc89eb078a04f43c383af068a1c1474892771dc62752195c52d08d2168c2a142ed856a0e0436781c5012a259c0f88a7f0da21abc35686ab0d520da41b7835d07760ee41c9839506560fa44fc838d05da0cb469d8c111a521a542a8806d0aa6319c39790e08aa71d6c3a985fc865b251c1f489e1067e01b407a832d1dd627cc8e9852d02f227542e0922c865b27844dd847908d24baa176c6cf07d202544b386af0d521984196833d0aa23b9c771868d13fa275432386450daa0bb42a989f30b8237ca2a9ceeb204e167a2a8c6cf1122225403a83e91c22187c25d834513fa3c344f5851f13aa171c23f8d9a871b0c9c1948947065b19848be869286571b3c47442b587021ac435786ad0d561aa415a83ad07660da41b7835d049a1b3c0e28a7f0da20cb419590b31d220e3422bc3e911d10e366c58d30865731e4614832b1b190cb6367809512ce19e40f8847b065a0bfc3b68803068a27ac36b92f90dfa27542de867f0a32134c4f943458d5e1aa42b5432d88f60714058851f13aa14345b88c7b1b1e0cae87080fd02960fa47f642b587021b3c04a89670cf207c44f08893111e29fc2eb86c90d5e1ab435586a9024604f44f586d70a560ad437e880310021f443b687b10fda15442a983450ae215bc23d838d06ba0e6422b832b200602c428f89d508fe184c4fe432b865a0cac19480570bfe11cc3d48ea30a4e34d222bcd251a9239043f882791c5d0e36367809512ce0e040f88893111e1ac435483ab049a39043f8832d065638bc74a877b076e35fa15ac5bd0b8e27cc4ea84d3203608048d74095812a1b3c4f082b513460e3422b89210c5627cc35786339dd627e2315c9d50cbe27e4200862b0ffe399c766462b8d02224444a92f925fa27ac36a868d0d2641e44fe833706724b8a22bc6cf071a27542e582b5134619dc04a865f03e2278453f86ad08ae27cc70c894711d2376c36b861993d617ae8d089f888af19dc34085d7098e49ac3e186930f920cd432b8946871b025432f86cf056a268c4f08a7f0d921ab4355905d0992251c32b838d13e6480449085c502f6115c3c287871f8e1f4438286151f8a17a42d091ee88af0f9c79b438d8d9e1aac356809520ba251c15a89a324ca24841c68de711d10e36367809514fe1aac356905d128e195c264865f0d921e143e88fc70c2a17a423384fd0b5627e204ac6cf056a268c0f889e114fe1b2435686ab137617ac04a892108ae27541c685c513e6134c8d4894711d20fac9768de6871b1b3c53f89e103e226ec2f580951242115c4ea82b51346224c44786c90d5a1aac15b89f309a646a44a3838d13fa1b543388ddb11d10e363678a7f13c207c44dd85eb012a248422b89d5056a268c2eb86c90d5218643e88ea30c2a1bdc7e8838d12f627ac3f587748c331b3c35586ad14fe27840f889bb0bd60254490845713aa134c8d48947056a268c357878507ce4abc2f6c1730b3d0e3637b8fd11dce25ec4f5824d0719115e32a85d70cee12fc2e587db0f921f344018ea3082e1bf430a897b0daa1bdc4fe40958d9e26ec2f58a7f0caa278423482b5134607c4449888f0bae1b2430c862b13aa19dc25f87db0e2a1f243e687950f0a17b475188e904fa16a41f487e309da0f042858099012a1a9422b800e8c57186453f86cf137619544f082b5134607c444888950d92032c93289f30a5a130c2de89eb011a25ec28f86d90686123c35389fc8c331b3c4dd85eb14fe19544f082b5134607c4449888f0bae1b2415b89f311d20fa430c926513a9186633b84bf0f921e144018fcf078117ae36782b50802)))) (q (q (ReplayFast.packedGroup 6 0x29b42718a6e901b0ce434948018512099a3fdc31f084d1036263840c8fe3190431c86928fd7177c2f0855b09291f8e0b0821e8fbb190431c868c8fb7031c28e47d5951e2a0c2718a068fa70a2437f47cd8d6a1b0436186bb0d5a07f40fc8f2a871b177c2f0838c8f9317742f182d30f770a2c12547ab8c82192c213831f0f2f03bc10f47758b9a08823b6c10b21c51d86341848f232d1d7e31f86470d1d1d163408f1e8e871074372871506a23c147e0929b0dda3c5c3a1800f1bd23c9c130929923ae05cc29490871ef64744126894713fa278447489f312ce19c436a85a508123b94380876b13aa399c8ba920913751d0e157818323ad1d0607b921a8e7b1d7c3b5473b8c6e461238ac351001e47041f888908e0f12e48af467b8086012433d851f108919ee42a884d0e0e1cec38a867b10951c5642a884d0e0e1cec7a188470b821c5239dc6a90d5e1a7238ac8430b0221544268019002e010c022856d1d8a21447af85cd101a435c0ca8209104a19ac0bb883301322bea383c05b00be15f236dcdcd179a14346e346cf9d0639da364c4b30a311aae01b91188d4f0a64754469d808a01242b5467b8b5a3cf47564673815602bc330910e8caf040c7d846338092451a315c3eb01323dcc6f24619849a4b4a128c67504a1180636b93068b87131c9948ef70a25168e0d58b3689db03347ac8fa485f707245dd42c58a5e483215bc5a313f20adc4f682c51e620adc4f682c5099a27e42d792b6858b27e433588e313720adc4f689f90cba277c2d489410cb202642b8899d07d60a6c17d873d1112221c948891f09da119c23489f5190a090c7a282370c2a186c16289f70ec21d742ec86710faa37e43ed8601078a12f425f847b02e627443fc867f0b8513b64718571133a0bec39e82b713da27e432e89df0b52250404c83eb2522247c32c879b110e13b425e84bf13a2499433f86930d1a146485892250e8917fe1f28fcc8aa71b6c2a945fd8dd64a3c2cf45a38ae210044ce438b8dba0e2a15bc2b70ae22674471817905f61c1430989de856f168c2b8899d11c605e41f4840113f21ba417d87050b8227444ef852d248616944dc924b0b1a1f3431485fd1c021ab436489f522ea0adc8e945fd8b463a844fc45a38bfe27dc2b8899d11c605e44fc82fb0e0a0fd44a085a313be17f4309c5a51f89168e2b8899d0802238c0bc8de31d56201c97e89d1001e27e432e86f30b4627a42c08fb70b6517fe2b8899d11c605e41f4840113f219c436a8f4f123e0fd44a0829b1bc63aac8e5880713724bf44e88f091e024bfc0658e788bfb17044e885c5123e168c4f48889110e1b5436c89f712ea123c7f786831c723c9c2e1c4d5018e14822d1c8e305f61c142b8899d02f2168c6cb440d8b86162a1fec5df0bba189a17dc9f90cd61e1c4a08571133a0f9c3b2829b05f6258c34089f9080219746f1800f11c605e44f68f3113723c0c91342fb8f0e15c44ce83e70eca0ff400789f911c605e494a89ed1e6226e2128c40d17ea09446ff82fa8bdb0a3c12545eb86ae0ab41f145e9a21e02a22b7c4c30add16e6007837d06f20a347ca45a38b4a277a2c3c7bd0ff6162c2c4862d0d3a1bf22b8d09313f115be2d3858b1fb237422a9c6731c9d119626b84648aa3131c8cd4543810200a228dc67908121bf2274c6eb24a90f26352869d08221e5c1e444c58416021c10744c1801e019401b803500c6476a0b4c00f06ee05a41be4473807e11ca22bc3d921290e3625a849286e719847e542b1845e0ac21b6c65f099a16ac27e4369859642aa1aed09f0d5a1aac3298501221e0b2c705432b81e20c2495c432183ee459a17fc4890a310bb633684fc856f19fc330868d1e02185416582ed0bd10ad619a9326847335845d882f51a8908562db85ce83e72524207894c83e303d48134097a602123c7b88fef027639ba04ac6510a2a0c92007c6cf012a259c20486cf001e0ad44a3400f8d9e025c490809512ce08e44ea80b30d9229fc447889313c207c410a89f30b8a0adc4dd865f001e268c33c86b10d520a8c90883ef02e6483c90f87c30f8e1c14193876d0e86201417382ff03e6105c1b6824d02460ebc4bd42b58d9e08e44ea8097124208544f9809512ce29fc2eb870684731b3c3648a7f111e224c4f081f1042a27cc04b89210b8a0adc4dd800f1346025435686ab0cfe45d472c82af04724ab48558f008473132433f865f0da21ab435590b30a3645b478040978d9e08544f98a7f13c207c404a89670cf2003c4d182b50d5a275433f835d0bae0c844a380970da2474a04bc6cf13c214b404a89670cf207c4449888f14fe175c36489bb08d2168c26187c90e2a1f6c3d687bb0f2a0cac2a08fc31d46494c2748157095e08e404b8ebc8643484472c817306410d7632a8657137639644a342b58a5a175c2e084c7056a1f2432b8947054648441f78e4b02e60dcc4bd42b5898e170429687c31dae161a10ac6cf001e268c04a896703e2278453f85d70d5e0ad44dd84690caa08540c392112036251c4ea88e9013212fc33d85a91e71085653f86cf056a003c4d1809503e21b44356836913d626ec32a89670cf2175c4fc82150f9a19ec3ed89d5097a0d746ee4215924226ec32a89670cf227842eb8ea30c2a08544ea84bf1f7a172c3e4824d100648a478a89fc842b27844dd8fc31d46) (q (ReplayFast.packedGroup 6 0x14c51280350c8219242ef85e10a8a1d5c2a38a2f150601144a184990fb6396a129c053144a00d40e981d7145e286c022876c8477178c2f080330a8502e614283090dfd02762268a5e80a7014c04e8a5080a7014c53281550bbe178c05c8a5f00a6113453240b98006296c3ec8962813b014c2278a6480f70c2c8834053813a297c428896302da027405c811700f6014c030805901e603bc3e68a05033e06dc51f8a6d079a1eaa029c16d0172296c04e8a5f04e6014c3a78255007e1dec016923d043e28fc0fe81ff145e286c0a58fa1132d01ee0b6809d14be014c3a780b914b60954765807b140a03cc52f8a5b150a1904324864b043e07fc50d831f1516147417a850f1151054e079809b82da48f203dc153013601ec03c8a3f143607e410cc0ef1c25054e2ee85e305660ae480b8a58813b014c3a780b914b609543bd8ecb005a08ec50d8253140a01e40a98a5102da03dc4b18219013a026c42182b3151221143a08a5905e209c42518e3b038a07f42e68305145e2a1c8c4871c843305b40cf923d147d054e11d8a1b04a6281403c80530e9e02e452d8255007e1dec765802d02a611f40d58a5904e21c3c3a4821903aa29d40e28755039228bc90c8a3e84a708ec50d829100a61d3c05c8a5b04aa00fc3bd802d0c82192c2ee85e30d5a3ff407a8a5904e2094c16b9331067e28fc178832500fa09dc528815303921c3c38e80b484ef05b410f82251fe6107c7a183f684a7178c2ee8ffd022e1b0c356837c847702e452d80530e9e095413b8a5904e21dec1298a5102a608a411d8a5904e203c4148833f1ff60bc453a84070c2d09de021829100a63b2c2ee85e3006e092c7fe83650566281453681b7205a01ec0a58a3f0eda28ba129c0f10522014c3a780b914b609543bd8a59045209c4129833f1ff629d4251802d03ee07ec0628a3f145e03fc0a5838920ad094e1298a5a84770acc11d4255950a17742f180eb01be039452f8a1b140a3ff448f82539372296205cc77b150a0a1c37f80b901d6037c52f8309143502e605c8889073228bc0a5839314ea094c0168e950e5a09543bc40b9850e1bfc1788889072629d41cc8a2f0bba178c13b872d0e3e1c3452f83091436079c18280b9140a14242868ffd150629641c6827d15191c36444839314ea09e452c8365085a29b2029c72900a609de444839907260e0451787eb14e9014e0168a5b007e09dc3e98a2f0296014c3bd870d150a03ac0748a5f14a20a447ca477b893617742ef877a8fd743840f58a8a8fa71f4c52f816304ee47c23e9c3270fe11dee8888a988ef310ec52f42778ef20e544b1415981ca1c32029c05304e209cc13b8a5914be2a343e481588ef30e043948a2f029603f40958a8b0eaf15142ef85e10a921534543876f15051d560e28755143603c41859107147e071c7098a508eab07140e78a51094705b48f342558522177c2f182691ff21bfc1cc8309070229d45178a1b03ce4382129c03f007a296c1cc8a2e82b3045c53681590f46112452880f702da2a1436186ad06fa1dec42286ab066a2a0c3e985250a12143450d90d91cad05661488a6d08923e545284003800603dc0ac8381070e28bc0b0821f03fa07ec53a8949143505663ee884b0fd625d452c822921b603dc00182f104ea190432484b509762a145418a8702b2281412980df143601fc28c80d084a700fc38991611d7a1d6c1294159807e411c0ac875522c23af4129c47f04a905660728a848007094c2518159089e294407b8167000505660a48159029e294451780f715161bec4ef4617807e296486d82291ea5128e2518253006a09d401f86490c9617742f18381070e0e0c5178a75008a040c32b8e5b13a2071410382030122294450d8a3f1ffa05643bc90eb21b63e82001ca85076a1b0c2ee85e30d5a000c07280df140a286c7fe875706ed128e1da824d0bba177c2518a2f203a0e1c3f58a8d12ee185c4bc47eb8936212a251c49b0946212c546477981b6038450d8a05040e0c2c03f80d70199094e129844f14a1128e24d888f09461fac5414253876a1de4129838314ea0e1c51780f721a51de636186ad0f920de2129ca2502aa09d452c822904a61d543bc83b68ef7126c4258a9880072a1413a803f076e1de43bd875504a6000c1148e9514b22a6424f80370516384454149dfa1a229d24e8c381070e0e0c5178a7502c207f409f49b985663ffa4cec2dd220925d63e4844314d9247e03f90aa8eaf01fc054447d8f92211453682b30362026a006ca1b01b2024c01d81c5001a258c4ce820303f228bc5458a5101fa053451289750e3a1d5c23e891f14b525d603c90fd150911f6015875108fa25d4532447d8e561ad436186bb0bbe1ab413a838704aa1c3c096849b0a8a11f47968a82933b03ec51f80ff020228945178035008a3c924bac36714da0dac52c82bd1ffd247e4b180fb0126177c2f1804704d2222448f806514ca297c79281f9089629424b1ca750df62a2a4a4c5df0bc60bc417c826d14b525063f283f6923f177c2f1828504d1221e44380470c82192c20f8ebb110f1b0c44348e381de37aa450c0350bc6178404381050051224e03880730779223e25484af150d22262ef85e32159221e8e7885582fe060c72d485188a22942426c4bb10970a4c1fe48458bba178c3dd4843940a1394542483393fe) (ReplayFast.packedGroup 6 0x124c1a286f70842185c82185f91c8e00d40198715041617343a785c110b222044ee88128e9f00d4019803910ae20444ee88648e2b005413184931c8e1c540ca46178dca0eb41d486c504c6124c2b5436d8d1601d40a080950e2a1084008801301960d1c1b6861703290db604a81410d1601d40658421027a297410742598d1601d40198039255a004c008868b00ea050404a86f70e2a04f4210803906da15fc77785cd04b11bde372813d0ace4aec362926286db0db42bf91aa812b05043458075002a025424a86f70e8f1d1c34580750e9e21dc2e088608e8f1a2c03a8141012a005424a874710fa1d3e34580750b8e219a37bc0cb0a3d025621080150d0a088c13191a7012a3a0a0a0c68b00ea20c43a7868b00ea00440098759056e0504067877923421bdc2e588568ef3172c2e488608def172c43585cb056e20442d480390b5a1d5c71a8865031a11a420d8bc103da36822a3c6e5001e0d2427441418ef21d3c2698687002600443458075056e00540a085470b3e06348b4841b07a23f5c24a85188a8f004c0a084d30dd61abc36286b70a8e1bdc92091311ec1151e34385468ef31d3c00980110d1601d43ac82b70dca46842988ddd1e16063420d87790df61b943bd846924e222323bdc81d043e3bea3bcc41b101e003c7e9821f14991d66345807510e21a2c03a87590b96217a3acc68b00ea1d3c2e4886d0a623c2c43a47578d9a4a923aac00f069247023a7c68b00ea22142e288308bf7196c2fd4749808e010c328864506491a2e305868b10d2171c43f468b8092011c02286e50ad61b1429883b308421a2c2e285cb10c51a2e41485c1105d182e02493208623003c32d8623249d0226044865f011220ec32d8311191200fc63287490112196c7128c610c162ba4271883510b60ae42f38c6f0d1632323a4c6610111182e0448661007644145c243119906022e258930e811300ec5c2803f18ca20ec51b8a35011203c40458311062e030c3a4408b80762e1404480f100d600fc632883b011609ac30586090d21022e01d8b85011203bc62f80f118de00fc632808b0726112c639408b80762e1404480ef18be03c4637843918fd022601f8c65107628dc01d8b850e9e022404586091dd1022e41d803f18ca1d3c51b803b170a022451a91010462099c14282871d2502260688021003e02240458e2724e6124a3a7c03b170a00fc632883b146e28d41888309062e44043a4c6530fee1a3a3a0c17f06b2473a386c309220240bc3058f2e8dff003c88a469d80de01cc090800f22a5185e6ef813d2356032c72245b585963de22d9c5b31b7614346db45b38a22143c6da45978002119c51186fb14522a6a2a3cf2d0a3109f601985e30bc209f22a1c2070616033222ac455090109de3ac812680f703c403d4255852a3a62127c8d111a611fc462400d8c82192428e40018002190431c800d0d1908ee0798dea825b26a42d389ce8213190431c884b0d25000e0018a970a1a2a4a04ed0c1013a151c2a48a30813b2a442a68a3280ef05847ea4053808a042c11d400d8bba178489a40038a1e144454740018002000c2e9800c8007000431c864909fa2a240298a250d5a042437988c2800300340298a25025a29440b385cd12c62a1c000810303fa04fc8b183a114ca296c0ae8003013900060008a3f001a04b452885cd150e2a142558a8b145e1d5c0ef81510a861cc43c58574800300340968a510b9a2a1c54284ab1516258c0298a250c821924082807703f2095450d851d01be093c51781e902a20002127c1670d6a1b042ef85e11286158c249806d043d04b60298a250b2e28fc88b85b28003014c5128077143609dc3d9812d0e4e0004094412d8076177c2f187b30f721c6c3938e95025a04a41378381000e09a405a824f14b509de13b8a868b2f2a2c2cb85b384261754006459780a6289486e90f7150a28bc00e80e90eae3b3c0cd819914da281422880a914bd160e080812884fb010c7da4253a47e382a006c6490d822a2c0068a890b2e094c51f858304fa28140d388dc84fb0034324863904fa13f488f427d80a6289486e8253147e2a2c50d81e3001a2a242c186490d82165c48c825300a6289423e820884a71924360800d0b2e2a2c0298a250d6a190403b8253140a42f402280490d3a28bc290875713c621e2129c053144a01dc04986490c7200342828a1b15122a2c3208a850a3a210c28789a480ef010c450400d9516014c51286b50d821b0c3568a8504fa2944074800d147e17f40e68077145e05343ab85431d9e1cc40cc819b0f1628145368277150e43dc2da8367003a43a48558a4680ef014c86e8a24801b09f45288a851516014c5128035020a445c543815b04aa09dc3d9871b0e4e0034022876d1cb6286c03b90fc801b2a1c0ad8a8b04a6014c51281050d6a1b045178567219204b443d8915070208ec450800c84fb2a145458053144a1ad432086490d82177c2f08167044208940e2806d01de09f450d851d147e143c24985b3150615ac517854d138900360068a048b672a145458053144a00d43208649008a1db40fa8a1b0a3a143c487427d80a6289435a86c10d861ab40b985fd04f9150e0808757025111f60b380f3044909f63248639209616d42d9801d21d214047cc8e0a84ef2a145458053144a12ac2ba875704aa040c51742559516))) (q (q (ReplayFast.packedGroup 6 0x288e0ce8197187d23168e188c49437067c0cc8bfc940f03c403a4a05940a2b1c0718c12940b03940758abe898b13140ca4a0394062da456681a315f5280e5018ce303722fca501c19f034e30fa4ffc045008e0ea24fbd09b0422082c077807493eb011c144807493db06dc0d88c049137226c2e285cb11911d1e2de85c1118d168e2d18b051a0e06dc5fe45a38b4606b43a349e9968230940d58d0a93c715242c4463587d618d2018c031005e00ac5884551a1e60992009c1790aa1004600880130329277e62781cf171d179e6d18db30bce34e231ac29b0cb218d237cc00f06960fc437c45a38b46307a4eec34d0495274606a80d3003e01ac132477386b205fc1ee46038cea180a3a3cbfd03622b12131c6850552106c1318fdd0e8e3a940438324851f0a3c14a837a8ee3186c89d42ab84c60aaa3a8c6e50dc6390a004c0dd0ee61dc43a8871b0f96002405a49c584ee0ddc1a68264937300f48c584a11e8d26a607585268b1305442ba8ed9098113ce31e864509e6443c897439b8b8a162213bc34906ed001e139839b0e3a02d4003800904ed0aae34191970916032c210832505560a9c1a98029026e498a4d2c4111fc5265e145837692ef05e46f249758ce23c4a4b1c08b08ee45ac2b14949a166204248fd25724412466141926e8ec31ba433e865d0ca5097612e86212581025e371868324ea1d84130809710e213547b840978dc61a0c93a8096922b00ac0178031005a302455d84f7180d244e2f9837a921f101c38048dd8cb23f6a469c40725f1222610d821d00e91db633686eb099a16ac8008888802b00543b64887802a221a42ac01510a91f3600a87cc8c67005431948d1802a398222bc01508ad025e00a8096811b005404648cb802a3a9a3c4c0150f11231600a9322915300547df446d802a11b2450c01526150d4e00a8352912300546fd488f802a4a62446c0152535123600a848c911700547444889802a4392442c015212d220600a8e8e90ff0054732487d802a408243dc01522e51f1600a87c490f300545244877802a406243ac0151f7521ce00a900890e30054793486f802a3ca2436c0151e5521ae00a8f2488c700542314869802a3b1a3e7c0150f9d219e00a8e6e90cb005472f4863802a396a3fcc0150ff1218600a8e1a90bf00547084029802a00a203ac01500e9217637686eb0321216e33c885689b7138c57341f383e610542088968811f023c26d48598d821adc35e86af25cd1a7634e806f00e60484012824708e91c3605c870c8b8716ec2e14473805e11ca42bc6d7119520f6327883c8ccf003c33346558d7a19a21e4c6790791127632a932a88ab127422a45af869616ba2a1c0f10a851d1e20d874684e309c48a5430581b20c12429c355254121460078f909097003c7c04377801e0dda1bec00f06f90de60078378811300f4044484583ee4272421c6cb25b521060079066907b18fc7ae466785064762124c66704911b462d2924a8bef1b442fb483ba4da498241bc6eb236120d600a84bb05263b1a418c5f308ba44d2414c3991ea9207616a917e8eb307a40a580fd0a9a1d6454e48199fa6499a1d5c3b30756043c8e3481383aa07445c248119e6a147c8c79038901f38fc8398ea28ffb43fc2aa43fda5fe3c04149867f099214648b884b507f91fde97f8f010526197c33f84c9245613f407a846700023964743833e8fd7042c8478f588fb70b7c16691008fb30fdc1e8837b801e0dea3e9ced10ae91ee63dc8b5d09422d523dcc49f09562d5a3d9c0011406138c53b47af8a9a3b3a3d5c0f11eb2033c26490fe8ef7071c09447598e3e1e4405b800b09011d5e07e90ec8eab032c343841f1eb51bfe2e385cb122519a60b586fe85ef0bdc17a8d4a8baf2e9c5ce82f3177116ce0108025032916be00783ef06ed14160a8814f1b0d080e10192188983054409443fba60a1b7c90343f588be44ca1c5c015008a3b7a1b6c67d0c3e1a3214ec5111add09461fd838a812b06ac0cb8aee80cf0a7412840658b662efc5e1850b177900564488015107a206415b84090cba003c84992c71e861bcc42983e510ba21cc2d6829d24b22212031c67f21050186208829d256900e62d292c2806f003c6f740358a5a1c02019c6591d3900560198037006a0054448885d106e0a7c1fa90a0802b224401a84c10bae018c030806500ce21cc42e86cb06da0fc41f2881910a60a6c2008039110a14b40bc85a51bc61e1c3828fc5002a210436c87fc807319a40198039012913063ab888a812b13342d78504806b22443ab888b012a1d540328063077a1d5442088730d9600d401b84c106ea214c1f28ef105364bb440c475590e60194031806100ce00543ac875507ca0fd41f88819110a20dc429852d098605e414d84011d611d663bc87590b5220623bcc5ad056d1d663ab8035006600e4445881908d230c45a881b7013236641fa88368e9f00f47a444c1869613023a3c2a91fba0d4474082630dc6468c6eb471598022c2c0cf8ca08def078c0ed8c5e8d172e640ef8b7a86db1d5498c4345a176162212ccc0324fa328a0a0cac317f606645f340959cd220da00ac36d012a1a2c03a886f0d1601d400a81410e8e391c24985df0a8d02560a0868b00ea0044009809504b20db437b857f08420d141a485688c2f1b2c3d74345806e00e409e801504c6) (ReplayFast.packedGroup 6 0x1bfa5b7c0f316dd04ae0a5812a89e7193427947618bbe1d82646c67f1e691fae10087ea8cab1adc32a401580860052440c4211101228678888a0991332240e681d91479322654081cb1489321654f8a53039a2902199ca270666294a641c07510fa0a3a521d10f148531ee07380e91ae5316e86e820898a330d466b819f16b12ffe7b7912b0ad52fee633850f15e52fd628f800d1de52f7e259849296eb157410743d18dda0f4442a86c6957349a4790859a94872ffc70544e189c237345b484e31b812326682843f1a1520265848d5d1b0610e468247478e8e23242e388d88fcf407c86f911f220a13247dc431988ce000418c831309e1139e2f085df0c92190440441b3948606cc55c905e89c3139c5a984e116c1139e27284e71b750cce0d78197148106ce3f38333033a06cc57d4333994a069c587433186660cc403a4a5594aa2dd45ef8c0303362fc25efcc5103522f7a5baca5518b606b45fa4a5594aa2fec6288c2294ab316c6848197198d288e52a8a23194a068c6024a23944606bc5f94a5599c630fc0cb8d229487290c52a4ab994ae2a7c0ce8a448fcf2da467181991a4506d63f3819b036a29023f3ca71033a28ea1ebc3d70849096612c87e715722bac0dc8bde9573069c0d18ab895e72dd4558819f17191fd60d18af28463007c11887f498c331ec63081cd03a6313263dcca318ba077c6914c5395d62b440ef8b0e96fb05d40bb899a96df432c82549c198a6370a16ec3f705ba0dea467c8cf138216944e74aa1840a3d32537ca6f16de2e42537cb7d036206b45378aa096fb484c5be89e898a714445e34b7196e206640cb8ac0952f2a5c6294c7986ae00a2615cc2b1a21316e0dd8c510346325a61cd2331179301e118826497ff19b41688652812b025464847e78fce09640ce81b3156d2bce0dc81bb15e52f3e0cf81a303422cfa175c66d05d50af664782bd192d2e061858e568baf175c6034b0d957e2c346844abb803a033a171c0ab05c6443a3f0cc5b157607240e38b808baf175c5e78bfe8baf175c60342598fc20962603ccdb1872065c68f45d7835e06745f642f785ee175c6038d6698d74a0c1fb4c69887a113c6ac4c6798722d7c0cf8cda98c3338c0e38c8a98a306bc0da819d17cd30ae5a381ab18552e968db8e5c9717141c25b84ce800f053c00344cf8a0e00842678f8496a3133c0484abf957e2d4459f8199198d2ce60d481bd15d527d64fa831501f12afe0cd81b5167124be790859e84673824119837a87db0fb44974095971602540cc8abe853b0a745d24c4b855e0342618c6390c9213f2609c43319e927761bc89dd06e930461e683f6980f0be469e4c0185421fe25fac1a119452f3e0d18c9e82bf040c0af4bc386f20dd436182e0800f0e1c0034bc199f6342421f8d02974f01cc5d34bbf869a0dea5dec06d00d215f25d3c06f0af92e5e21c8d80952f2a5c0e981c7196d228e16c8efe8fc31f9c5f88199159505063f0814111464aa45ef4b8b812a2f8a5b8caf103562f925aac3e912092d460d9819d15e52d0e1498a06967306c457c4b0d961a069465142f785ee175a390c0a5014e1c8216dc37105d10b2e16582db0ca52ca631c864b05d52c6e39080aa96232ca45888b1b157206f46014b29965206c40d681b515952ca664981af03662b0a58dc1bb242e2c32588cb03242e2fea585c2cd1f152c26584843308963452584cd69086a33f247ac407080223d2170c2e122a1038658480e701c12c2607080eb01c62c22583c1d1185d2bfe1c2838919d52aee5c581cf18952ab61a983ae954b075c5bc4a9d8a3a2a6e28f84d109292a661c18c50952f310c0e68c6e9527071c0e881d319a12a4663981cd18892a3e023828500e92a3601d8b82951731a42718c6a940f010c5034a8996ba037c5574a87870e0eda542c28b05220dd2070ca8501c203a45904a8595fe039467c40db81b62a1407280df15492a1658480d9172d036e07080e901b62ab253cc6f714f12a0e02180ed00e929fe145829106f51a16342927494f32db45ef81cf179d29de02484b100e929d608081df219d04ae07e812a94df075c0e78bdc94db042c0a14a658cbe3a6a52fc6bd0d6605840b7856694bb18e4324850094b705742394a59857233a245acb0f194a069468548b39166356c13c8d2e916709ec13f8d2a8c67059431948b1850249fa457c309115b0a14132488f86a2223a3f0c14103621f82451c1a1034a2ae20a0cef90281001e17a80068def1a2c37b81c7039a2e12345c8a30dee1a2a451cb87188207a4652489783fe3fc23acc49f0a161d62405cc4517ae067c56c43418cd62964456834d069e0d241a086b1056e3d0c52e880b114622bc459865d05361bcc1f385a10b5a0f0445a87871ba61c1444b92c314b622c252ec2b70d6229647a188ad069a0d3c32e86f30b4216b432e881b0db2229446088d511be14b46e98701113e233452dd3030cfe3b8c43390c50a323a0c912829310bd29661a588ba915b10041a58349080e22b2232c19508ca00a2528c21d067d29367a381269493003c2ef86e320d9106620c88aa948f003c9644a3f82a2152c2ba4a35820212ac2c442c985920b648804a33803a04dc0664a31a0c2424237bc1c90ded185e29585a90c2d28be2d692fa94532fa464c81ab15e928966898c2d032e333a119c23304d1)) (q (ReplayFast.packedGroup 6 0x189c8828e4306ba0b5485143538c161b8c12e85d30baa221c2db817102624bfc7848c8d1ba2031c2458aac84af0adc03083531d860f2410d842307d2095c2e185cf0b5626ec1b780631142447c72183f71be9095e10d821d09a61bac30585df0d0642c428c80c703f607dc245848513ee406c3fc82570d5e1adc308906519050f2676184d30dd6182c20786e70cfe0dbc03183c9018e447c2ea84e70cd21dbc01387f9040a168c1fb88a3227d103e76184d30c16177c34190b10a32031c060848b090a103c01184ff223e175485a90f702e2108c22d44ff8b5642643b68dc909fd0d4e15b806106a61a1410d84010b9e16ac350836f00c622840ff911f1c860fdc9198df513751a8610d821d09a6182c34186e32162146406381ff03f6122c24289ff11120a546f04685856e01842ea83538c160d4c5d384d30cfe0dbc03186c9018e1dbc0138f230ff208148f0461b8df6362a1a9c4d30c161a0c3718f69216214640988171018e122c1a9840e8b87173493491b703ee1dbc28f44cd841e29b4106445b9602168a207c8910ff1064e4f989bb0b4e0fa40bc89eb032625ea201c9eb12ce230c4f98da102f2216a0c9c40f03250f26305867f0b5620dc44582a123990ad630f8b708557058c83142978dae264a096c6e30d0a0aaa030c2b708b6018409689a2816311fc2ec852f1daa170c6b187c301620a5c3eb8c95064904b64f989eb1d6e04b430d8250825b05e434083e908023ecc3008de3025a0ad449a4061856e116c0308985129e266c4ca852f0dae102438085a51315018615b845b13e605e475b84031392257426383c907d20182201c6d7099a100c30dc705100a100497c44cd92b20fa46f943c78d421a6c35183c70b19116e4d189eb0c36133437589a513aa26ec33b896b25f2200c3ff87d10f020fa4942921d0fe6116c6ac47f393c214ac36b87f313f5269621089d50b8e4c7c1fb83ed080236523f9c6cb1d464acc30a8343217e249a30dc9a313d636ac4ea860f12ce0fa42e386d7134a1ffc3c084bf10064c343eb8411250a48744fd89471f5a185430d87f313f916ee7b785ba9b5736ac4dd44cd8d021bac32f8eeb099a16ac41b86c12352140c1538f7900b2222a6d5c5ab1eea173c10d91fa910f19f43718f690ba916ee8bd859e880716ec12842c5880619d41624789a55a390c6464749910e107c6d587490f11358e2638e4d2651148e06f8523202122168f583b28e7b061c84d8884858b4a5439e8faa84a305e4162406784a211340334c95849a154a5b8c485250d27b65b889ec89e302bc705904f09e2197c04284fc97f30aa49784bf589c62aca587cbf50d252b1628d9237252928a62008700943728a450d8b05032e2b12580c3f7069a09041bd48c99ac623222fec6c10d6a17f24f6cbf91602067c64a49e993d227b458781ad159937463048f230edd08d61568357046921e604380f10402374406845fd8d8621e42fe4dbb95363a0a003c0dd000d35766ae8d83089a35a260bccb7164e067c60b4d5d887610dc6ae4d9b8c7a19143464d7d9986307c0cf8b3689f742e474542e389f60b8c05744fb89f6290a64bc6eb0c7a1914266920498af325c0ef8c5698bf317c6cd8d149ac736ec6be844b1ac52e4667f8c9903d631024ffc9ff172137be32e900c94bb00042338a5c9bcf0a341d444ed982a13b2172c36b05c931fe2058c7e8623189418847bb845e1eea6f0c86122b1317e6cd8c5e98ff2eec66881db18fd376e28c918d0a3d344632f8d109baf0d241bc4dbb888a11046ae42fb9b76072c17d4dbb99a207545c74d9b9b362a4c62781d9189133fe0ef81e518b105f607f817d21f5304e6dd8d07182633fa6cdc1cb038e31fa600c6eb09a630046cd41cf977631fc0e78d149ba721fc1bc4dd186120ea2581cb03034e325a6e6c71904950b2e165910498bf32940ee8c5e9b8f1acc35f83ac9b87003c836435386a6422258acb3115ca0e1c58a42b18ca6443c1584c07850e301a61cc8fd120211a447c43ed987248cc1f648c9919233f26e0c2a1005136ee6dd842d085633ca6ddcd79087e33da6dbc24102d136d60bf9203048222a23dfc4c70f7e4bf26d9cb9903ce317a6d0c9670822268a6cdc6611ce136666688c2f033e2d32056d105015a021428e4aa5954a41449174d8d985a333c0cf8b4a9b17362c6028b0f033e32926c5cd8b17e606645664d8b8356065c57d4bf58cfa0cb25cbd32d17e920ee41d8b971a050cb68a2832c8213190431c81090d19361e645927919c52e5e41d8b9725012c1e5838bdc9aff1b9495e4d59928e268c8c8897a9a93251c19489669a13197c6844d3b8232345248fc179123d34d619b833900e90cee19d833d00e934c67878d5d089e33f2478c401081223c2694c63d0c8a1a4a487c6d9121d349610783cd0411344681c86909a134144349448989123232675c01f25d133a679090fe994312240144c9386060c343294c6983c62e4a552c63b0c9a14024efc45118d11bde25284728d171bdc34589df03a62a92648c4c91e41285e6488a571472078c50b4c91992229140eb8a14992307240e68a208ef704043bd4c899db6147a527cc8914ae28e40f28a4e97230d4c1d643ab8d8a0eaa3e6c1ff0f9900ce2d48032947f48545c846f782e61bda250c4a1147d323e33f90c48ef705343bd46ff8b82) (ReplayFast.packedGroup 6 0x1a4c25a867d09251c5660f8cc30346364a307c60f0e290bf633c82fc8edb4c9c33e876d0f0718fc776473b8cfe1cec34945d18ba20ada3c0c6930d2a19f4970476d8d2a1984684913d05d11a9e37286352356159c35e86c10d4d1da63b481b103362b3a3b4cad1034a31023b2c60910010a8e15192cc8eab30fc0db8b68800f001c65f47419af632fc0d28b328e43177c33e86a68c331b6430c47118a6215942b386e10fdd1bbe5eb8c0b071230622a7c54f18391b5e1c18c648d9f0c6c98491048d5315942b386e109251a9e3728743245d1a8e5a981ab18651a860d58bd88d37192464b46998c022bf2342c53506b2045233ac60b1942147a32cc565009221ca31ac6a90d5e159a319c0df0a1e4042289cb3f0a26331a30ec50710ca1c82003cc4d171a32d40038ca88c3747b430d81a703462b0230dcaf103722f9230cc6d512f1185e37284228c232c3455f8b391605171e64c81a317f912be2ac8ef2835f12bc4e0419d8b8e06bc0ce8bea8b8f30d40cb8cd6895f142c2878bc48953171c2578dcb095236e2307c60f159206645f7460f8356065c57b46018c022af40cc8be08c0306ac0cb8aec8b8f12ac2e345d98a1e142c5d145c7894a12b46df44af894e12bc6de45b59a0e330c0cb8c1e8b1f43c4859458d998a2cf40cf8c208aa72a6462a4231845a08c22a7cd0503562cd229bc4ab0e2114be25585748a5735ec2198d608a3703d42da904e8a27067c61144ff82ce38ec34944eb82c2418a263c19f18790ad68fa819b03622bba14cc61b1435097621e8cfc84a30304111c65d0cfe4c0c73a868c80c30adc1118033001e018420e873d1ef609740568251056a25944a38967081227cc4dd8299013219642619295140241da207c4c308050ad6305888d0dda0ad2201c6590bb20a6433a840280c30adc0198223001e182c20780ad04a213ac39e8061098e25744a5892312a6258420380990b7a2d32275c00f0c16103c12880ad083e259c275806084a302b433f84c90cbe32343c492ad14ba122c242847525621874128406180c2251c4dd89eb09fe27ca275c41f0c16061c945908506de018c29c853708ae44ac4db92ef13763c344a389fb1a92278404c90b508d2489458e425d883a3dec39e907b04b902b633f91051e1202b215ac2a90e82032c3aa825f0e7622a212ec60b04ba0ad44448e970ba5131e06587551d06147c70a8d9a88ff0094825440fa422215433f86ed05460fbc90886611cb236d21fac0270929018636b806084a3147470f86ce844727ac207803307ea1a041a591cf02e6107c2c08eb705521bb429789d5098e19dc2c787c30e0a094440289fd0446234c4bd440f87ea103c2d289e0881f27ac29786d713aa1c04204896687eb00cc15b89f3030e484439e841d083e0fe4945860f13aa0fd44ae89b313b225c449e84bf0b524a5404c86590db21d743b28ac50ed21e6c353850f09d50fd697c88030ec626ec4b39295128d0a5e32f850284a311fc3cf87d70a2618642a940b1a0a23a32030c6d912dd00ce15b806100660a5c335931b07ea24ac4bf80990cba4c0c77189870c2a0a4c12880b1131a0cfc24e80cb1d06264483d862315350fd615b806100660a5c33586e92636094420780cb0d0e02b432e93031dc6147c3058e83001a0ce419b83f5096a222430385d50ba619a43198ded245e1bbc4cc85bd13d113fe2de8ac4881f19749818ee3016239d21fdc29b244e1d743de8df91be10a5e15b806100660a5c0bc840f0a5a169432e93031dc60a4c05884ff0cd64c6c19f80cb1d06147c25e83f50b1a04b43e187c713621d8c39f8eab08020fec92f892489ff197498180b11dc60a4c30585a502f21b5c2de8d970f821ec4335833f0196147c23d84b50a9e2224979440f856e01840198297260605e42c089d707d210042de840f0c023ecc4ad8de30b4e480419a8930878f130c31a83eb078d0a5e14b82510cba4c0c0588ee305261854305866b067e032c9008e830a3e12d41fa888920f617544f7856d13ca185c4da429793b609462d684d30cba1e0a058cbbd20e900ce1288993056e018412884e713120a5c4c1931b00721c1440287c30f321694263852d006619dc38083f90b7a2604487851b12d22534340931f253e24b44d08659016100ce3358981133e00cc49644e78c62266222dc4c7098625f2201d0772529094603082b70c6209444eb89c70cee19ac98d84ff13ca16942968a2884a318c436b84e704a214ac20185a51451100e335867707d2100497c88030ffe1e04942845b263626d2128c5c70cee4c6c1f4840125f2200c3ff8e670f0209449428403243a26aa273c00f09ce197437a83e508024afc4e644e7a0e20fa42d084e71379170e2d6907089cf139c4df42238446469c2308a4889ff1a6c4f289b10c6a24ea273c4011f6513462d2891e88b7487449f440fa3aa37cc4ed44038cd624da1e3c699078d0d7628f8257896a366a030c0611345064e0d38cc280c3018412b835d03250f2686e8a5483274804932819286bb0adc0308257025a48040658e8324ca147c26885b70ede173a1a9c34906f5095e12b835313e63b0c0bc896713c219e42d2885713d50d4e12b82b700c20d4c10d840325fe3c246468f01096a2d0a1a9c257056e01841a9867f0ba617542db8ba709924bfc784865f191a3c043c486c92266))))) (q (q (q (ReplayFast.packedGroup 6 0xfb24b4c1f31af9259601285f692c300cc1a48ec892bb277c4ae8437087633ca4aec9df20451be637c8032854b0a946e041c99dea25745bb81c917e525760eb81cd16d9256e08d8f6505f5256625d8d9b0d91242e34a91311a611bfe53f833e825b04b40658dba860f19fc54e411b98be0c1c08d45e18bc21bfc2de85c51215254e00791b4929f196c188868c85ff219c17f8028917336bc6d1853f185d0fce1f98840916f22dc71f88b890830fc48d68e0110823f82379c1770de524fe335893e92973364627854b19c1023e2ca8e5d011d24f616d83f6926f48c426b45e18dfe1782351c6a31a3124c62e289058b82244242bc17702f22412000c00110ad146e000851a9117000444544af800212ba275c00109d50aae00082aa85c7000417144f1800213c2496c0011bdd24ae0008c00873b00041ce4925800236da491c0011549245e0008dc28597000416542b180020ac2486c00122f123fe0008c9291bb000452148d980024482465c0012409231e0009292917f000483148a980022c2a44cc001245d21ee0008a4690f3000451842c980020b22279c00109e51eae00087aa8fb700043ed47fd80021ff240cc0011031195600086548a8f00042a34669800219a22f4c0010bd121b6000916e89d300042744169800205a22aac0010aa9047e000811e90d70004454486380023a1a1cbc001072d213600091a8909700047974833800245d23f8c00110951f8600090308fbb000488a47d5800244023e9c0012235157e000855e8f9b000483047c98002417a3e0c00120c91eee0008fea8f67000481b47b1800237a2363c00120191b0e0008e02820f000408346c18002373a329c0010ca51aee00086c6881b05dc20646b583562d12356c13b0cb1090e00782430bf5192e007834b0f810e6e0bb839a8c9318fc323868c878f05e41e346418132237226bc021004e135c3fc4639a4162aec7aa45fd89a648ea1b9c5c502ee3e3a16dc661053e0cd416d83728bc7245c2de891c8bc3270c2e4890c8bbf29e429f87e08bbb17142e488d88b2f395c00080f119d1126620088fe87f717144f343db81ca07021e8cd8f0a1e2eba1d9c5cb1e310eae62b81cd03a6311a08dcc5f02362e445498c48871b2c1c602430783b22e4217dc30705f607940ec81ed170d0bee18382fb194a07845cc4307860e0e346348c98871b07340eb8b88860f0bec68a42c78816100444c427d80020e7421242758b961724463424f8f622d320adc07b10f1046e0e68cfe821304f46bf4003829e000a05cc6b70755029616387ba813b0c1c4fa409b82b61f4a023c047119500360a889b8800709d45434001800600042338c3100061ab4838800c80a704042c440038006017c0844003856e000c3f8884d0fb9003600085dd137627ec23489e080071ad432086c10c721ab400185b10baa1bd43f880f70136479c00690dd07e2159c019868d0526217c04e88da801b18e435686f521d23fcc35a87f10136479c00084670d82177c2f080530f9a07d41e881f70b2e159c019800d117e126412787d4813701c40844053a1d23fcc32586c300a6058404d87f123ce1f342cb83e3117e22e420087b2813705847f9864b0d861fc48f387cd03f60f8c43581390065014e35a86390d5a1bd48748ff30d821b0c35d886d0fe21f2405c86b50d8629fc1bd8ffb02120ecc449401583f6087a001c053000629742ea86b50c82192436086390b6e167c00a8077001a42341c6868c80a7175402981670d821ad42b387f104fa479a029c00314ba175432486c10d5a16dc2cf85fd0bc6014c04d8a5d0002119c1f688331375026e3618b2901ee384c1bc40538d861fc407b87c91c260dea001c64b02361b0c001805307c21b0432485d50b3e03cc2db809b02c2087c1f681fd14e61bec535409b82c202944318e0d10f623a2001c11b0baa03cc35a86c10c961b0c2b3800325ba42f42d5809b07b609f40c8409b8d86026c1bc40038baa1b0435a8567000608ec13ec06111d1046e2ea80f30c960fec08d805304fa058410f81fd18d521ee09c806087f703cc0b3825304fb0b5c3f8411b80064cc43f840038d821ad42b3887b0002192436185df0bc2167c08a827d001a126404e89c900060fec50e8a131422018407e853f023521ee00084a5094e2a522f1c6490bc617840c5887a87f7000c37f8a1e87d7479c34942e187d60fea158c2e10561247e16a90808ce7006402d81208a3703d428d8672836b06d45298a390352292a487ca2714a606b453848d380ea121c13448c582be0dea371c3491c5a1b8c1d448a3a0d62efc13248a1a0f61fd2197c02302410026004832e91230fdc635834b239e312a446c073067d222e3448dfc8dc71b8c937837a910f2dcc0d58aaa898f2d8c2638cde856b0ad46574885910a0eb2439c3a92152099a42dcd01070e33b242bc01f002e007415288a88de705e4481459d8b3a1bca3fac69520821a4a0d3c7f51586069c5f348558d261a5441bc67d0c4d1f463e889028fe71b941d747ef9c42124a3e8c17912351f0643783e28f6330bc0d58d148f3f12ac75f852e8e4b15e42b2460ba606197477190790c160a4c3cf821d106a217c392479fa606197477182930c1641e42ea8579140e231469a8c890ab6123c21186271a4a38023cdcb351982067c60e47998d0234d434947898d2a) (q (ReplayFast.packedGroup 6 0x32a406c803b0a6e0e040498117005a1cac88587df0eae1d620aac093022e186c0aa8259036e144c4968af300f2036401d85370702067c01680f70c1213e4633821d126e1c2c654800705ea051418285450e3a056438784c7093e156c628470b822e024c0cf81b70a260e0449b8c6702aa2bcc06c803b0a6e00b44a7871d0e361c3c45889490e16127c6728c4d098e31442ad8e14929f024c579894ba2462fec671494982aa036401d85370702067c0498117005a1cac38788b10fbe127c3acc94919c91826049811704b2319c07b806b0c3605544968af300f2036401d85370702067c0168221140607f45fd8c4d000e02dc3ac82330e3a3144458860919c924b608b809304b2067c6c6894f0c3624b41c28c4d02c2252c08b8093044a09624a7c093022e36341c08259033e05b421d91f1196924b604981171b1a2bcc12c861b125a252e07b843309f124b608b809304b2067c30d8385189a05841c18ca902aa14dc1c0821f086632d454782850936228c178927b060a00cc38e85450af21edc2ba84c68a6f024c08b892d15e6036429b492d838a045c049819f0aa309640778381229a087c70981610c3631341c383851952363418a85508a6f07141c0819f1482045c0498af30a6e131c50181e9189a003c4bf4537822e024c0cf838115e601e401d8259129607144a78159125a31320acc117012609648f98157033e00b40b0892b027e479c30d802518ce13e413f928d02b214dc6728ecb0a7e1dfc238902909ba3f7c653494f880a36324a5c5450702071409281451899252662885451c2924de13f82790c360d94653492d83d2338a478c4bb0ce51dbe0ef8990896712cc478876e9257402c0358e1281d3040401e81c701d229321bbc34f06ed0b362f885ec82b3055c01684ab02b108be11782cd0bd9245e145833491e31b842be41cb8396227a2efc2930bbd234e0fa899a91a330bc5f981dd17b921de43b88d103a6075c56e87c916fd23460e787c9169921de68a8c59160a07a43e48b9286630c246ec42eb97b2067c56e4245848a078c0ef8b7e848b2e240f48c48835b21dc0cd81ad17d1029e198829f0cda0bac17380a7048a012244ac7f1122e1092447c10113c5056e0ad820e911314b42d29288910348948f3487f81662ea23aac7551b3d16fe2df894a90fb197449686928393102c2008902836706cc51181170391171e5128e9f0b8d21de64c81a117f921d620588f08b1705b470991e701de3f2497a44c39f8a162c26189ac90e3153c434486f8506379a435c3b9048a09da434c6e5122d219e7c3854e90cb14c4694859e84b719f4310825b1f511ece24789aa8a7347a444e8539203506264a48a6480bb01743d940118022062236dc0110db5216e008892a8003004400048478022260241ac01110d50a9600882a485ff004417f482f8022253a3ccc0110f3120ae008893689af004426b48278022374a325c0110c95209600888d28c3b004430e482180222222188c0110621207e0088d348677004419d433180220cc240dc01119051fe600891dc88cb00442324255802209523e7c01122811f1600888348ef3004446844578022115a046c01101191d8e0088dc488db0044236473f802247e236ec011111d1b5e00888808d37004443f467b802221f2339c0110f89183e00891028bd300448a145df80223a622cec01110ed154e00888748a9f00444384475802221ba231c01108c50cd6008886880eb00443e7405f8022219a02ec01110c9016e00887f880b300447144029802200a2024c01100e901160228aff10b501162a98c588087093c2a783850dad006e57481db156500663348378802f074c5c94011912a206c02d80590032005c00d8043008a017c8498011043e0634024805d056e16c433980ab08e20cd4412867b108e177c3074335903601642d0805b043e1b74417882b104e05e4296920724b61f0c3e388210ec61cfc755833524be207a02ec0192126005c008818d00b2016c10f86e91036006c02f8f5f0ce611d412c85e921ad012640d80192126005c008818d00b2016c10f865d0ef20adc2ce86730d360962008c0110ef21e3a008c00f20e2016402d805d2126017c0088043008a082440d805b00b201240228985044916762d6859c866b0a7c19a86811e3914ee2b2853a8a1b14346b846dd8086011434546038dba180a0c4cddd0316062426986eb0cfe196c32982ad05fd1b6e0888c79031906be0d786da93672f4454881d3038e33024d5c6e10d0639b47e89275051212ec4d5857b00ea147c28c80f11a5126ae4d5930102ca46547e849ab8d5e1a0c98b85191f6e18f479989f88a1b2ea42868d7487d323a41f489a2898b1314105492b801e21f435d42a18cda0a8432940018cc21bac000892a934b134c1b7867f10da3bf24cfcc77038e342a435c6e90cba21aa0e4c68b21ba07224bfc97f0aba3e721e3c5a7078d266e0858f88932b0d8c35d4993829a404a1fac4b50eca18241fa49918a9228d222fc02108be2c6a4c6c7e12491262e8c985570d75261e14a885e863f10a494e831e8bd3197c8fe8a550bd24c9a399c065187614fc399491f81ea247a4c2c5cd0aca00cc7f08060930312ec03a829522b525fe3e68e3688ab127c2718f6d08a925e61068209027a108a37cc6f900c125c60fc921092df059c6eb45ff8bfe) (ReplayFast.packedGroup 6 0x1be437285790ace196435e8924801b0054882911f01da09c413b81ff040e484414080e721aa108c0748d2318ba003452a812f10d60d24264866d05da39cc3a88e2100b20eba006c1010702447c26491050cda03b44ce82d105ae237467387d519f647f468f802f04f2346c075854d001a127c690874f096e05240a78a830772340a074c01504e209dc88f80ed220a0ec4103921101ce108c1a490d509920a048dc800f0cda065c0a582d111ba1f548fe80e9029a08c41d186bb020e19a422e853a829b0b741c98c0e81d3005407390d5220a447c336828102960b443ea82d7133a09c40cb827703fe081c908842307020934118891517ee06742eb8bdb04e6127c0a680e884630d9c4b0414b84e2066c00a827703fe4414103921101ce108c1c08281038a0acc52a814b13261cbc3a9812f1a8a3ffc699836b05aa0b2a097d10510d64354007911f0cda03b41d18393025e08c44e28267020e0b3c2ce40e7802a447c138827703fe4414336830b0626039c1738a5506d62f040cd82cb9ac2112c6bd414b98ea066c62e40e7802a09c413b81ff223e081c140831906160c5488282b3133a039c0a58c5d18da065c5ed844b06ce31c20a5c2cb19f6345c68f8ce7094a03ac239814f0296340c1b38c02859731ec0a682cb1a5635cc37b8d6a8597065c1658fff18120d9c2258d2e85971d3439382ca81cf349c69e8c6319de353c6a9827901ce00f40a691490e5a0b2e37c85450ef50a0600a827104ee07fc88281b50666294c16b836714c2112c53342778f921f9c028c6ed0dd62df4028427184e2005452087c903fe328c1038c4d029a00f48829211038a447c2118ded062a0c6465a8c7b19523e1c669861d19b609cc07d91490df21cb41774271802a29043e481ff1946003c882807f04e232fc3e983931f0e153c37c4271876a112c65a82d505ae09da097d11f0f92108486a84c90cfe0b2a00ac0150502113c263801505022be437c842d196a04bc0778a4121ba07fc6678167001e09544348389189a00f418281f3115e3e9c1f8921119520dc41b3833f1122329c65f867f04de0a4c06382ff0452053c66d8ce501f641242569046825f03bc52090dd03fe333c0b3800f04aa21a41c48545189a071417883091952412c07d812f23e21cbc65f875b085609c46638371194d10b600a8281098e07fc2168cce871331340b38385071232fc654855191262182216c42d0866331c1b38cbe898f005447184c68a6f0c2472b44c785020054227c61106ce32fc2278ca285030adc2e98281002a03bc0b381ff043d128635986bd0acd0a0614080151696066468990dd18fa06946c983671b0212841c083871a9600540b384c7065e22ba250c281002a2d2c86e8c7d034a364c1b38d8106e234dc13d81010942071489244c7889a359a250c015169606644718d128503005437d8280860b008c825428196d206946cf8367086e362212ac6b70fb906de37585990d6e1f0207ec0fd15cd049e6bb84331b1103f60d28c7480a3215c48e4015802a096407780b500a2049c08080fd038a07fc6c683850712186c0b6903d0df215140ac8861093615e42c484c682b32c5c0cf8c0e81fb280c12c80ef002a02d409380fd18cd049e5ed819f15cd03f612c821f02de1dbc263407983be223a028c01504b203bc0288d8d03fe434c10f816f098e03f40cf8ae700f22d648c58ed9094101e612c80ef00a2363400a80fd033e28345e781ff1c26186c8a6807881fb096407780511b1a07fc10f814921a600545ed810101fa049c0ef8c3e81fb005456581a50a26096407780511b1a434c5ed8a2703fe384c30d821f02de131c8a687310f161284628807981fa3fec1648b8080a30964077807902b2089410f86f9086e10ec60d805109f105660ac825880f3096403c815982da10dc30d4079802a067c12c80ef044a087c37c84370876186c592805180ea15e42e7401584b203bc00a821f03fe363437d8a02802b2fc457c825902c205bc62684c7002a0144110401584b205b430d8bf115f206dc289800f002a329c03c80fd889a13e200ac25904360584626816f098e05b45f88af9002a03bc11b837b0d721b141a48ce30a922ae42b388f70b8a25b203cc2d306c24894838894080a3055c08b809304b203bc00a81b70a26067c0e281ff21c23634501872f0a921df4028816d0c3610cc1db8003196a09ec6548ca705a60caa028c1170126005487087290e46414c3bf872f0efa1cb401e8157036e144c0cf802d00a2186c1b28255194e33942b980e519b501462198cb50bbe339414080512519005608b809304b2067c29b807901de05646c68015098e0c1462680fd070a0e2430d8ca902da218424d89e314050c1608b809300f2096405ac0ef03f61f8a00ac25901de05bc05a8015189902d60ac8d8d016a0e1430d415984b207fc2a840b584b203bc0b78e13207a07fc6c686f9071215e44308ca880f314dc08b809304b2067c579892d00f2055462680b5129505560fe892a816b01e41c085370e3a1cac3ef8545022e024c12c920b0df2384a03cc117012609644968537033e05548698c4d00f202d438e872b0fbe151437c40b5822e024c5018af30a6e2fec8914079833e024c08b861b04b224b40aa90d3189a2bcc03c80d90a6e0e0410f816f098e056438e80b505e210a20acc19f070e))) (q (q (ReplayFast.packedGroup 6 0xf341d8407d8322170c1fb405595b20acc16982d90b5e2b4c1bd8ceb246209ec1a481110db6067404384251c7a2a8c56e8ad505f208a47ff8383248d014e0b0834f15ad000e1d6800306ee05840b3816f113e014c02a8ac9158e1dbc566405582e606842c68b3b0ede2d02029cab503422b6a001c37702c205b40b3816f029201bc03880ff056e086c1df8003156a2b9456c8ae315d212ac0298aa300fa037c28780b70a461c7426e878d0f6e0ccc2bb405387120ec2001c16f02da058407f82b707460efc10d806f06ee059c0a4800314162b245b2802d00a615142a68b57020201543fe85150b2d01565ae8b31007a2abc54480550a1e1c7419188b107022c5470a8b668203086c378892080a71f7c396871f00a601565ae8aaf1512143c884405387121bec5a4400382da000c597876f1669000e080816106ee059c0a4800316c22b3425580530a8a152c5ad80550aee04743da40558a7e2d4c721907b2165000e080816f02da058407f83a3077e0ddc0b3814900de1524260872f0e621df43c583f114120c740ae80550f7210dc859912b076e000c5a3866509de0e0458988ff11450fc61bb81010a921304398878b079312ac0ae43bf95ae2c8c590876f164d0ec621b8adc869f05b40b0844d15b103fe1d8837702c205b40b3816f00e211345608b3115b203fc2558b350a9229d4260872d0f261e444d484dd069d0ec60b6844d165d0eb610d82b6874705bc1c2c5cf056d0dde0b08385038a05840b6806f07462b645518ae903ca2b741c483768747077c0ee83a287133b841c48ffa874707140b6806f166a2acc5a683ad1ff60e8a1d6ca0f07120e8e2268b2687130c2c3308554870b076c0f18ae886ef113456b43338a7e2b7c895847106662b821a7cac10a7e2cac8958471165a0cce229910c80a7014c574431d965e2d3c253815c863312ac3dc912b169d0c4e287850b176902ce4b380b313a90c1675688c285e331142268c42848b09140f581ed03ca2de2177c6e5200a0eb2176c1ed03d62e0a173c509092606ba16ecb8d03d23132168cc17089a1e6a0dcc755184a06e45a042cf9b6207a45dc4153a4220a8c7bd8153059740ac42842b186ea0df41a491368543197c280428987f6178a140c40b11e909e6255916084ef05646544273807a2a32138c33b230109a62f0874707e200ca12ec43b04b9099e00e80230dca1ab212ac13d20f9093621384250d0e49041d78a9d047f0c5487a4231891e1ecc28f8565016a1752057d1ff015e4b2c34a806d00d620da115c91b005e26641ff829b0e123792113c1f70441089683786948387003c3e98dd681c7038c06e915681c72e7c0718aa6836b1bac4d241ad81ca1152096c1f90f2d0236046812c834f06b42da415d82ba15d20cec85d121905d60068af2829b1abc12a414b8ab212ca099c201102904be7e88e6d0512123c3d9856507421a0c290831504ca1b84757806921e5049e0068bfa82132374465410790ba2062076c0870f5503a632f84fc81cf1bbc0738c0d070e2f62073c38507062f4a053cf7909e101fe3e285ce80bb069c2894051969a2aa40f48adc805f1f443798175133100563748050801b0054882800d005e0b5c02e87c914fa10ec530405d802a441401782d700ba02d4053807f14a610e4530407f8df2005402e80b50266174405a911f00fe155c2ae885b0996235c2e9857e814f005402e9105005e02d400682d70b8e0d9c41d405d802a00bc006911f2372082c05380e7199e1be44ce8d371b6231f453e9105038a01fc076810701d201746d440e98a8a0b5c6b3827918fa04046d88a7d14f6084c7bd83b1001e07141f282b30126086c07481090d761b4c3708127025e045c1b381c31b021ce40a781290e5e1d4c3e5823f04564c943f6858513e504be16e8c2d215a1f7c6a5872f0ea63ffa093c0231f0e048433383bd05b904262a28a7d04aa153c61682270fbe40943e54107a37e21c2073c0a7019600341058015223e46e4882802f1ef60ec416b82d100fe03b4073821b0df203a40838109024e21842bc865904be086c2a84127801e3e1c18e854f0c861aea084c6e5077a0a1c3674107802a003488283b11ef6029c37c810912d503a635c86c50cf601642b540e7a06a089481e816705ba2c0435c86591396049a053c00d041600548828f7b223e19b407690d5014e039c112903d22aa059c37181f281cf082c10d8e9b0df207cc1a4907d0ad20ee44308a77096e1592053c00d002a441401782d1223e29f4419405da06a26446d6405988b2117a017c015220a00347fb802f0f921f9c53e8a7108162d52017c02f002a44140068ff701ce0164053805d03e629f2053c01501ce016433f90d480bb447c86a84c9220a003c7fb866d00fe03b415082b100ba086c74d8f350df229dc17f858f06ed0176112903d02ce2f0a02cc681002a447c8dc9105005e00347fb80ed016a01643268a4114fa29c454f80e9077e086c52f898e80b302d4882911f0cda016414f83b1001e01741a7812f02ce041c05380730df21b84134895305aa0c72097c34f022a14d403040e98cda08940538e210e4a1be2073c00d14aa437410540599eee0c247c3402f805e02d41e4402f801a0054882802f0f92437c8c781b50b16371a017c015220a003403f80ed041600bc112903d12dd00be43583491042) (ReplayFast.packedGroup 6 0x59437388991bd907567af85b10cc61a5c46081c51ebe0b1c70083e50b5a237c2e28e3f0f8e1c1475588051e6e25d483d89a083a7102c2e28f4a83a317242e289e48317102c24c4185852a44da0c0c1810b9624c44e74181920a2472040c0810b6223a2040c7831a5202043b088e881030754466818b0b6e1974349868111560744040889f113621fa040c1d5119a07440e98185031616dc32e87890a66009401086930d0202048498195030102060e990b70baa02040fe83b11ac9060610482110b9a1fa40c0842283a3062c2db88c10cba1a4c34086e903aa23340e884670f0634a434a911f03ea12d40c2878903e214cc06880d500d601a410e86270baa4a9c70085db10f507d623381f51aea35bc590889b0df6359444b820701c233e454587af040a32c20fac4e3164e142c58f41d383a614320f8c4b50042021c8d284930ec237542db41d38bb20a720e8cd2903a235b40e9912b223e39cc28688cc83a3074446681d5a60623a20e8c5c103a1074e46088d50f061a545318d751ada2c9c11285f30bde137c9688d2d0d26229433782bf0f8623a471f85ad11bd074646f818b8b5a23a20c3c6ed030e10a41a883e10c7e191c32886c30a39061e1ef84ed0c8e194428e4185a0761a520c0d09311d103fe44f866b0f1e4c6c47785ad1212210448d83c7120502fe2a38010813b1e3c2d6893e80cf27c44af8973127e0b144da40519a1e1ad4614401180a2174c2d685d50af2004483c91a100ce027488b80ff0d2a060498f931507ee02fc4234181a342004483c80510ba617542bc85ad00ce027488b80ff0d2a1e0c0c281810a621bac0c383f7001e19843c08f8703164b4480a8361095e11920c5c4230156482c4ae418783e6108c88b80ff11d21a543c191170b46211c8e4806b0cc2092442a40ff83e20cec40f88e907ee108c0f985a2813b41e403385790a62167c4328d9b103e2d0c4bc40678a621bac0c390851ca6219431e864507b201562ae87f080a318c4008805103f241e482c91a1030e05cc1b789bb07d225ec4b589d513461b6433b84bf24ba1e1475588070dfa0f441fb8eb512ce019c98689fd20f627ea028c0510a6238d42cf80550b9a095c2b24051802241e4298813903fa07d43bc84d70b3e28bc86e84d9005234a48f88b01104d00460088531077e167c31e864500a205841f540518a6200441df859f0c7a28bc80d85d50af215ec02889210f32256a028c53100220efc80d809c802314c4375801101fe406c21483d70bfa01442ea800f095d03fe0088051013b10a42ea85790af6207c2128457253a468498f869510ca472404e83d70316003c18f80cf0eee01ac3fa4051802247cc02880559c6a1734388405188524c7c8a6842501fe4a748158f8300a90046008805103a2074c75686450c7a46dc29891f3229a1a4c19a86a883a716b449041d186de0144008853101263c2c490409381de0c844974051881600448d085310dd6024c2d685cd23e6453431a8565200e1c447ca912b25ba165481581d106421aa4028802710560dec2dc83ef07a6092c32d85f51116074c4dd88e9013224d20e9c5cb1ab9074600885cd0b5a00448d091f30e2240ac2b2914d1f2a401c375837b0b7208dc1f2836f036a1f6c32d89bb11d227844a3870313f5024e00885311d5a377c8db914d23e61aa42bc83351a51004600885d5226e0a542bd91f10d2900462e985ad124217542e985ad2342046c88b801101260e340e988e9035607540e88ae9223e2e120e9c4371a09024e0f581d9086e3152008c11b222e16b42bd857923421bac43b8093137623a41278c2b09c6074c62c8d0d03d245ac2388b930cb600844158799002203520e9c1d30d410f661048ded10950efe46990f90ba90ee637284e8876b0ed41f2844118250ec69118ba0875b304c6bc842f0872355a1bfc1df03c62e0a1bbc34b0b710d3e5d681db18e50cce32386371da50c762ab88688207040c18e4323801e265218ec98b02bd0c6e8cf912a85f3074c56741bd8a9e158a0c9c193199e2d2c0d28d928327064c59b81a915e9064e0de819285b34b541a940618066424c03042af811620cc1bf4291855e02948a2834b0f060f8471986951a52003c376911706f244c42578e73051e44dc3a1800f0dda44dc14891690a8e040429a8aa11fd203e2052c0a50696047400782af222e48441f082d917f22ef42a986dd0aba08247bf42d9869604740788ffb17f238ca052c34b06fa424c05283e10552247c153c14111d102961a5837d06f20474849800f054e3dec71991c5244a0cfc052806d20f60ef448c86dd23c217544fc42af8baa15c2153c27b06960de408e913706960df48b4891f06f20a9c3a1807b0406424c4908a6f11d10a9e1a58379040601ec1ec811d2126003c376827b02e20adc14885d30b260ef485a91691c96147c2f08921147e02cc2248b9885231f4c89b427b8baa0ada114c2af0051067608087f2823b0a444cb411386f20df4146913682030ee41dd804881ff05b47ca91f10696453414391cf083e416418d40df8d0220ba040c409115501f68d084d30dd616ac33290991dd63a6c4088503236e0204089846f0f7611b471182a721bd014e1d6816d02c22b64029844315b501561bc885113ba044432d819c80a7014c110816d02c22b640018acf02ce01bc02a800f00fa)) (q (ReplayFast.packedGroup 6 0x5ee8538cea82b71e0c04183688263004c49040b3802602ca083c01313e503fe009892681f33dec90883ef03f20a42070c01313c1037e043800f020d036e00989d481a30e8409f40b78f9a47a2057c25d1a75027660983ad076a10d42258d5e8103070c2dc401380260ada038cf0706262edc2888da480cf17ac11483e2807319f4024862104e1004e3c7931b0cd6003c038858100ce004c32e90930dea00e41a080810d021a343498615013a175405b88db0b7a230446a880f11cd027619b83390b9a23c425d879902d605941bd8dcd1bd9020601c83410cd6424c32e85ff00261e3c2d0800f00e222ac0568131119a235429692c30e021f1c34f8eab262622ea03fc07f009100e6007865d0dea424c009878f0b424c6c335807100ce1ba401980af20f200e42ea821d016e02b41118081013a17045a691bd0a5a1c0436989630fba22e205bd0790d021a34349881f066e0db425a85651c5604f486e81fd016a47c41bd8233045e0c92040c0130072175410e865d0cd64c6c84980710446020204ec21d03fa108c803856510d2099c0468461111a1e22046c21d104201fe333819c8073004c3c79093006641e432e866b2636019c05780710dd217342bc8799015a01fc4bc80390b820944040c9a71306023449940399b1600e469d407f80e2160484980130f1e00cc83c865d0af21e64056931b00ce45ac2e685450cd602bc2ff85a1001e1ba40b9911700fe020404e82050846147c43487210a5202dc2e087010d3e1b541a289a0816f269c4998957081e274a04ecd3b185601442e0809c815b1004204894c813b071424f85250f4a1e843c6871b224e1204351800b0df602dc6138205110e2e52040c0d701b603841118205026647da03fc00f216e156425787e10692108c26240398c2e19a2009c0710b021e3c1f981910b424c6c33580670cba17fc0408013007205dc2e2840b042e161c1b9873523e617340df81c108f233848de853f19a900e64758901187223e447e80990c8212743ca879d0c2a1ef43b3868d1dc600e494a868111e5004e038931b0f1e16842c083f30cd619742ff80810dd210040bc809d015a004c06889ad00fe241a068c08d248623b2056c07126361e3c2d08179013a1f1c75583c50c5e03fa04ec5c51e6e1b7c2614081913e171404088b702f6130a040c7c71d563cdc45d407fa60619fc44484bd10da46ba038d31b00e218c43c783f3013a237c48d818b0b42085c4da8999005e18aa03cc5d31a5201fc6cd4071a12601c433b86790ce219bc3c785ad0cba1a4c46f803313e241e41b68231103e2552038c09d09ce0a6c1f3878f0b5a276c2d0931b0cd6100403386e9136a27bc365807108d21e143d688032322378c1e086a50d3e150437e856d0baa3fcc46f897300660264434813d063211dc03c8ade80e3210c46f40678cc63d7c2d6869700ce2664331869702b607240ad80d10a5a3d7c83d86630d2e019c4d086d50ce216c42d0870100e223ec0e9897c80e33d7c05680df00e2198c340868d0d261ba433585b1118e16b434b815b032241ec03389a10ce2020470086cd0e0e17ec121837101f21094181887d106a214c18340f99b32171407f40ad9ebe16b4331869702b60644068852d20f6019c4d086d50102380433585b10b42109c43a894d0e02075498180ad1102489407c829883ab23ec96c897c82b703442968f5f20f6198c34b806713421b54040866b0b621684019907903aa037c0f9860b129a1c0422d8929080625f2033c0671ebe41ec06880811c02198c34b866b07ca1684200815b0a5a07c4477803303aa182c49986190e0107c67b3839a82b70274033cf5f20f6020470086630d2e0f942d685b102b602340f8803320f2075406f806683e30234115832706521a4c340895e83ab3d7c83d80810cc61a5c2d88e010dd200cc83c886901be14cc0ea85f682b73d7c06880810cd616b42d8815b136907561b2891912c1056e200829b1ebe38041f285b10b42179429681791f6625dc36884d1249a26c43c3875d0ed61c141cd88890c5212f4316815b12123d7c2d8907901be2544647822282b7100414d832905fa394416182c122463ae411e40df8cc61a0440680de81f304841b8896481a3020433186970cd63d7c2d685b1135a276c49c8989011b0b841e383270cde1a4a040c8d50cc61a5c3358f5f0d9a1ba40ea889f0682023445580d1114a108c1948081244a03e410e80f10baa133410785570aba1aea07cd225067e0c44852869d14fd03467af81d5113e16c433186e901f2034410e80bb0baa2ef443485350a661cfa068c0f90d9a3d7c3358e0103aa227c1a0808d026241ec33185ad0b620344010801f0bee477c1b282471d920cfc13486950c46208469840f98cd602340ea889f0d9a03e40ad85d504360c4434a915d048e0cfa0adcf5f03aa227c046866b1c0203e43668341026216b42d886e90b9a056c1348ba7067e242a0add07910d215e41888f6f227503e67af86630d2e16b42d886cd0dd201b410e85d5177a21a437289790a6a3dbc92488991e8a1a2407c41318dd2088c83a80c1172e2ef2046c1d5113e198c0f8813101963a0c1ae808c82631084340868d0c4a1a4c31188210f321b5c1dd813102b507c67af81d5113e198c34b85ad0d9a1ba483d86810d1a189431186810fea20843cc85d520f2) (ReplayFast.packedGroup 6 0x1a52066c08900de0e641428134816f01bc14280411b4e02241cc8d85086635c2037c067008201bc1408da680df02240378e15028e008c457869480df01bc01188af22721a52037c5151ee202247c48829027e01bc13583091011019e03382a90d0e032406580371fba022405b85eb07c60d6417f810c816f019c37680cb011200dc7ee80c30122003c4bf827a8123434c04440678112019c035809101de434a035c207074201ac066801f003a1354136812f028d01ae1d0806b00d2099401180d081230224033803f19e2024403580f11a7e402c01f809d8896350a048c03f0112081c0208d51019a007482a827a80cf02443768037011200fc0208067013a35346a88cf1087210d469f8d4301e20b2490d406781de07ec0668021003a02dc033409d811200dc2f5812d012202740858808825b0a1c1cc826482171bb407882c92571027601b85eb011201046d3810b013a3472085c0ef03f6033441e801d07c602de1a88f88813b02240208439086a35c46c283991159024601b80890122027407781871fba3e241ac8f7e813b00dc044803f013a032460a83150a8633c46a384451a7d027604480370122437c04e82c5030e0e5407888c8813b022432b81bf0852062a048d04d0dda081c06580c71cf61dcc1ee8ff707be1ac435c864705fe0aac04e4037800a02241008036800b1bac04480051bba080405b87c909a643740208091186e376c2fe8da716b603bc09981ab1a39024604480051bba08040488331025a02dc043810b0a2e0bfc09ad05b101104ce20c889e8123024400280890a6200fc0208d510ac21fc2096c0051bba022408582010a8e3d52048c0051bba016e0998088800b02dc2c08089000a013402d815f0122071410081fb01961cf405c8c2f19a234540cb817c817320e405c8411107d02e620a883880b702dc04480b9074e0e7c1cc86eb21ba016c3e4812d00ee0cc4404412d8dd6406c11186af10f2362a02dc4d321ba0804063805b045a0dea05cc0b709a6022401f812d1a8e02e410081fb195633c40cd8222825b00fc0208d51016e145c26986eb0112437405c820103f603049348cf104460b8c30040b9811202e42cf8077223a09ea05bc6eb0112081c0968091074a003c05a80b704f504b6044803f1bba01ec101812d0fd6234c18a8cf11a86112c69f412d8112080c03d8135026604b41e688c8812339f442c901a80eb0be40788782806f042c7f3402f856e00bc07b86730af20dd2017c02f0d2900ce410857900c100be01787c5052a17a414e8333218500be017828d06ca0dac15b8037046600cc0b7821f01e647cc2e68223026201e419c81b90afa3ab415340339042088c2bc8032806f00bc1468f95006e1d0c1b44037805e0a340b783651f2a0adc1b585cd0432087c8f980f30dda0d24007857d0a8e1b942a987b1095e2e5c8d687e1031e118c267829b035e088c11282a70ea900be15b85cd02de0d842bc81850dca0ac41c78393005e1bb420e8235072e453410c860f001e1fc401b84750a9e0f3403c8090805f0d840c282b1071e0adc2bc86e500ea08cc114869504460a54410802f02d10ac615b83610af206143728075058608cc114869504460a54410800f056200bc3e042c3856e1b942bc85cd02de1bb43a1835104323834325800f0a8e1fc418e87e12306063c2578b9708c6133c14d8bff035e08941618248830b0adc2bc807503090d861b0837589460da6030822286c344c434a4185830a1a52052c6430c9e1fea029c1c5036a196c330836f010e018c375867f00a617542e9853912b2003c85a9117174e164c0b880a50db6125435d86070d2a3fec2058876814b009c918848b04960cb411780a480a707140438845205601dc8a691f3043241640298361004e092c117837486c3071436d8495248207c409281c886bb172449d4345868a10f41ae8345087633d21aec431068b0d141ae84491abd0d762288345888e33da1a0d007077100be37686eb10ba00bc51d433981ee03bc39d43378b4e092208ec34b0522047452888808653124403840df802214c41b78ddd0dca037a193c2d306f50c7e0b3885085330a6405f8012859f0b3c63e4319817e0182189c74300c1050e00787d30726219a04ec4eb0286489404e42cd8d2a0b3434942858a6e03c41848285012e43d2067c74b019d0b766c3837f05b90c1e3c19282860b3d5c9978f5485fb0f3414842f98f0639d432442e98dda0ff2170c9711ef504ee012801d027627fa160cc8709b63202036c2c100da059c2be42c78c76193c174822885830b0411142c586a20f72161c2a709c10b066f589af2056173437c401783d2005a15fc2a91ef90a9e0e2801281a3081c068429d897605c402441818756267c664401380260602144c01305110a6e00983048533004c78d4269802624f212ec01307d1095e00983b284a3004c4b34249802626ea123c0131601090e00988e4847b004c4674237802631aa119c01307d908c60098c10845f004c3ec421580260852115c013118508a600983f6844b004c4884223802623a20fac013128d07c600989ea83ab004c4d141d38026229a0e6c01311790726009897a838f314c0e381cd05f1071e57481c715f507061ac8028837f050444f418b8026046c0e28a4f21ba0bec3e482a68153004c2db4083802602a416b808318d5)))) (q (q (q (ReplayFast.packedGroup 6 0x7440098b970b9d017e15b822b24d20a62025c00b0262042c10c80ef043e05bc17783a911c600541a48dd706a6012c716822d1fba0c5c35b8229006e0454454805f0bc101a613f8278806f406c0494015802a291401b86eb0d7e1acc376800b23e64534052806914be05840b6824d0bc1029637684250d7a04c48f3821f01de029450a81e91455005600a8222806f002c0988037150229140f081dd144202d451b4037801604c401b81e503c6077c51680b5143100de0058131147a07ac0f68a2b016a2852005c1310016285c3218a4f0c761b1c99386eb045602a4642400b856e1754098800b05f61a2c0b2800f019625fc1d288d880170adc01b90dd018e002c05e827b0caa19a443486b9017e10a494e87e501824c9c05440c1826200dc86e800b04f602f415b86690d72195443480c70ab203041f084290fca2a5c1b389b306e202fc90887c9038e31841158811089603240e9889b14b10326098803721ba318405e82b704f602fc33485590456204411e85cb036502f601b90dd001609ec908816b018e2e9c2be8ffb2289002e01b90dd0262088c00580c70f9209a42134037856e175401b80c9056e04c406585790af6031c212842706921b94429831500fe0ebc05e81430219032601b87c904460adc09880bf04b2362c05cc0a905d20a9a01bc0370ba60ada01bc7c9056e175406480370a7205945de80ce806f1f2406482b70b5604c40e380372422088c1248d8b01320d7201bc2b70baa00dc1148001263e02e2064c13103a20322086c2290466060203bc1452122043c007807702c2479c08686ed073a0c1a086c161043e02d48f381452122043c03b894304460434052c00f04fa0e84052410d81e6043419c8d290b3e1782086cd9909f621d2060c6470ca2146415f40178182005c5bf81d718b1042e1228c7e819b03340e74105866e041a069c3ef01a60b840a984a3063e479a069c3ef0521034680590dd10a103364098db28197003c18e897e818f046c1058130818b1aa424840398cc20db401c40c3859e0bb45e681e71915030600b81d903da2dea05ccbbd01a502de18c8222815f0d5c0e040ad98de32dc0ed8ba8813f17043df409d8692067204dc31312c102461a08010809f1084027401783d6005a041d331010502260f1863280fb1af40a6407b838a0dca037c13d0d4d01ae2d5807d0311019e038804d809a016e2058130809f01841a4925104aa0d1c2b4802f018a097c2a787e8809b088c0268313080e0722026c40103a9012e371886f06a5011e33e932680831c5461681a1199d002e3e481810282238c1f287c9001618445d28087020a00a40c6817b00f60a8c2e982428017238c0058087020a06341f282908017238c3e48047009606c464f83e50f92238c0d888b5008209ec07281b107ca1f240b590f70cd200940a58c9d0a9a142c0d68c9b246a13bc26e84f522261e943d1878d1d96453c005809f05660aec15e82b5051603c419f830f10d9012e2248aea808f238c86e87c9034a071c098404191c643743e48769222e09ea01bc141044500761aa80230dca025c4424005806e0074002808900820e6431c4041803a001401b8537011201044e88ff107422022020c01d000a00dc29b83151ab900fe704822d0dc212340de4037803a00dc1848089040e07ec05740378112081c0fd801d000a01040238399007e369c5408d83006e2c2201fc01d0112011c1cc803f000a081c0fd804b086a202453480368097010421a8d84808f022410381fb0402007402380b90bd604b44578808808f0074835803f000a435404482070402071402680411b4e33445408b4d1a7200dc6b482b90e2d00fe04481fb14ae010468e8005040e007401b834510120e647cb8163001e0d6c306855f117d00de877832b0cc21c3200ec005011200dc00e81fb1fe1007601f808919e200741038118803b00fc0448005006e011c655801d0f4d011e1008f4c803b00fc6788005006e435458c8199011201046a8855b1aaa151400e81c5008d007601f8cf1000a00dc86a8b190332395c06a8d3f003a072c01f80891a9a458c04e40478096013c04d4037807e022401b820703f604646784037806e019c01f8cf1008e3534002901f1632016c65581990395019e01f8cf1055200fc0238d4d000a022421a84391a8634fc18283911e821f92023c03f006e0c2c69f803f08a233c201bc0b50111001601f8005006e019c0238cab00d6032c0378d4d061634fc228803f008e01ac0028067006e32ac06580c300de35340488cf080df01bc424882302ee0732037c413105a05e444f406b807e011c0358d4d00ce02b2035c0670112081c21340478112011c18a806a808f022403780cb016e41ac48c8137008d02de033806f0196022400780b7026e04f402380ad00de032c0338037000a01046d38cd107ea390c2f385f91106213c0bc8816816f019c03780cb018202dc063808903f6010405c8da7019a381440440cd8916123c33d88c4816f0224020828707323e5c1c580b9090a369a023c26100be011a037c08900de0e6405b894306a603440618283011200dc0378399016e0334404816123e60122068c089006e01bc05b894321be03240778a33212103364a180f1061228cc86f90910193362c11140b7811202dc28b806f07320e9c09d8285012e033417f80c91002) (ReplayFast.packedGroup 6 0x197c119824b014e02a438c805c809f018409e85650692017c1be8379051a0eec2ea821d14ee018c340806f009d018e09e8565051a17544108483043a00b43f48533003e1a343c485cf24360b5482880a880bf0adc030805f04ce412c2ea405f80c21b9409e805b0cd205ac88b863b0c860484027802300be026c3b2868c80bf0adc03086e50cd2190c31d91170af204f40178101041203c4349405b8aca19542b54037806e0002022c0cb113900ee93d8268806f007c0c8402d82da261a00fc037005a02dc8f980450b2640ac00f83210dd602fc01d80db00b6018c1a5805f06ed018e91882810651017e01b802d016e45343758045003e0c848158593017e00ec06d805b1f2a003c8f985950d760dec373867d20f622a412580270922019a02dc045016e00dc05f801f064247cc2c986eb1492125c02d80708077225435c803b0101015e53f828f0d29011605b804480a7030c025c223049216a40704045806e47cc05f85cf02de15f201ec3270b7100de05f8369006e007c0008f3f177a175201bc037016e04c400a85d5006e1a2c0e2801f1eea445c12b8bbd0446409c4f4803b84620f3498f8426806f02dc000889d0ba9007e05b8037003e175201bc0b701be018c01b90b502de174a01bc36f005a037c5de8f590dd6018c0438593036a196c5d3800f006e0c2c269867f0d920cc48f085cd026242dc85a81710b56447c88b81c90446039c02281ab00a500de34a832d0c0e122c36d86ba805b02dc000401f844601ac00092dd0262007c12480df00a602640fa401f8cc206d200dc131005a07240008107003621740c8931f0b8a07d41548107042e007c2b785a1049200dc41980da806f10343828805082d007e0838217003e036c20286d9013e14b4070402d800206448b483e50552098c20d8223020e1a040988217009a00040c880d31cba21740b985c500f607d42b791f30492197c993883301da124c015c07101b5007e08387f7049215bc0fa400b8322002a00bc6210c3e012200ac0170199000e0638001042203bc2a2800304260adc2e68635200e024411181070b4202a407084dd002a07540bc8ccb199a09743688735189205441ed879e802b03e43a482f907c5000e001813106d2000c0988211002a00341114015844638d40024011801a001608385a501c1000e0e280018002002c09880050022077c0f18003002a479c694859b003500560b0816705ba2dac0d182228007000402f8010800304c400282b7000202fc00d4001801600543e4800501de087c001821911c602d48a691f3026200440ef8289007a1a6c01b882706f6164400f81b5000218fc11492830712088c405819f089a2f5200fc7c9026207940ef82751fe2439c1758681109a007c1c488a10495006e1118177020d0046111800b0022437400d91f302c24534307815523ce0b4200dc00b002202d4111800b0022058486e80050262006c0f08e0d1b31006e111801121ba002c0b08e0d11c100461118131000a004400a810b0f92006c005819f11c6234200dcae903ba2d32008c005002a002c008801b0f9203bc10f8003034a088a00dc011000a002c09882230342069400d40118022088a00dc01b047600aa008c011001645348f98005002a04c4016801b01e608ec3078e1300560d3c0d182dd09e6012c63b82e300761134056404b89e603cc0ed8bb305c611345d4803b861a0b5c912402d8022002c8a68005002a04c40cf802b02ce479c056800f089a0d3c1b5836706be0e5c807402b96ee076c5ee40118016453400a87c911c608641c482d10445001600582b723e64534008800519c217343e78ce319ba2bec2728249002701e414b400581c200b4009802b000900b6008815702a22fcc86e8c4e8057004400591f3056e035c10f816717e614f429f8ce319aa01a466e80a901ca13dc57d4013802212ac66e40058ada004400591f3002a0adc098800500262fcc29e853f0056338c66a87a500d21edc66e8107015214bc1fe854500ee3dac2df401380220054005813102ce437447191e7043e02b4085827f005900160058011002600148f98015056e04c4389805722c21df43d4802b17e6059c86e88e3043e313c0858125076e00b66608397241500ae29e853f19c633540348cdd0a4e13740544013805a00ac5f9823b15f5001601d8005171d0046025801300160adc098809302c205148f38011012f1cec15340938026012c00a82b70262042c212800f0696024c00882a7172e004415385cf1e1202a2034d0990b75012e0098015056e01a409880970022012c15340978262024e2e481f080d3002c07783a3043d00f600580ef15720a22009c00b002602d400a82b700be173c06580768027004c01e805f8262017c2e580da80bf00541b7804b87fa02a201ec00b056e004c2e6834900960e048a6801502621f2407788e304320e2410f837b02921a542e482f1007a017c5028ab717c62f945f68bef005601a202fc05f1966113465e405f82561ca439187310f161cb43c9905300be32c41e48cac80bf017c2268cba80bf12ac075852702ba137480a8cb88027012c005914d23e604c400980ef1572017c049889b013a025c11f405f801603bc10f816f157200543e4800d0512159402f8c91233d004e098801305b9024e2ee926904e9004e00a82b700be42641a4800f0262)) (q (ReplayFast.packedGroup 6 0x641e58423053e08a2008c2b700020024008801d0b8e1944323864f0c7e007c10e81091b1a0a5c08240118ca2191c327863f00121a4c00f851b0c92000450d821b043a177c15080a88013006408b80090b420adc00f8001002200bc3c18031008207cc01685d5042600ea020c7830c920a4c0698bf900ea03dc10640318032108c1e580d3023900be0088009056e007c2d08117003200bc2ea8213006207cc01dc01903aa0724083834302f209741e14035845208cc7f98df5049100c615b8001005e175410e806120f20b8412982b7001200bc2ea800105c24a0c0fe898508f607fc1fc834b07c20dc41f2806120f201f43f886e10da6004412886ed043a084c007801f0b42045c018833f0526366c8ae91af055e0a8400c81c9020e036c12492fd10061ffc3eb87370c063fd44a24031856e00242ea8001130a018483c807d0d2a1cec25a847f018900be15b80090002018483c807d003e173486e80a9005a1bb43f888330da6036c00482b70002082c1fc801f0b42041c01a80e0805b0adc00480010b9a4374105801100270064211401180120adc000806120f2007c00885d5015215e432f87988023002415b931f000249ec00f85a1022e0064109823303aa0724083834302f201341e140098022002423e80110012004c5b740239b2236545d78d8f198612ac1e88522802700440098061001203cc0b3801900f21d8c34090dd04a60b840014013802208ec00440118002018471a90dd00220822004c2b70ba6002400980090cbe40e427f40098002008c62d8023038a00640b3802d056e018410e8545005e00ec018804101c62cfc5d88d9f1ac201141b58893077a2184699826f04720ae40044045998e2ec40e287410a56064c0fe80fd029e160c396871f01123672020c167009e2e3465a8041196a00641af889305ca218411980451951013e00c81a5164a2ac4020835f11260b944308233162e01168e782f504a1010621f8740807729c452081a5141900c615b8061005e00640b391f10b9e003c2bc891720d21f02017c2b7043a018401681670046003c1b8836306ce00bc020803b008a1bb401884af172e012e0d780da806300b401182b702ce018410e802f008200ec007837106c60d9c02286ed05c201f43f8833f0526012c0fe827322ba09bc03986e10a8a07142b2808b006212a4825802501f60b9c027850502524aac396871f00b6448c0728bc680b72be45588b6901122d7a027cc4d1706321c160852280970d8c00780190422040c1c24045803208a421181f300060acc19d8a7d177236045a58d4b1a6e040c24d80d914b636b2020c01906022a3c2438e071c0a3ad411b402f86ce0d8c1b8816700c201f40168023003222cc01783230dc2010411491cf04a2011411b81fd00960cbc136404b8032012c6368d3d1ab60e1c0e4404b8096013c15c8ab105ea2c5a027cb9b05ea349a025c01901fe012c5ce8b83070e2eaa025c2f5089a3502022c3cb263a0bda020c1c500320acc17082db25a2108c0f9931d1a6e2ee46b382f701ba0022017c6ed058d00b600781b70455008e025800c803b1c5402081a903762fa2001c42303e6000a00dcfa70465006615b80230002008c00f91831cba00b41a8885d009e006c1e6841b003200748a69165108a0344815800f0046013c44086950e7634a43ba91f3229a04c40e1837906fa1adc709824b0be220c43b887891f324aec2f080db016609240328bf51791007601682fd00350066016801b079a0a44016801b079a0d44011885d0b9e00bc6eb80190dca01b200dc023003e460c016801b0ba645348f9801d0b9e05bc19a802f20b213ec439401d8046217402285ce8037008c42e805b0baa011402d85d5003e008c0988015010e063c00d80d51eb200745de401b803e008c00d405b805a008c00f804f00b61dd48f9914d003e397402f82630d021fd4251881f05de0ea40b3849506620b6428f865b0bc2036c431808f09de1ccc070405f803e04c442288810e76025c059804d1775016e011821302e604c40918161016a087c8f387450672041c04b80b301c2184c7cd81ee809f008c15b80d3006d00b601b8023856e018409e801f0692013c4348535004615942ea808d096a12c42e780a901620adc030813d0aca0d2443485350baa023425a802d062608a416b8694804700b415b83130452018402788690a6a14cc1528023027a007c1a485790af6023403f84c500b60d4c0a180a1067a4b4202dc2b700c2013c4348535027a0c4c00f83490af2023426284210af601fc0168229001e0d9412082df1d92153c48c80bb0e4225e2027c02d056e01841898229004604f437283490c76190c35e856b009e0dec72a8ec905a61a3c1238764809f0adc030813d094215e4321802d062608a48618100804704f43728349001e0d9c02d8e551d92013c32184a102d615e409080230eca09c2027c6690f821752016c2b70692017c1be83790776003c00f806106261b940168579005e04040278a55162216cc4c6881d0c76190c3268691205203a4115890e809f0df41bc828d003e01840178579001e02a432f8799009e27a40a081070b66248c8148ee30b82036a027c65f150603d405189790d26190c08f402d80c204f42b284a10626007c1a4805f06fa0de414683bb001e175410e802d14ee44ec02786370cc2) (ReplayFast.packedGroup 5 0xe003921100360adc00c8001003e018410d821d000a00e498f8003016a04e40048e051f0e00a45e580a88013000400c8061000e484498f8003016a108c0f9801b0cc23bf43c4802a800b001c9088019000a4c7c21140058012006415b80072422007c002800d1d6a07cc00e8d8d05ae36c43308efd0045006e15b8007242200840008061003e006c054931f091225e486a802c8037001c0109211263e006a010c001056e007c01780a9056e018400f802f043a00840558105001a00245018027004a049c33a80da805f0adc10e801f00c2001c01380250cc21224002802f0ff20164006804a805f0adc10d8007005e13dc235833b0ed900be15b80610912001c98f92110032108c0f985cd003e002407088b90047036c2e081068037002400c81f30846171a008c00700120064988802d03e6020c0d34007803600440048023045208dc376834b000e3fcc079912d005e029c360883321a61bfc01080850cfa00ec01882b68077197c00487ef056e01842b280570065001e15b801b04520d2c008823700460024000801f038a01848e781fd03fe087410d868504a21bfc01880070456141c14b8b511a2212e4265881a800f002427c817505ea001c3338276800f002400c8f9511460564003403184360874004898500ae217c34a4023803600440048019045208dc1a5803104b20adc00f85d50152008c02b865f1ff644dc587869512263422018c2b7220a006c1148023800234942ea80610aae015200dc2b70002018400f80111f5e002400d8a5502821754054910520f215e432f879912f1006e0088faf046600040e28009003208742dc86bf003644147f986c109ba108c0f9801d0b9a008a00dc001003200242dc834d043608740088faf0466018400d805d0d02173480381fd016a3acc1928a85104900be376801901e64a74053402d8012006421181f31435006e0048019084608cc4b440118ca2193c00c802d002200bc01882b700360874000401b8012006c11483cf05521bfc15680310002086c01d828f0ebd00ee00c8f9500921d7c1bd86230bd9006e018803b005a002400d805d008203dc3c14041800200c400480190b721b1435c86470c7e0adc34980610b9a086c542864910be158a01dc0f31ef100c60168009006200ec0a09105041a000201dc031005a0044004801904520f3c154803b06f641ac0ad8009003227b434c8383039100ee0188229055200b400886510c8e193c31f80090032482c90d8c0702121a6404a82f304a100c601680110ca2193c00c802f81a621340f9402d856e002400c802d005e0f541bb81130ba900be323863f0032108c1818692805b))) (q (q (ReplayFast.packedGroup 4 0x1400f91e301a645941a5837b04960b342f9868120a221140548052801b0adc34a800b000e006400088d3000a086c10e80610696005c188837b00ae431c35585648017001c00c80050696015c7ca4009803245347ca4007a0560002002c2b700060014000816f20b20064469800f0b9a007c01b80790b6607e410e8061006646bc88b80570d7e1ae4362867b131a15ac5c58bdf0636096c01c81f300690016000800320560064000800311a60adc01b8061043608742b290070b7208a402b8f9510be00f434a4003856e000400c85d30baa007c88b80030262217400583bf230639740698005002a072404387c9015e003c1488057226e08bc125865b20f639ac05c8042800b007c00180011f1a007c00182910015000e000800305fa000c2e9801f00c202a432f90790baa15e43cc80128007174c00f80610152000c784865f20f217542bc879900323b6c5ba820f0aae1fc40f9802a8007174c00f80610152197c83c85d50af21e640008019040a000c0f980010ba6175488b801f010e018483c80a90af2081400181950222015c5418a070d2a197c34985b30c0a3c041278c2b00a2142c06d40038002445c00c8f7b06960a448828057226e281c1178695008e44f46844001800e4c7c00380032422198400c802d0022108c77e92cf0001) (ReplayFast.packedGroup 2 0x2c003800500020064069834b10a21bfc1bd805707a61a04007818302fe07dc0308033007e0c92007c0050002001c00580d310a20f4c1a5805706f6003407b86ff001e479c0b7801f0d02001406986ed0032478c125865b20f639ac329832519220852006c00d229a04c415b86950016001c00c800111a6)) (q (ReplayFast.packedGroup 1 0x14000800703f20f3400482ca800f00140008019000e002c00680f7001e089c110915505c22fe419f834b06f61a041928e0920f63892007c00d01ee) (ReplayFast.packedGroup 0 0x2230006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25297 : (runProg 6 (evenMask 217) (s25297,get4 s25297 0) p25297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h32 h63 h64 h78 h90 h96 h104 h106 h111 h120 h124 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s25297 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z742,Z5993,Z742,Z742⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7077,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2634⟩,⟨⟨(R u65 Z206 65),Z4626,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z990 4),(R Z6592 u111 111),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,Z7268,Z1787,Z1787⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u1 Z398 1),Z4973,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1156,Z6782,Z1156,Z1156⟩,⟨(R Z1973 u104 104),Z7435,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3331⟩,⟨⟨Z638,(R (R Z5529 u60 60) u124 124),Z638,Z638⟩,⟨Z1341,Z6909,Z1341,Z1341⟩,⟨Z2295,Z7701,Z2295,Z2295⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z6092 u111 111),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1596,Z7132,Z1596,Z1596⟩,(R u120 Z2699 120)⟩,⟨⟨Z257,(R (R Z4749 u62 62) u78 78),Z257,Z257⟩,⟨(R u117 Z1056 117),Z6713,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z7302,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5054 u60 60) u62 62) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1179,(R Z6823 u104 104),Z1179,Z1179⟩,⟨(R Z2029 u111 111),Z7479,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3412⟩,⟨⟨Z658,(R (R Z5578 u60 60) u124 124),Z658,Z658⟩,⟨Z1384,Z6973,Z1384,Z1384⟩,⟨Z2348,Z7772,Z2348,Z2348⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4358 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u90 Z895 90),Z6280,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u32 Z1618 32),Z7173,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2742 117)⟩,⟨⟨Z316,(R (R (R Z4846 u60 60) u78 78) u124 124),Z316,Z316⟩,⟨Z1098,Z6737,Z1098,Z1098⟩,⟨(R u53 Z1877 53),(R Z7350 u111 111),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u121 Z2942 121)⟩,⟨⟨Z541,(R (R (R Z5175 u48 48) u60 60) u124 124),Z541,Z541⟩,⟨Z1235,(R Z6845 u111 111),Z1235,Z1235⟩,⟨Z2157,Z7584,Z2157,Z2157⟩,Z3465⟩,⟨⟨Z676,(R (R Z5715 u62 62) u106 106),Z676,Z676⟩,⟨(R Z1469 u61 61),Z7012,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2415 63),(R Z7812 u111 111),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4518,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z958,Z6480,Z958,Z958⟩,⟨(R u65 Z1700 65),(R Z7212 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u4 Z345 4),(R (R Z4881 u62 62) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1121,Z6757,Z1121,Z1121⟩,⟨Z1935,(R Z7389 u111 111),Z1935,Z1935⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z577 68),(R Z5290 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u90 Z1319 90),(R (R Z6871 u104 104) u111 111),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2235,Z7648,Z2235,Z2235⟩,Z3530⟩,⟨⟨Z719,(R (R (R (R Z5786 u60 60) u62 62) u106 106) u124 124),Z719,Z719⟩,⟨Z1498,Z7055,Z1498,Z1498⟩,(R u121 (R u117 Z2550 117) 121),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3976 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z753 u111 111),(R Z6008 u104 104),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z7091,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2649⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4664 u48 48) u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),Z6614,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R (R Z7280 u104 104) u111 111),Z1802,Z1802⟩,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z4999 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1161,(R Z6787 u104 104),Z1161,Z1161⟩,⟨Z1977,Z7449,Z1977,Z1977⟩,Z3341⟩,⟨⟨Z644,(R (R (R Z5548 u60 60) u106 106) u124 124),Z644,Z644⟩,⟨Z1358,Z6923,Z1358,Z1358⟩,⟨(R Z2318 u61 61),(R Z7727 u111 111),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z6158 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7138,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u53 Z2724 53)⟩,⟨⟨(R Z275 u78 78),(R Z4773 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1064 117),Z6722,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z7328,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2930 121)⟩,⟨⟨Z515,Z5104,Z515,Z515⟩,⟨(R u32 Z1184 32),Z6830,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,Z7502,Z2083,Z2083⟩,Z3424⟩,⟨⟨Z662,(R Z5661 u62 62),Z662,Z662⟩,⟨Z1388,(R Z6979 u111 111),Z1388,Z1388⟩,⟨Z2366,(R Z7783 u104 104),Z2366,Z2366⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4391,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u90 Z908 90),Z6306,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z7179,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u117 Z2747 117)⟩,⟨⟨Z323,(R Z4851 u78 78),Z323,Z323⟩,⟨Z1104,Z6743,Z1104,Z1104⟩,⟨(R u117 Z1900 117),(R Z7359 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2946⟩,⟨⟨Z546,(R (R Z5219 u60 60) u124 124),Z546,Z546⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6851,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2196,(R Z7599 u104 104),Z2196,Z2196⟩,Z3471⟩,⟨⟨Z707,(R Z5723 u62 62),Z707,Z707⟩,⟨(R Z1473 u61 61),(R (R Z7024 u104 104) u111 111),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2420 63),(R (R Z7834 u104 104) u111 111),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4544 u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z967,(R Z6524 u111 111),Z967,Z967⟩,⟨Z1729,Z7230,Z1729,Z1729⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z4901 u60 60) u62 62) u78 78) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1125,(R Z6761 u111 111),Z1125,Z1125⟩,⟨Z1945,(R Z7408 u111 111),Z1945,Z1945⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z5428 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u90 Z1327 90),(R Z6878 u111 111),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2240 u111 111),(R Z7657 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3536⟩,⟨⟨Z723,(R (R (R Z5799 u48 48) u60 60) u124 124),Z723,Z723⟩,⟨(R u32 Z1503 32),Z7059,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2581,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4006 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z757 u111 111),Z6030,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u63 Z1568 63),Z7108,(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2661⟩,⟨⟨Z225,(R (R (R Z4722 u60 60) u62 62) u124 124),Z225,Z225⟩,⟨(R u68 Z1013 68),Z6634,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,Z7294,Z1813,Z1813⟩,(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨(R u65 Z430 65),(R Z5010 u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1167,Z6798,Z1167,Z1167⟩,⟨Z1995,(R Z7455 u104 104),Z1995,Z1995⟩,Z3355⟩,⟨⟨(R Z648 u78 78),Z5553,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1370,Z6936,Z1370,Z1370⟩,⟨Z2326,Z7736,Z2326,Z2326⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4110 u60 60) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),Z6206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z7148,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,(R u53 Z2732 53)⟩,⟨⟨Z281,(R Z4802 u78 78),Z281,Z281⟩,⟨Z1070,Z6727,Z1070,Z1070⟩,⟨(R u68 Z1848 68),(R Z7337 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2934 121)⟩,⟨⟨Z525,(R Z5128 u106 106),Z525,Z525⟩,⟨Z1209,Z6834,Z1209,Z1209⟩,⟨(R u121 Z2121 121),Z7522,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3430⟩,⟨⟨Z666,(R (R Z5677 u60 60) u124 124),Z666,Z666⟩,⟨Z1392,Z6997,Z1392,Z1392⟩,⟨Z2388,(R Z7791 u111 111),Z2388,Z2388⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4400,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z935,Z6318,Z935,Z935⟩,⟨(R u64 (R u32 Z1626 32) 64),Z7189,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u117 Z2751 117)⟩,⟨⟨Z330,(R (R Z4859 u78 78) u106 106),Z330,Z330⟩,⟨Z1110,Z6749,Z1110,Z1110⟩,⟨(R u117 Z1909 117),(R Z7367 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u4 Z555 4),Z5247,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1274 121),Z6859,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R Z7615 u111 111),Z2212,Z2212⟩,Z3491⟩,⟨⟨Z711,(R (R (R Z5735 u48 48) u60 60) u124 124),Z711,Z711⟩,⟨Z1479,Z7038,Z1479,Z1479⟩,(R (R Z2503 u111 111) u128 128),Z3780⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4562 u48 48) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),Z6556,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),Z7244,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R u68 Z366 68),Z4923,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1129,Z6768,Z1129,Z1129⟩,⟨Z1957,(R Z7420 u111 111),Z1957,Z1957⟩,Z3204⟩,⟨⟨(R u68 Z592 68),(R Z5479 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1331 90),Z6892,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2246,(R Z7670 u111 111),Z2246,Z2246⟩,Z3545⟩,⟨⟨Z729,(R (R Z5829 u60 60) u124 124),Z729,Z729⟩,⟨(R u90 Z1533 90),Z7064,(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2599,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z780 u48 48),Z6068,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u63 Z1573 63),Z7119,(R u63 Z1573 63),(R u63 Z1573 63)⟩,(R (R Z2691 u56 56) u60 60)⟩,⟨⟨Z248,(R Z4737 u78 78),Z248,Z248⟩,⟨(R u53 Z1027 53),(R Z6666 u104 104),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1817,Z7298,Z1817,Z1817⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z461 u26 26),(R Z5029 u48 48),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1175,(R Z6815 u111 111),Z1175,Z1175⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7465 u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3375⟩,⟨⟨Z654,(R (R Z5563 u60 60) u124 124),Z654,Z654⟩,⟨Z1375,(R Z6943 u111 111),Z1375,Z1375⟩,⟨(R Z2344 u111 111),Z7744,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4195,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z877,Z6236,Z877,Z877⟩,⟨(R u32 Z1614 32),(R Z7159 u104 104),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2738 117)⟩,⟨⟨Z306,(R (R Z4816 u78 78) u106 106),Z306,Z306⟩,⟨Z1088,Z6733,Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z7345,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2938 121)⟩,⟨⟨Z532,(R (R (R Z5154 u60 60) u106 106) u124 124),Z532,Z532⟩,⟨(R u120 Z1218 120),Z6840,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2128 121),(R Z7536 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3454⟩,⟨⟨Z670,(R (R (R Z5690 u48 48) u60 60) u124 124),Z670,Z670⟩,⟨(R u90 Z1422 90),Z7005,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7803 u104 104),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4482,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z948,Z6370,Z948,Z948⟩,⟨(R u65 Z1689 65),Z7193,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u4 Z335 4),(R Z4868 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1117,Z6753,Z1117,Z1117⟩,⟨(R u117 Z1917 117),(R Z7380 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u4 Z563 4),(R Z5266 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),Z6865,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z7634,Z2223,Z2223⟩,Z3503⟩,⟨⟨Z715,(R (R Z5759 u62 62) u106 106),Z715,Z715⟩,⟨Z1487,Z7044,Z1487,Z1487⟩,(R u57 (R u53 Z2518 53) 57),Z3799⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4592,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z982 4),Z6582,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),Z7258,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨(R Z384 u104 104),Z4967,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1146,Z6775,Z1146,Z1146⟩,⟨Z1969,(R Z7428 u104 104),Z1969,Z1969⟩,Z3209⟩,⟨⟨Z609,(R (R Z5500 u60 60) u124 124),Z609,Z609⟩,⟨(R u90 Z1337 90),Z6901,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2273,Z7688,Z2273,Z2273⟩,Z3581⟩,⟨⟨Z734,(R (R (R (R Z5850 u48 48) u60 60) u62 62) u124 124),Z734,Z734⟩,⟨Z1553,Z7071,Z1553,Z1553⟩,Z2610,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z743,Z5994,Z743,Z743⟩,⟨(R u32 Z1558 32),Z7078,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2639⟩,⟨⟨(R u65 Z207 65),Z4627,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z999 68),Z6602,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,(R Z7269 u111 111),Z1796,Z1796⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4976 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1157,Z6783,Z1157,Z1157⟩,⟨(R Z1974 u104 104),Z7440,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3333⟩,⟨⟨Z639,(R (R Z5539 u60 60) u124 124),Z639,Z639⟩,⟨Z1346,Z6913,Z1346,Z1346⟩,⟨Z2299,(R Z7702 u111 111),Z2299,Z2299⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z6134,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7133,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u120 Z2704 120)⟩,⟨⟨Z258,(R Z4753 u78 78),Z258,Z258⟩,⟨(R u117 Z1058 117),Z6714,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z7303,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2927 57)⟩,⟨⟨Z493,(R Z5071 u62 62),Z493,Z493⟩,⟨Z1180,Z6824,Z1180,Z1180⟩,⟨(R Z2052 u48 48),(R Z7483 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3413⟩,⟨⟨Z659,(R (R (R Z5584 u60 60) u62 62) u124 124),Z659,Z659⟩,⟨Z1385,Z6975,Z1385,Z1385⟩,⟨Z2353,(R Z7773 u111 111),Z2353,Z2353⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4376,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u90 Z899 90),(R Z6282 u111 111),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z7176,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u117 Z2743 117)⟩,⟨⟨Z317,(R (R Z4847 u62 62) u78 78),Z317,Z317⟩,⟨Z1100,Z6738,Z1100,Z1100⟩,⟨(R u53 Z1879 53),Z7353,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2943 121)⟩,⟨⟨Z543,(R (R Z5176 u48 48) u62 62),Z543,Z543⟩,⟨(R u57 Z1248 57),Z6848,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,(R Z7585 u111 111),Z2161,Z2161⟩,Z3467⟩,⟨⟨Z678,Z5717,Z678,Z678⟩,⟨(R Z1470 u61 61),(R Z7013 u111 111),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2416,(R Z7819 u104 104),Z2416,Z2416⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4524,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z961,(R Z6481 u111 111),Z961,Z961⟩,⟨(R u65 Z1703 65),Z7223,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z4886 u48 48) u60 60) u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1122,(R Z6758 u104 104),Z1122,Z1122⟩,⟨Z1937,(R Z7392 u111 111),Z1937,Z1937⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5295 u48 48) u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u90 Z1320 90),Z6874,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2236 u111 111),(R Z7649 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3531⟩,⟨⟨Z720,(R Z5789 u48 48),Z720,Z720⟩,⟨Z1499,Z7056,Z1499,Z1499⟩,(R u121 (R u117 Z2551 117) 121),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3992 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z754 u111 111),Z6012,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7096,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2658⟩,⟨⟨(R u65 Z214 65),(R (R Z4682 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),(R Z6618 u111 111),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,(R Z7287 u111 111),Z1803,Z1803⟩,(R u120 Z2898 120)⟩,⟨⟨(R u65 Z424 65),Z5003,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1163,Z6788,Z1163,Z1163⟩,⟨Z1982,(R Z7450 u111 111),Z1982,Z1982⟩,Z3351⟩,⟨⟨Z645,(R (R Z5549 u62 62) u106 106),Z645,Z645⟩,⟨Z1363,Z6924,Z1363,Z1363⟩,⟨(R Z2319 u61 61),Z7733,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4084 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z819 1),Z6172,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1607 32),(R Z7139 u104 104),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2725 53)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4781 u60 60) u78 78) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1065 117),Z6723,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),(R Z7329 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2931 121)⟩,⟨⟨Z517,Z5106,Z517,Z517⟩,⟨(R u32 Z1187 32),Z6831,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2086 57),Z7508,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3425⟩,⟨⟨Z663,(R Z5664 u106 106),Z663,Z663⟩,⟨Z1389,Z6988,Z1389,Z1389⟩,⟨Z2376,(R (R Z7784 u104 104) u111 111),Z2376,Z2376⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4392,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z913,Z6312,Z913,Z913⟩,⟨(R u32 Z1623 32),Z7180,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2748 117)⟩,⟨⟨Z327,(R (R Z4852 u48 48) u78 78),Z327,Z327⟩,⟨Z1105,Z6744,Z1105,Z1105⟩,⟨(R u117 Z1903 117),(R Z7364 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z548 4),(R Z5220 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6852,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2198,Z7601,Z2198,Z2198⟩,Z3472⟩,⟨⟨Z708,(R Z5725 u48 48),Z708,Z708⟩,⟨Z1475,(R Z7028 u111 111),Z1475,Z1475⟩,⟨(R u63 Z2421 63),(R Z7835 u104 104),(R u63 Z2421 63),(R u63 Z2421 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4546 u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z968,Z6534,Z968,Z968⟩,⟨Z1739,(R Z7232 u104 104),Z1739,Z1739⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z353 4),Z4907,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1126,Z6764,Z1126,Z1126⟩,⟨Z1948,Z7412,Z1948,Z1948⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z587 68),(R Z5429 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u90 Z1328 90),Z6884,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2241 u111 111),Z7663,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3538⟩,⟨⟨Z724,(R (R (R Z5814 u60 60) u62 62) u124 124),Z724,Z724⟩,⟨Z1508,Z7061,Z1508,Z1508⟩,Z2582,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,Z6034,Z758,Z758⟩,⟨(R u63 Z1569 63),(R Z7112 u104 104),(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2665⟩,⟨⟨Z228,(R (R (R Z4723 u60 60) u62 62) u124 124),Z228,Z228⟩,⟨(R u68 Z1015 68),(R Z6642 u111 111),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,Z7295,Z1814,Z1814⟩,(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z431 65),Z5021,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1169,(R Z6812 u104 104),Z1169,Z1169⟩,⟨Z2003,Z7457,Z2003,Z2003⟩,Z3357⟩,⟨⟨(R Z649 u78 78),(R (R Z5556 u60 60) u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1372,Z6937,Z1372,Z1372⟩,⟨Z2328,Z7737,Z2328,Z2328⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4136,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z851 65),Z6214,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1611 32),(R Z7149 u111 111),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2735 53)⟩,⟨⟨Z301,(R (R Z4803 u78 78) u106 106),Z301,Z301⟩,⟨Z1076,(R Z6728 u111 111),Z1076,Z1076⟩,⟨(R u68 Z1853 68),Z7338,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2935 121)⟩,⟨⟨Z526,(R (R Z5145 u60 60) u124 124),Z526,Z526⟩,⟨Z1211,Z6835,Z1211,Z1211⟩,⟨(R u121 Z2123 121),Z7527,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨Z667,(R Z5678 u62 62),Z667,Z667⟩,⟨Z1393,(R Z6998 u111 111),Z1393,Z1393⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7794 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4410 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z938,Z6336,Z938,Z938⟩,⟨Z1659,Z7190,Z1659,Z1659⟩,(R u117 Z2752 117)⟩,⟨⟨Z332,(R (R Z4863 u78 78) u106 106),Z332,Z332⟩,⟨Z1113,Z6750,Z1113,Z1113⟩,⟨(R u117 Z1911 117),Z7373,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2999⟩,⟨⟨(R u4 Z557 4),(R Z5256 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1276 121),(R Z6860 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2215,(R Z7619 u104 104),Z2215,Z2215⟩,Z3495⟩,⟨⟨Z712,(R (R Z5744 u60 60) u124 124),Z712,Z712⟩,⟨Z1481,Z7040,Z1481,Z1481⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3782⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z976 4),(R Z6558 u111 111),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z7245 u111 111),Z1761,Z1761⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z371 68),Z4926,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1134,Z6769,Z1134,Z1134⟩,⟨Z1959,Z7423,Z1959,Z1959⟩,(R Z3205 u128 128)⟩,⟨⟨Z599,(R (R Z5485 u60 60) u124 124),Z599,Z599⟩,⟨(R u90 Z1332 90),Z6893,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2264 u48 48),(R Z7674 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3547⟩,⟨⟨Z731,(R (R (R Z5835 u60 60) u62 62) u124 124),Z731,Z731⟩,⟨Z1535,(R Z7065 u111 111),Z1535,Z1535⟩,Z2602,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,Z6070,Z791,Z791⟩,⟨Z1590,Z7124,Z1590,Z1590⟩,(R u120 Z2693 120)⟩,⟨⟨Z249,(R Z4740 u78 78),Z249,Z249⟩,⟨(R u53 Z1032 53),(R Z6678 u111 111),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,Z7299,Z1818,Z1818⟩,(R u57 Z2920 57)⟩,⟨⟨Z462,(R (R Z5033 u60 60) u124 124),Z462,Z462⟩,⟨Z1176,Z6819,Z1176,Z1176⟩,⟨(R Z2026 u104 104),Z7470,(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3382⟩,⟨⟨Z655,(R Z5564 u62 62),Z655,Z655⟩,⟨Z1376,Z6955,Z1376,Z1376⟩,⟨(R Z2345 u111 111),(R Z7751 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4199,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z885 u26 26),Z6256,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z7160 u104 104) u111 111),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u117 Z2739 117)⟩,⟨⟨Z309,(R (R (R Z4823 u60 60) u78 78) u124 124),Z309,Z309⟩,⟨Z1090,Z6734,Z1090,Z1090⟩,⟨(R u68 Z1864 68),(R Z7347 u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2939 121)⟩,⟨⟨Z535,(R (R Z5162 u60 60) u124 124),Z535,Z535⟩,⟨(R u120 Z1221 120),(R Z6842 u104 104),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2131 u106 106),Z7568,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3455⟩,⟨⟨Z671,(R (R (R Z5705 u60 60) u62 62) u124 124),Z671,Z671⟩,⟨(R u90 Z1423 90),(R Z7006 u111 111),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2412,(R (R Z7805 u104 104) u111 111),Z2412,Z2412⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4491,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z950,Z6418,Z950,Z950⟩,⟨(R u65 Z1692 65),Z7194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1118,Z6754,Z1118,Z1118⟩,⟨Z1919,(R Z7384 u104 104),Z1919,Z1919⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5274 u60 60) u106 106) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u90 Z1315 90),(R Z6866 u111 111),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2224,Z7639,Z2224,Z2224⟩,Z3505⟩,⟨⟨Z716,(R (R (R Z5765 u60 60) u106 106) u124 124),Z716,Z716⟩,⟨Z1495,Z7049,Z1495,Z1495⟩,(R u57 (R u53 Z2524 53) 57),Z3801⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4596 u48 48),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z984 4),Z6585,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R Z7259 u104 104),Z1765,Z1765⟩,(R u53 Z2822 53)⟩,⟨⟨Z387,Z4968,Z387,Z387⟩,⟨Z1151,(R Z6776 u111 111),Z1151,Z1151⟩,⟨Z1970,Z7430,Z1970,Z1970⟩,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z615,(R (R (R Z5506 u60 60) u62 62) u124 124),Z615,Z615⟩,⟨(R u90 Z1338 90),Z6902,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2275,Z7693,Z2275,Z2275⟩,Z3585⟩,⟨⟨Z736,(R (R (R Z5860 u60 60) u62 62) u124 124),Z736,Z736⟩,⟨(R u32 Z1554 32),Z7072,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2611,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z745,Z5998,Z745,Z745⟩,⟨(R u32 Z1559 32),(R Z7079 u111 111),(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2645⟩,⟨⟨(R u65 Z208 65),(R (R Z4638 u60 60) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1002 68),(R Z6606 u104 104),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1797,(R Z7275 u111 111),Z1797,Z1797⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z418 65),(R Z4977 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1158,Z6784,Z1158,Z1158⟩,⟨Z1975,(R Z7441 u111 111),Z1975,Z1975⟩,Z3337⟩,⟨⟨Z640,(R Z5540 u62 62),Z640,Z640⟩,⟨Z1347,(R Z6914 u111 111),Z1347,Z1347⟩,⟨Z2308,(R Z7715 u111 111),Z2308,Z2308⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z6138,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7134 u111 111),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u120 Z2705 120)⟩,⟨⟨Z264,(R (R (R Z4765 u60 60) u78 78) u124 124),Z264,Z264⟩,⟨(R u117 Z1059 117),Z6716,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),(R Z7304 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2928 57)⟩,⟨⟨Z512,Z5093,Z512,Z512⟩,⟨Z1181,Z6825,Z1181,Z1181⟩,⟨(R (R Z2055 u48 48) u56 56),Z7492,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3415⟩,⟨⟨Z660,(R Z5656 u48 48),Z660,Z660⟩,⟨Z1386,(R Z6976 u104 104),Z1386,Z1386⟩,⟨Z2355,(R Z7776 u104 104),Z2355,Z2355⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4380,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u90 Z901 90),(R Z6284 u111 111),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u32 Z1620 32),Z7177,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u117 Z2744 117)⟩,⟨⟨Z321,(R (R Z4849 u78 78) u106 106),Z321,Z321⟩,⟨Z1101,Z6739,Z1101,Z1101⟩,⟨(R u53 Z1881 53),Z7357,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u121 Z2944 121)⟩,⟨⟨Z544,(R (R Z5184 u60 60) u124 124),Z544,Z544⟩,⟨(R u57 Z1253 57),Z6849,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z7593,Z2189,Z2189⟩,Z3469⟩,⟨⟨Z705,(R Z5718 u48 48),Z705,Z705⟩,⟨(R Z1471 u61 61),Z7018,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2417 63),(R Z7824 u111 111),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4530,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z964,Z6502,Z964,Z964⟩,⟨Z1706,(R Z7224 u111 111),Z1706,Z1706⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4887 u48 48) u62 62) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1123,Z6759,Z1123,Z1123⟩,⟨Z1939,Z7393,Z1939,Z1939⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z581 68),(R Z5305 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u90 Z1325 90),(R Z6875 u111 111),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2237 u111 111),(R Z7654 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3533⟩,⟨⟨Z721,(R (R Z5793 u60 60) u124 124),Z721,Z721⟩,⟨Z1500,Z7057,Z1500,Z1500⟩,Z2560,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3996 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z755 u111 111),Z6016,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1564,Z7098,Z1564,Z1564⟩,Z2659⟩,⟨⟨(R u65 Z218 65),(R Z4686 u62 62),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),Z6622,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R Z7290 u111 111),Z1805,Z1805⟩,(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z427 65),Z5004,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1164,Z6789,Z1164,Z1164⟩,⟨Z1984,Z7453,Z1984,Z1984⟩,Z3352⟩,⟨⟨(R Z646 u78 78),Z5551,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1367,Z6928,Z1367,Z1367⟩,⟨(R Z2320 u61 61),Z7734,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4091,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z840 65),Z6200,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),Z7141,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2728 53)⟩,⟨⟨(R Z279 u78 78),(R Z4799 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1067 117),(R Z6725 u104 104),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z7332,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2932 121)⟩,⟨⟨Z518,(R (R Z5112 u60 60) u124 124),Z518,Z518⟩,⟨(R u32 Z1190 32),Z6832,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2089 57),(R Z7509 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427⟩,⟨⟨Z664,(R (R (R Z5669 u60 60) u106 106) u124 124),Z664,Z664⟩,⟨Z1390,(R Z6989 u111 111),Z1390,Z1390⟩,⟨Z2377,Z7787,Z2377,Z2377⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4396 u48 48),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z917,Z6314,Z917,Z917⟩,⟨(R u64 (R u32 Z1624 32) 64),Z7184,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u117 Z2749 117)⟩,⟨⟨Z328,(R (R (R Z4856 u60 60) u78 78) u124 124),Z328,Z328⟩,⟨Z1107,(R Z6745 u111 111),Z1107,Z1107⟩,⟨(R u117 Z1905 117),Z7365,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z5232 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6853 u111 111),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,(R Z7602 u111 111),Z2207,Z2207⟩,Z3488⟩,⟨⟨Z709,(R (R Z5729 u60 60) u124 124),Z709,Z709⟩,⟨Z1476,(R Z7031 u111 111),Z1476,Z1476⟩,⟨Z2493,(R (R Z7837 u104 104) u111 111),Z2493,Z2493⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4554 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z969,Z6538,Z969,Z969⟩,⟨Z1744,Z7234,Z1744,Z1744⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z361 68),(R Z4911 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1127,Z6766,Z1127,Z1127⟩,⟨Z1949,Z7414,Z1949,Z1949⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z589 68),Z5473,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u90 Z1329 90),Z6885,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2242,(R Z7664 u111 111),Z2242,Z2242⟩,Z3540⟩,⟨⟨Z725,(R (R (R Z5820 u48 48) u60 60) u124 124),Z725,Z725⟩,⟨(R u32 Z1514 32),(R Z7062 u104 104),(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2585,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z759,Z6040,Z759,Z759⟩,⟨(R u63 Z1571 63),Z7114,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2666⟩,⟨⟨Z237,(R (R (R Z4724 u60 60) u62 62) u124 124),Z237,Z237⟩,⟨(R u68 Z1016 68),(R Z6654 u104 104),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,Z7296,Z1815,Z1815⟩,(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨Z436,(R Z5022 u48 48),Z436,Z436⟩,⟨Z1172,Z6813,Z1172,Z1172⟩,⟨Z2016,(R Z7458 u111 111),Z2016,Z2016⟩,Z3359⟩,⟨⟨(R Z650 u78 78),(R Z5557 u62 62),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1373,Z6938,Z1373,Z1373⟩,⟨Z2330,(R Z7738 u111 111),Z2330,Z2330⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4143,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,(R Z6222 u111 111),Z859,Z859⟩,⟨(R u32 Z1612 32),Z7154,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R (R u53 Z2736 53) u61 61)⟩,⟨⟨Z302,(R Z4805 u78 78),Z302,Z302⟩,⟨Z1077,Z6731,Z1077,Z1077⟩,⟨(R u68 Z1854 68),Z7339,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2936 121)⟩,⟨⟨Z529,(R Z5146 u62 62),Z529,Z529⟩,⟨(R u120 Z1212 120),(R Z6836 u111 111),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),(R Z7533 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3451⟩,⟨⟨Z668,(R (R Z5684 u60 60) u124 124),Z668,Z668⟩,⟨Z1394,Z7002,Z1394,Z1394⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7797 u104 104),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4416 u62 62),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z941,(R Z6338 u111 111),Z941,Z941⟩,⟨(R u1 Z1663 1),Z7191,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2759 53)⟩,⟨⟨Z333,(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),Z333,Z333⟩,⟨Z1114,Z6751,Z1114,Z1114⟩,⟨(R u117 Z1913 117),(R Z7374 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u4 Z560 4),Z5260,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1277 121),(R Z6863 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z7624 u111 111),Z2217,Z2217⟩,Z3498⟩,⟨⟨Z713,(R (R (R Z5750 u60 60) u62 62) u124 124),Z713,Z713⟩,⟨Z1484,Z7041,Z1484,Z1484⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3787⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4582 u62 62) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z978 4),Z6570,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),Z7253,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z372 68),Z4952,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1135,Z6770,Z1135,Z1135⟩,⟨Z1967,Z7424,Z1967,Z1967⟩,(R Z3206 u128 128)⟩,⟨⟨Z602,(R (R (R Z5491 u48 48) u60 60) u124 124),Z602,Z602⟩,⟨(R u90 Z1335 90),Z6897,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z7675 u104 104) u111 111),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3574⟩,⟨⟨Z732,(R (R (R Z5840 u48 48) u60 60) u124 124),Z732,Z732⟩,⟨(R u90 Z1544 90),Z7069,(R u90 Z1544 90),(R u90 Z1544 90)⟩,Z2607,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4042 u62 62) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z793,Z6082,Z793,Z793⟩,⟨Z1591,(R Z7125 u111 111),Z1591,Z1591⟩,Z2696⟩,⟨⟨Z250,(R Z4743 u78 78),Z250,Z250⟩,⟨(R u53 Z1038 53),(R Z6690 u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),Z7300,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z464 u26 26),(R Z5034 u62 62),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1177,Z6821,Z1177,Z1177⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7471 u111 111),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3385⟩,⟨⟨Z656,(R (R (R Z5569 u48 48) u60 60) u124 124),Z656,Z656⟩,⟨Z1379,Z6967,Z1379,Z1379⟩,⟨Z2346,(R Z7755 u104 104),Z2346,Z2346⟩,Z3679⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4242 u60 60) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z888 u26 26),Z6260,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z7163,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u117 Z2740 117)⟩,⟨⟨Z310,(R (R Z4824 u62 62) u78 78),Z310,Z310⟩,⟨Z1093,Z6735,Z1093,Z1093⟩,⟨Z1871,Z7348,Z1871,Z1871⟩,(R u121 Z2940 121)⟩,⟨⟨Z538,(R Z5163 u62 62),Z538,Z538⟩,⟨(R u120 Z1224 120),Z6843,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2149,Z7574,Z2149,Z2149⟩,Z3456⟩,⟨⟨Z672,(R Z5708 u106 106),Z672,Z672⟩,⟨(R (R Z1445 u96 96) u124 124),Z7009,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u63 Z2413 63),(R Z7806 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4502 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z952,Z6450,Z952,Z952⟩,⟨(R u65 Z1694 65),Z7198,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u4 Z340 4),(R (R Z4876 u48 48) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1119,Z6755,Z1119,Z1119⟩,⟨Z1924,(R (R Z7385 u104 104) u111 111),Z1924,Z1924⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z566 4),(R Z5283 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1316 90),(R Z6869 u104 104),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2225,(R Z7640 u111 111),Z2225,Z2225⟩,Z3527⟩,⟨⟨Z717,(R (R Z5766 u62 62) u106 106),Z717,Z717⟩,⟨Z1496,(R Z7050 u111 111),Z1496,Z1496⟩,(R u121 (R u117 Z2538 117) 121),Z3803⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4610 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z986 4),Z6588,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1773,Z7261,Z1773,Z1773⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u1 Z389 1),(R Z4969 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1153,Z6780,Z1153,Z1153⟩,⟨(R Z1971 u104 104),(R Z7431 u111 111),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z621,Z5521,Z621,Z621⟩,⟨(R u90 Z1339 90),Z6907,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7694 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3586⟩,⟨⟨Z737,(R (R (R Z5866 u60 60) u62 62) u124 124),Z737,Z737⟩,⟨(R u32 Z1555 32),Z7073,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2613,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z748,Z6002,Z748,Z748⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7087,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2647⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4662 u48 48) u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),Z6610,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z7279 u104 104),Z1799,Z1799⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z421 65),Z4991,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1160,Z6785,Z1160,Z1160⟩,⟨(R Z1976 u104 104),Z7444,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3339⟩,⟨⟨Z641,(R Z5542 u106 106),Z641,Z641⟩,⟨Z1349,Z6917,Z1349,Z1349⟩,⟨(R Z2316 u61 61),Z7723,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z6156,Z811,Z811⟩,⟨(R (R Z1603 u96 96) u127 127),Z7137,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2716 u124 124)⟩,⟨⟨Z270,(R (R Z4766 u62 62) u78 78),Z270,Z270⟩,⟨(R u117 Z1062 117),Z6721,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),Z7316,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z514,(R Z5100 u62 62),Z514,Z514⟩,⟨Z1182,(R Z6826 u111 111),Z1182,Z1182⟩,⟨(R (R Z2056 u48 48) u56 56),Z7497,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3422⟩,⟨⟨Z661,(R (R Z5660 u60 60) u124 124),Z661,Z661⟩,⟨Z1387,Z6978,Z1387,Z1387⟩,⟨Z2357,(R Z7779 u111 111),Z2357,Z2357⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4384 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z905 90),Z6302,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z7178,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u117 Z2745 117)⟩,⟨⟨Z322,(R Z4850 u78 78),Z322,Z322⟩,⟨Z1103,(R Z6742 u104 104),Z1103,Z1103⟩,⟨(R u53 Z1885 53),Z7358,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2945 121)⟩,⟨⟨Z545,(R (R (R Z5190 u60 60) u62 62) u124 124),Z545,Z545⟩,⟨(R u57 Z1254 57),(R Z6850 u104 104),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,(R Z7594 u111 111),Z2194,Z2194⟩,Z3470⟩,⟨⟨Z706,(R (R Z5722 u60 60) u124 124),Z706,Z706⟩,⟨(R Z1472 u61 61),(R Z7023 u104 104),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2418 63),(R Z7827 u111 111),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4542 u60 60) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z966,Z6520,Z966,Z966⟩,⟨Z1712,Z7228,Z1712,Z1712⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1124,Z6760,Z1124,Z1124⟩,⟨Z1942,Z7407,Z1942,Z1942⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5310 u60 60) u62 62) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u90 Z1326 90),Z6876,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2238 u111 111),Z7656,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3534⟩,⟨⟨Z722,(R Z5794 u62 62),Z722,Z722⟩,⟨(R u32 Z1502 32),Z7058,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2576,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z756 u111 111),(R Z6020 u111 111),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u63 Z1566 63),Z7103,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2660⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4721 u60 60) u62 62) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),(R Z6630 u104 104),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,Z7293,Z1808,Z1808⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5005 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1165,(R Z6790 u111 111),Z1165,Z1165⟩,⟨Z1986,Z7454,Z1986,Z1986⟩,Z3353⟩,⟨⟨(R Z647 u78 78),(R Z5552 u48 48),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1368,(R Z6929 u111 111),Z1368,Z1368⟩,⟨(R Z2321 u61 61),(R Z7735 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3625⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4092,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z843 65),Z6202,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1609 32),(R Z7142 u111 111),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2729 53)⟩,⟨⟨(R Z280 u78 78),(R Z4801 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1069 117),Z6726,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),Z7333,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2933 121)⟩,⟨⟨Z519,(R Z5113 u62 62),Z519,Z519⟩,⟨(R Z1205 u56 56),(R Z6833 u104 104),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2095 57),Z7518,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3428⟩,⟨⟨Z665,(R (R Z5670 u62 62) u106 106),Z665,Z665⟩,⟨Z1391,Z6992,Z1391,Z1391⟩,⟨Z2382,(R Z7788 u111 111),Z2382,Z2382⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4399,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z922,Z6316,Z922,Z922⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z7185 u111 111),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u117 Z2750 117)⟩,⟨⟨Z329,(R (R Z4857 u62 62) u78 78),Z329,Z329⟩,⟨Z1108,Z6748,Z1108,Z1108⟩,⟨(R u117 Z1907 117),Z7366,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u4 Z554 4),(R Z5233 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6857 u104 104),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z7608,Z2210,Z2210⟩,Z3489⟩,⟨⟨Z710,(R Z5730 u62 62),Z710,Z710⟩,⟨Z1478,Z7037,Z1478,Z1478⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3778⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4558 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z970,(R Z6546 u104 104),Z970,Z970⟩,⟨Z1750,(R Z7235 u111 111),Z1750,Z1750⟩,Z2806⟩,⟨⟨(R u68 Z365 68),(R (R Z4918 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1128,Z6767,Z1128,Z1128⟩,⟨Z1955,Z7419,Z1955,Z1955⟩,Z3203⟩,⟨⟨(R u68 Z590 68),(R (R Z5478 u60 60) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u90 Z1330 90),Z6886,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2244,(R Z7667 u104 104),Z2244,Z2244⟩,Z3543⟩,⟨⟨Z727,(R (R Z5825 u60 60) u124 124),Z727,Z727⟩,⟨(R u90 Z1531 90),Z7063,(R u90 Z1531 90),(R u90 Z1531 90)⟩,Z2598,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4027 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z761 32),Z6044,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u63 Z1572 63),(R Z7115 u111 111),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2669⟩,⟨⟨Z244,(R Z4736 u78 78),Z244,Z244⟩,⟨Z1023,(R (R Z6662 u104 104) u111 111),Z1023,Z1023⟩,⟨Z1816,Z7297,Z1816,Z1816⟩,(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z440,(R Z5027 u62 62),Z440,Z440⟩,⟨Z1174,Z6814,Z1174,Z1174⟩,⟨Z2022,Z7464,Z2022,Z2022⟩,Z3373⟩,⟨⟨Z653,(R Z5559 u48 48),Z653,Z653⟩,⟨Z1374,(R Z6940 u104 104),Z1374,Z1374⟩,⟨(R Z2342 u111 111),Z7739,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4178 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,(R Z6224 u111 111),Z864,Z864⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z7155 u111 111),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u117 Z2737 117)⟩,⟨⟨Z303,(R Z4814 u78 78),Z303,Z303⟩,⟨Z1082,Z6732,Z1082,Z1082⟩,⟨(R u68 Z1859 68),(R Z7340 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2937 121)⟩,⟨⟨Z531,(R Z5149 u106 106),Z531,Z531⟩,⟨(R u120 Z1215 120),Z6839,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2126 121),Z7535,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3452⟩,⟨⟨Z669,(R Z5685 u62 62),Z669,Z669⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z7003 u104 104),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7800 u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4470,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z947,(R Z6340 u111 111),Z947,Z947⟩,⟨Z1680,Z7192,Z1680,Z1680⟩,(R u53 Z2760 53)⟩,⟨⟨Z334,(R (R (R Z4866 u62 62) u78 78) u106 106),Z334,Z334⟩,⟨Z1116,Z6752,Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z7379,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u4 Z561 4),(R (R Z5265 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),Z6864,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z7633,Z2219,Z2219⟩,Z3501⟩,⟨⟨Z714,(R (R (R Z5758 u60 60) u106 106) u124 124),Z714,Z714⟩,⟨Z1485,Z7042,Z1485,Z1485⟩,(R u57 (R u53 Z2512 53) 57),Z3789⟩⟩,⟨⟨⟨Z175,Z4590,Z175,Z175⟩,⟨(R u4 Z980 4),(R Z6578 u104 104),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R Z7254 u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R u68 Z377 68),Z4957,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1137,Z6774,Z1137,Z1137⟩,⟨Z1968,Z7425,Z1968,Z1968⟩,(R Z3208 u128 128)⟩,⟨⟨Z603,(R (R Z5496 u60 60) u124 124),Z603,Z603⟩,⟨(R u90 Z1336 90),(R Z6898 u111 111),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7682 u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3575⟩,⟨⟨Z733,(R (R (R Z5844 u48 48) u60 60) u124 124),Z733,Z733⟩,⟨(R (R Z1550 u78 78) u96 96),Z7070,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2608,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z6090 u111 111),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1593,Z7128,Z1593,Z1593⟩,(R u120 Z2698 120)⟩,⟨⟨Z251,(R (R (R Z4748 u60 60) u78 78) u124 124),Z251,Z251⟩,⟨(R u117 Z1053 117),(R Z6692 u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),(R Z7301 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z466 u26 26),(R (R (R Z5039 u48 48) u60 60) u124 124),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1178,Z6822,Z1178,Z1178⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7475 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3386⟩,⟨⟨Z657,(R (R Z5574 u60 60) u124 124),Z657,Z657⟩,⟨Z1381,Z6972,Z1381,Z1381⟩,⟨(R Z2347 u111 111),(R Z7763 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4315,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z890 u26 26),Z6262,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u32 Z1617 32),(R Z7167 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2741 117)⟩,⟨⟨Z315,(R (R Z4839 u78 78) u106 106),Z315,Z315⟩,⟨Z1095,Z6736,Z1095,Z1095⟩,⟨(R u53 Z1874 53),Z7349,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2941 121)⟩,⟨⟨Z540,(R (R Z5169 u60 60) u124 124),Z540,Z540⟩,⟨(R Z1229 u96 96),Z6844,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2151,(R Z7575 u111 111),Z2151,Z2151⟩,Z3458⟩,⟨⟨Z675,(R Z5709 u106 106),Z675,Z675⟩,⟨Z1450,(R Z7010 u104 104),Z1450,Z1450⟩,⟨Z2414,Z7810,Z2414,Z2414⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4514 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z954,Z6462,Z954,Z954⟩,⟨(R u65 Z1698 65),(R Z7199 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1120,Z6756,Z1120,Z1120⟩,⟨Z1928,Z7388,Z1928,Z1928⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z5289 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u90 Z1317 90),(R Z6870 u104 104),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z7643,Z2230,Z2230⟩,Z3528⟩,⟨⟨Z718,(R (R (R (R Z5771 u48 48) u60 60) u106 106) u124 124),Z718,Z718⟩,⟨Z1497,Z7053,Z1497,Z1497⟩,(R u121 (R u117 Z2544 117) 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4612 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z987 4),(R Z6590 u111 111),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R Z7262 u111 111),Z1782,Z1782⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u1 Z392 1),Z4971,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1155,Z6781,Z1155,Z1155⟩,⟨(R Z1972 u104 104),Z7434,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3317⟩,⟨⟨Z637,Z5523,Z637,Z637⟩,⟨(R u90 Z1340 90),Z6908,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7699 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3589⟩,⟨⟨Z739,Z5990,Z739,Z739⟩,⟨(R u32 Z1556 32),(R Z7076 u104 104),(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2623,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25297 ok25297)
