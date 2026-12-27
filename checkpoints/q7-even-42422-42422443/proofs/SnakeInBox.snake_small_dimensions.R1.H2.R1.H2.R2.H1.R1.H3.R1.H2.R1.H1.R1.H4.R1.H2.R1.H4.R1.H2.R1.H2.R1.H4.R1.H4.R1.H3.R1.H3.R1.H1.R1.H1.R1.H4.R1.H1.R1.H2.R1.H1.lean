import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s17188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486466157483194499150) (lf 90117) (lf 90117)) (lf 7046766629) (lf 1108004270019068054) (lf 3309929)) (node (node (lf 13624369291) (lf 140752723214348) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 8855486620552901755048) (lf 837764092583575580)) (node (node (lf 83572884127876) (lf 1044959918857977888) (lf 83572884127876) (lf 83572884127876)) (lf 4228309023) (lf 2007251) (lf 98966650126366)) (node (node (lf 18144022421519) (lf 7969822183543728963604) (lf 18144022421519) (lf 18144022421519)) (lf 14564270279) (lf 3293449) (lf 112162266251316))) (node (node (node (lf 1597587) (lf 126451891093588) (lf 1597587) (lf 1597587)) (lf 3959808043) (lf 14832722075) (lf 3187075)) (node (node (lf 81604190059559036492267526) (lf 1022399588717477908) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1098979476296319140) (lf 7584194661) (lf 1135006070465789980)) (node (node (lf 1677910037) (lf 1022431475763118118) (lf 1677910037) (lf 1677910037)) (lf 516145) (lf 2023543) (lf 9371981904228622581790)) (node (node (lf 105014166282391) (lf 8560226086891635212320) (lf 105014166282391) (lf 105014166282391)) (lf 1663115) (lf 3326231) (lf 1026919679140855860))) (node (node (node (lf 1368199) (lf 138553766936676) (lf 1368199) (lf 1368199)) (lf 1062946280693858444) (lf 827491) (lf 1105948)) (node (node (lf 5435957263) (lf 1022408384944848918) (lf 5435957263) (lf 5435957263)) (lf 12416614568) (lf 7584211047) (lf 113257751363612)) (node (node (lf 14563877013) (lf 1022431476971077688) (lf 14563877013) (lf 14563877013)) (lf 97926090784102505085681668) (lf 1024123) (lf 138550008840236)) (node (node (lf 2617548835) (lf 1153042463234687032) (lf 2617548835) (lf 2617548835)) (lf 114912858267791) (lf 3309873) (lf 16912449590))) (node (node (node (lf 1253521) (lf 1022395190134030348) (lf 1253521) (lf 1253521)) (lf 8781505959233624260750) (lf 9076870068535266394310) (lf 16107217008)) (node (node (lf 14027202705) (lf 1022424877887946778) (lf 14027202705) (lf 14027202705)) (lf 1024059) (lf 16040714415) (lf 1035953265466703900)) (node (node (lf 2214830107) (lf 1022431477910601798) (lf 2214830107) (lf 2214830107)) (lf 8486430125394151096454) (lf 140754603065534) (lf 918829989548884014)) (node (lf 1368103) (lf 14430134467) (lf 3490125) (lf 125356808634426)))) (node (node (node (node (lf 286731) (lf 14362001492) (lf 286731) (lf 286731)) (lf 11342766245) (lf 1777753) (lf 3441009)) (node (node (lf 80999653353768227677749252) (lf 1022407284896333838) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12550840499) (lf 909421) (lf 927837185984806940)) (node (node (lf 47832447049751) (lf 1022418281489170468) (lf 47832447049751) (lf 47832447049751)) (lf 8523341855) (lf 2023603) (lf 102265185058846)) (node (node (lf 52229017165839) (lf 7969822184643240591382) (lf 52229017165839) (lf 52229017165839)) (lf 15638012101) (lf 3260685) (lf 1026919677798547508))) (node (node (node (lf 303109) (lf 125358687682646) (lf 303109) (lf 303109)) (lf 12550758563) (lf 14094516378) (lf 3416479)) (node (node (lf 96217938911371) (lf 1022408384810631188) (lf 96217938911371) (lf 96217938911371)) (lf 1098979476296204436) (lf 7315693645) (lf 139646432886812)) (node (node (lf 2214797333) (lf 1022418282294476848) (lf 2214797333) (lf 2214797333)) (lf 466993) (lf 8121147447) (lf 98967589650476)) (node (node (lf 105014032031887) (lf 1153040262600785952) (lf 105014032031887) (lf 105014032031887)) (lf 100344827939107644646129676) (lf 3244321) (lf 9372080995515052818484))) (node (node (node (lf 335889) (lf 16107110512) (lf 335889) (lf 335889)) (lf 34637770711055) (lf 1859779) (lf 837765197128482862)) (node (node (lf 3288604689) (lf 1022424877619511318) (lf 3288604689) (lf 3288604689)) (lf 1531963) (lf 8523735143) (lf 126450682986524)) (node (node (lf 1269787) (lf 1044959920468590648) (lf 1269787) (lf 1269787)) (lf 1026930679425286276) (lf 14020088513050675347548) (lf 8855473077860397006892)) (node (lf 88253503491431971867082756) (lf 1071970524325265550) (lf 3178809) (lf 1135032458745249846))) (node (node (node (lf 1646745) (lf 1022405085738827788) (lf 1646745) (lf 1646745)) (lf 3288702993) (lf 1908841) (lf 16912523388)) (node (node (lf 1812127763) (lf 1044959918455324698) (lf 1812127763) (lf 1812127763)) (lf 434205) (lf 141303419363505) (lf 1080990361923141660)) (node (node (lf 1946378253) (lf 140752723689542) (lf 1946378253) (lf 1946378253)) (lf 4899528773) (lf 17249059068) (lf 11677925422)) (node (lf 88859811120682653817520134) (lf 51133264076821) (lf 3178841) (lf 138550948364346)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11879653541) (lf 12691760790363645214744) (lf 3391859)) (node (node (lf 112711552835723) (lf 1022421578547707918) (lf 112711552835723) (lf 112711552835723)) (lf 12550824083) (lf 1941707) (lf 98959670804508)) (node (node (lf 84023517546408279848181766) (lf 1022435873675477028) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 140200551866543) (lf 1108019663920054450) (lf 10603888670)) (node (node (lf 52231030431767) (lf 7010510433512864399392) (lf 52231030431767) (lf 52231030431767)) (lf 1663051) (lf 3260687) (lf 125356405981236))) (node (node (node (lf 1351813) (lf 8486529212276024311894) (lf 1351813) (lf 1351813)) (lf 26941055082509) (lf 68725718556701) (lf 3408255)) (node (node (lf 7600770206283894702214) (lf 1022425976996937748) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 93696104730989123407855654) (lf 16175177933) (lf 1026932871938015260)) (node (node (lf 5972959257) (lf 1022431476434206768) (lf 5972959257) (lf 5972959257)) (lf 1441185969377509408) (lf 7986798647) (lf 102266124582956)) (node (node (lf 2214846493) (lf 7010591507102250238000) (lf 2214846493) (lf 2214846493)) (lf 121509793800333) (lf 3227941) (lf 13690830902))) (node (node (node (lf 79791760605869320014184452) (lf 139654889193596) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 105015240155279) (lf 107598678076773038304280612) (lf 1026919677798285319)) (node (node (lf 10805715087) (lf 124804636852246) (lf 10805715087) (lf 10805715087)) (lf 104466155454634) (lf 16175194343) (lf 14362001436)) (node (node (lf 102815008776331) (lf 1044959920871243838) (lf 102815008776331) (lf 102815008776331)) (lf 56630687899719) (lf 2089087) (lf 810743598491795502)) (node (lf 99517413499043) (lf 132505178595533) (lf 3195205) (lf 1144040757645852726))) (node (node (node (lf 1006739467) (lf 1022418279878557708) (lf 1006739467) (lf 1006739467)) (lf 132503030849709) (lf 62129454243913) (lf 1135033558995271782)) (node (node (lf 14161240211) (lf 1022418281220735008) (lf 14161240211) (lf 14161240211)) (lf 1024029) (lf 141303419117745) (lf 1144046255204073500)) (node (node (lf 2214830093) (lf 124809066037336) (lf 2214830093) (lf 2214830093)) (lf 5436416069) (lf 3195139) (lf 98961684086836)) (node (lf 1035920284480454790) (lf 1761367) (lf 3514795) (lf 13690896460)))) (node (node (node (node (lf 1597575) (lf 17046683732) (lf 1597575) (lf 1597575)) (lf 15637815465) (lf 14564376728) (lf 3424633)) (node (node (lf 1171471) (lf 1022435872199081998) (lf 1171471) (lf 1171471)) (lf 31339638464533) (lf 1859787) (lf 1026919677798285340)) (node (node (lf 7895918115861830975622) (lf 1022418281623388198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139650796044462) (lf 7852564565) (lf 138549069316126)) (node (node (lf 88521357615255) (lf 8117396142730743578656) (lf 88521357615255) (lf 88521357615255)) (lf 13893198019) (lf 3162391) (lf 138550545711156))) (node (node (node (lf 319495) (lf 1035945570093285462) (lf 319495) (lf 319495)) (lf 1062946280693907620) (lf 69825364418639) (lf 3539327)) (node (node (lf 1187857) (lf 1044959918052671508) (lf 1187857) (lf 1187857)) (lf 8120639543) (lf 16980484301) (lf 13825064988)) (node (node (lf 12416393367) (lf 140752723509296) (lf 12416393367) (lf 12416393367)) (lf 14161633475) (lf 66527500640313) (lf 125355869110316)) (node (node (lf 10805821592) (lf 1153049059767681072) (lf 10805821592) (lf 10805821592)) (lf 52232238784583) (lf 3211559) (lf 14362001462))) (node (node (node (lf 1646727) (lf 1144039658134372452) (lf 1646727) (lf 1646727)) (lf 8781505959783715651750) (lf 9003074083391570215076) (lf 1106004)) (node (node (lf 11879456909) (lf 1022407285701640218) (lf 11879456909) (lf 11879456909)) (lf 855786745484361882) (lf 17114718439) (lf 16107044892)) (node (node (lf 12550627467) (lf 1022438074846249028) (lf 12550627467) (lf 12550627467)) (lf 98531217821732469624815622) (lf 141304358953151) (lf 1144009971319881774)) (node (lf 6641602578041397330052) (lf 1080978823360086160) (lf 3260743) (lf 112162668904506))) (node (node (node (lf 10403029131) (lf 1022431474018287628) (lf 10403029131) (lf 10403029131)) (lf 1080961229026328744) (lf 108807751456828358694338600) (lf 810734797835190300)) (node (node (lf 83417800140907063963435012) (lf 1022431475360464928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228341807) (lf 9445818464107209818288) (lf 7600842271570151194654)) (node (node (lf 18144022454295) (lf 17181728862) (lf 18144022454295) (lf 18144022454295)) (lf 7047094345) (lf 3178761) (lf 1135006070465806388)) (node (lf 3288670247) (lf 52232641372183) (lf 3457381) (lf 1035940072535146572))))) (node (node (node (node (node (lf 90119) (lf 963883578008715342) (lf 90119) (lf 90119)) (lf 3825606697) (lf 9076770979996205891734) (lf 3457387)) (node (node (lf 7453250302387237781643) (lf 1022399588314824718) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3691421747) (lf 1049465172316979368) (lf 11543085084)) (node (node (lf 810731505810817156) (lf 140752723378208) (lf 810731505810817156) (lf 810731505810817156)) (lf 8523341879) (lf 2007219) (lf 10603642910)) (node (node (lf 34636831121431) (lf 1153022669609173012) (lf 34636831121431) (lf 34636831121431)) (lf 15638012103) (lf 3326217) (lf 113261777895476))) (node (node (node (lf 7158066364012550996100) (lf 1144040757645852756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11745468587) (lf 14765670602) (lf 3219847)) (node (node (lf 81605370651179753903570950) (lf 1022401787740766228) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1098979476296319124) (lf 8389533805) (lf 1144013269854748700)) (node (node (lf 2214797335) (lf 1022435873809694758) (lf 2214797335) (lf 2214797335)) (lf 516129) (lf 8523817079) (lf 9372080983420424912926)) (node (node (lf 105014166282383) (lf 1153035864554209312) (lf 105014166282383) (lf 105014166282383)) (lf 1679437) (lf 3162395) (lf 8855473082258443518004))) (node (node (node (lf 1630343) (lf 131956831289446) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 843875) (lf 139647037456412)) (node (node (lf 2214731789) (lf 1022413882503069718) (lf 2214731789) (lf 2214731789)) (lf 12416614552) (lf 8523751535) (lf 117653516222492)) (node (node (lf 12416458905) (lf 972878681226281016) (lf 12416458905) (lf 12416458905)) (lf 97926681079912863791333380) (lf 1040507) (lf 139649520484396)) (node (node (lf 11208532131) (lf 140749837156408) (lf 11208532131) (lf 11208532131)) (lf 1071971074416656582) (lf 3408183) (lf 17046683702))) (node (node (node (lf 1384593) (lf 1022398488668962828) (lf 1384593) (lf 1384593)) (lf 1450033) (lf 9076870068535266394278) (lf 16107233392)) (node (node (lf 1204243) (lf 1022425977399590938) (lf 1204243) (lf 1204243)) (lf 3959791645) (lf 1974385) (lf 1080989262411497500)) (node (node (lf 15944730714125) (lf 1022435875957178438) (lf 15944730714125) (lf 15944730714125)) (lf 8486466154191170060422) (lf 140204243271870) (lf 7896134300734210031662)) (node (lf 56628540203047) (lf 14430134419) (lf 3244369) (lf 126456320278586)))) (node (node (node (node (lf 548875) (lf 1026938369496236116) (lf 548875) (lf 548875)) (lf 11879653543) (lf 66526426882133) (lf 3457393)) (node (node (lf 81000833945388945089052676) (lf 1022408384407977998) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12148170915) (lf 109412288176133264657432618) (lf 11677319196)) (node (node (lf 84022336846697872777953286) (lf 1022424878559035428) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705591) (lf 1859795) (lf 9297996769550045495326)) (node (node (lf 17044242358287) (lf 8117540252421261557782) (lf 17044242358287) (lf 17044242358287)) (lf 14564335817) (lf 3162383) (lf 98964100251700))) (node (node (node (lf 565253) (lf 126458199326806) (lf 565253) (lf 565253)) (lf 12550758539) (lf 1810525) (lf 3441021)) (node (node (lf 113810124955787) (lf 1022413882368851988) (lf 113810124955787) (lf 113810124955787)) (lf 34638441930791) (lf 8389501005) (lf 12482723868)) (node (node (lf 3825410069) (lf 1022421580829409328) (lf 3825410069) (lf 3825410069)) (lf 466977) (lf 8523800679) (lf 9371756731943835041836)) (node (node (lf 105014031999119) (lf 1153042461624074272) (lf 105014031999119) (lf 105014031999119)) (lf 121510062301381) (lf 3277089) (lf 963872580610506806))) (node (node (node (lf 598033) (lf 138554572243056) (lf 598033) (lf 598033)) (lf 91277957943850287122169894) (lf 1859747) (lf 1144009971790233646)) (node (node (lf 5436088337) (lf 1022425977131155478) (lf 5436088337) (lf 5436088337)) (lf 4228341787) (lf 7449927727) (lf 131948912214044)) (node (node (lf 10404098780955983101962) (lf 140752723574840) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1026932878448541828) (lf 140754468897004) (lf 9371981911925203976236)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 3277113) (lf 1144039658134208566))) (node (node (node (lf 1646761) (lf 1022407284762116108) (lf 1646761) (lf 1646761)) (lf 7583703085) (lf 62129454243941) (lf 16912539772)) (node (node (lf 10134659219) (lf 1022407286104293408) (lf 10134659219) (lf 10134659219)) (lf 1024053) (lf 141303419314385) (lf 126451891093532)) (node (node (lf 18143888187405) (lf 1022435876628267088) (lf 18143888187405) (lf 18143888187405)) (lf 5436416071) (lf 141304291885296) (lf 138550143057966)) (node (lf 88859811120685952419553286) (lf 48933972254741) (lf 3277145) (lf 139650460008506)))) (node (node (node (node (lf 1204357) (lf 15435874388) (lf 1204357) (lf 1204357)) (lf 12416524453) (lf 12691900403601495359512) (lf 3252619)) (node (node (lf 774698310208405636) (lf 1022424877082640398) (lf 774698310208405636) (lf 774698310208405636)) (lf 1482805) (lf 1941675) (lf 837768490630152220)) (node (node (lf 118207768879251) (lf 1044959919126413348) (lf 118207768879251) (lf 118207768879251)) (lf 140200551866527) (lf 8121131109) (lf 117658348077086)) (node (node (lf 52231030431759) (lf 6789194540624220913696) (lf 52231030431759) (lf 52231030431759)) (lf 5302231115) (lf 3178773) (lf 126455917625396))) (node (node (node (lf 1613957) (lf 8855464093750886432854) (lf 1613957) (lf 1613957)) (lf 3020201997) (lf 68725718491165) (lf 3441023)) (node (node (lf 7600842263877932630150) (lf 1022431474555158548) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1515577) (lf 16175177901) (lf 1035940071326973980)) (node (node (lf 5973155865) (lf 1022435874480783408) (lf 5973155865) (lf 5973155865)) (lf 4765294659) (lf 17114783975) (lf 9371783753541599313964)) (node (node (lf 10625473221738958618640) (lf 1153022671488221232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8707800064226900869260) (lf 3260709) (lf 688182))) (node (node (node (lf 1187975) (lf 1035953266674679908) (lf 1187975) (lf 1187975)) (lf 131404458762415) (lf 107598678076771388835266596) (lf 139646903238710)) (node (node (lf 11879456911) (lf 1044959918186889238) (lf 11879456911) (lf 11879456911)) (lf 104466155454618) (lf 17114734831) (lf 1035945568885194780)) (node (node (lf 10671579275) (lf 1022425980218163268) (lf 10671579275) (lf 10671579275)) (lf 56630687948871) (lf 14093884496544902529086) (lf 837765192095285294)) (node (lf 125905692565667) (lf 1080978823360118984) (lf 3293509) (lf 1144046255204073526))) (node (node (node (lf 1812045835) (lf 1022421578413490188) (lf 1812045835) (lf 1812045835)) (lf 132503030833321) (lf 66528037642341) (lf 1144040758115811430)) (node (node (lf 7748434236364146507923) (lf 1022421579755667488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389042221) (lf 9445818464107210014928) (lf 139646433427484)) (node (node (lf 1946329101) (lf 1044959922616074328) (lf 1946329101) (lf 1946329101)) (lf 5973286981) (lf 3326211) (lf 12080037940)) (node (lf 1035923583015338118) (lf 52232775721031) (lf 3375461) (lf 117661435084876)))) (node (node (node (node (lf 1204363) (lf 1035953265466703956) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 119311374549144) (lf 3449251)) (node (node (lf 25840603766799) (lf 124804099981326) (lf 25840603766799) (lf 25840603766799)) (lf 3557072917) (lf 1859755) (lf 1035926877187244060)) (node (node (lf 963857191877664902) (lf 1022421580158320678) (lf 963857191877664902) (lf 963857191877664902)) (lf 139650796044446) (lf 16980549861) (lf 139648580960286)) (node (node (lf 88521357615247) (lf 1153022670414479392) (lf 88521357615247) (lf 88521357615247)) (lf 1695947) (lf 3211543) (lf 139650057355316))) (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 69825364418591) (lf 98959536390151)) (node (node (lf 1140973581) (lf 140752723279892) (lf 1140973581) (lf 1140973581)) (lf 8120639541) (lf 16980484269) (lf 1026933971449659420)) (node (node (lf 14563877015) (lf 1022421581366280248) (lf 14563877015) (lf 14563877015)) (lf 1613893) (lf 13872496543863466164312) (lf 126455380754476)) (node (node (lf 10805821584) (lf 7969849224932702535736) (lf 10805821584) (lf 10805821584)) (lf 44535523106831) (lf 3227943) (lf 1035945568885194806))) (node (node (node (lf 1187973) (lf 9372026979807314968678) (lf 1187973) (lf 1187973)) (lf 8781442908838841073806) (lf 57731273252903) (lf 14362402902)) (node (node (lf 14026940557) (lf 1022408385213284378) (lf 14026940557) (lf 14026940557)) (lf 483381) (lf 16040911023) (lf 983068)) (node (node (lf 837756402512576650) (lf 124807723860036) (lf 837756402512576650) (lf 837756402512576650)) (lf 98531217821735768226848774) (lf 141304358887615) (lf 102266258800686)) (node (lf 8412490009117514285188) (lf 1080978823225868432) (lf 3293511) (lf 113262180548666))) (node (node (node (lf 11476770955) (lf 1022435872064864268) (lf 11476770955) (lf 11476770955)) (lf 1080961229026328720) (lf 132506789404901) (lf 837756396002066460)) (node (node (lf 83418980732527781374738436) (lf 1022435873407041568) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228341791) (lf 111830139851395718072385586) (lf 95668115193886)) (node (node (lf 18144022454287) (lf 140753059471464) (lf 18144022454287) (lf 18144022454287)) (lf 7047159881) (lf 3211529) (lf 1144013269854765108)) (node (lf 3825541159) (lf 119311441649815) (lf 3506533) (lf 963883575726997582))))) (node (node (node (node (node (lf 155655) (lf 13825409102) (lf 155655) (lf 155655)) (lf 7046832169) (lf 1108004270018969750) (lf 3285391)) (node (node (lf 1155085) (lf 1022401787338113038) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 1080992019110232232) (lf 1144008871808172060)) (node (node (lf 98966046916740) (lf 1022408385884373028) (lf 98966046916740) (lf 98966046916740)) (lf 4228243487) (lf 2023651) (lf 1026907583170396190)) (node (node (lf 52229017165847) (lf 7969714098252183502870) (lf 52229017165847) (lf 52229017165847)) (lf 14027399365) (lf 3195149) (lf 963869282075836468))) (node (node (node (lf 106501) (lf 131949449314388) (lf 106501) (lf 106501)) (lf 12550774955) (lf 14765605018) (lf 3375485)) (node (node (lf 81605370723245044590043142) (lf 1022405086275698708) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 9002839869819446395028) (lf 7584194637) (lf 102258474139676)) (node (node (lf 3825410071) (lf 1044959919260631078) (lf 3825410071) (lf 3825410071)) (lf 4228325425) (lf 8121147495) (lf 95669054717996)) (node (node (lf 87421577519247) (lf 8117540257918819696672) (lf 87421577519247) (lf 87421577519247)) (lf 44535388872717) (lf 3490079) (lf 1035926878395613236))) (node (node (node (lf 139271) (lf 15436021862) (lf 139271) (lf 139271)) (lf 34637904994343) (lf 1876195) (lf 11543830572)) (node (node (lf 3288473613) (lf 1022418280549646358) (lf 3288473613) (lf 3288473613)) (lf 12416516248) (lf 7584211023) (lf 688156)) (node (node (lf 14563942553) (lf 1022435875017654328) (lf 14563942553) (lf 14563942553)) (lf 918844288368394372) (lf 1007675) (lf 8855464070661142249516)) (node (node (lf 1351717) (lf 1153040264614051902) (lf 1351717) (lf 1351717)) (lf 8781587041621250719886) (lf 3424567) (lf 1035953265466703926))) (node (node (node (lf 1646737) (lf 1022399588180606988) (lf 1646737) (lf 1646737)) (lf 3288719405) (lf 9076843046387410583718) (lf 1089656)) (node (node (lf 1543675923) (lf 1022431474957811738) (lf 1543675923) (lf 1543675923)) (lf 8389091357) (lf 62129454063665) (lf 125352379449372)) (node (node (lf 1946378261) (lf 124807858077766) (lf 1946378261) (lf 1946378261)) (lf 8486466157489704943750) (lf 141304359002353) (lf 113261375242286)) (node (lf 88858040197222780681601030) (lf 1728707) (lf 3342673) (lf 131953878499386)))) (node (node (node (node (lf 286739) (lf 1035945568885194836) (lf 286739) (lf 286739)) (lf 12416524455) (lf 66526426865737) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 1022413881966198798) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12148170899) (lf 1958125) (lf 1080959575597105180)) (node (node (lf 84023517438318590189256710) (lf 1022425978070679588) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216672799) (lf 1859763) (lf 112160789856286)) (node (node (lf 52228882915351) (lf 1153040261929697302) (lf 52228882915351) (lf 52228882915351)) (lf 15638077641) (lf 3211535) (lf 1144013269855010868))) (node (node (node (lf 1155205) (lf 131955757547606) (lf 1155205) (lf 1155205)) (lf 1417261) (lf 68725718556749) (lf 3359103)) (node (node (lf 113811198828687) (lf 1022418280415428628) (lf 113811198828687) (lf 113811198828687)) (lf 31339772698647) (lf 7315497005) (lf 1144016568389681180)) (node (node (lf 5972893717) (lf 1022424879364341808) (lf 5972893717) (lf 5972893717)) (lf 401441) (lf 8523800631) (lf 11543167020)) (node (node (lf 720663361889681550) (lf 1153049058693939232) (lf 720663361889681550) (lf 720663361889681550)) (lf 114912724033677) (lf 3178789) (lf 12482723894))) (node (node (node (lf 335897) (lf 16912449656) (lf 335897) (lf 335897)) (lf 105015240155303) (lf 57731139018789) (lf 1144009971924451374)) (node (node (lf 5436219409) (lf 1022431474689376278) (lf 5436219409) (lf 5436219409)) (lf 105015911276699) (lf 8523735119) (lf 138546787287068)) (node (node (lf 102815008776339) (lf 1022424880303865918) (lf 102815008776339) (lf 102815008776339)) (lf 1026932878649892996) (lf 140754468896988) (lf 1144008871808794668)) (node (lf 88255274414891845003001860) (lf 12396576851988690042896) (lf 3350935) (lf 1080990361923141686))) (node (node (node (lf 7379454317793767374980) (lf 1022408384273760268) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 91882494582086001678942224) (lf 66527500755045) (lf 1035953267547095140)) (node (node (lf 10403094675) (lf 1022408385615937568) (lf 10403094675) (lf 10403094675)) (lf 368669) (lf 141303419314353) (lf 1144040757645852700)) (node (node (lf 2214830101) (lf 124808529166416) (lf 2214830101) (lf 2214830101)) (lf 5973286983) (lf 17249059056) (lf 1144009971320422446)) (node (lf 783718705347707014) (lf 51132995510293) (lf 3277151) (lf 9371972912422530613306)))) (node (node (node (node (lf 1204359) (lf 983124) (lf 1204359) (lf 1204359)) (lf 15637749925) (lf 12691900403601361141784) (lf 3375481)) (node (node (lf 918813498284261508) (lf 1022425976594284558) (lf 918813498284261508) (lf 918813498284261508)) (lf 3825639461) (lf 1958115) (lf 98961684070428)) (node (node (lf 118208171532435) (lf 140752723410980) (lf 118208171532435) (lf 118208171532435)) (lf 140200551768223) (lf 8121131093) (lf 131951999451166)) (node (node (lf 86441664369572614550798358) (lf 7010591498306157215776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 13893214411) (lf 3195157) (lf 131953475846196))) (node (node (node (lf 122887) (lf 1026938370838528086) (lf 122887) (lf 122887)) (lf 97318390243469) (lf 16980353229) (lf 3473791)) (node (node (lf 7600842271574581174406) (lf 1022435872601735188) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 3825655861) (lf 16980484325) (lf 112158239719452)) (node (node (lf 10268893333) (lf 1022438073504071728) (lf 10268893333) (lf 10268893333)) (lf 13356277955) (lf 17114783959) (lf 11543412780)) (node (node (lf 88521290481808) (lf 7969849220534656024624) (lf 88521290481808) (lf 88521290481808)) (lf 8707854109071898132620) (lf 3309861) (lf 125351037141046))) (node (node (node (lf 1253511) (lf 9371981942711529554020) (lf 1253511) (lf 1253511)) (lf 105015105872015) (lf 9003074085041039229124) (lf 139647037456438)) (node (node (lf 14026940559) (lf 140752723296278) (lf 14026940559) (lf 14026940559)) (lf 104466155389082) (lf 16175194319) (lf 15301640220)) (node (node (lf 12550660251) (lf 1022431477776384068) (lf 12550660251) (lf 12550660251)) (lf 98530627489893313900199942) (lf 14093884496544902398014) (lf 11677384750)) (node (lf 99517413531813) (lf 941365585509941392) (lf 3162439) (lf 139646433427510))) (node (node (node (lf 1812062219) (lf 1022424876948422668) (lf 1812062219) (lf 1812062219)) (lf 132503030833297) (lf 62129454227529) (lf 1144040758250029158)) (node (node (lf 1220629) (lf 1022424878290599968) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 9445818464107210014896) (lf 1144052852273938460)) (node (node (lf 6241361941) (lf 140751984681048) (lf 6241361941) (lf 6241361941)) (lf 7047028805) (lf 3416479) (lf 1026919677798301748)) (node (lf 1384489) (lf 52232775720983) (lf 3391845) (lf 13691191372)))) (node (node (node (node (lf 1597579) (lf 125352379449428) (lf 1597579) (lf 1597579)) (lf 1400875) (lf 14564262040) (lf 3473785)) (node (node (lf 43433863553039) (lf 1044959917650018318) (lf 43433863553039) (lf 43433863553039)) (lf 101716973625493) (lf 1663147) (lf 1080962874132037660)) (node (node (lf 963857191810515078) (lf 1022424878693253158) (lf 963857191810515078) (lf 963857191810515078)) (lf 139650795946142) (lf 16980549813) (lf 8486529181489698734110)) (node (node (lf 105014166282395) (lf 7231979448788838760480) (lf 105014166282395) (lf 105014166282395)) (lf 13893197963) (lf 3227927) (lf 8486529193584326639668))) (node (node (node (lf 1171591) (lf 131956697071716) (lf 1171591) (lf 1171591)) (lf 1062946280693907596) (lf 69825364353055) (lf 102263507337244)) (node (node (lf 2214731791) (lf 1022405086409916438) (lf 2214731791) (lf 2214731791)) (lf 94300641405253634983526424) (lf 15906480301) (lf 1035941170838618140)) (node (node (lf 10805780629) (lf 1022424879901212728) (lf 10805780629) (lf 10805780629)) (lf 55531042021443) (lf 13872496543863466164280) (lf 131952938975276)) (node (node (lf 88521290481808) (lf 8117540271112959230008) (lf 88521290481808) (lf 88521290481808)) (lf 52232238784527) (lf 3309863) (lf 117655797940278))) (node (node (node (lf 1253509) (lf 1144040757646000230) (lf 1253509) (lf 1253509)) (lf 8781505959783715651726) (lf 108203214782563847118798918) (lf 1035945570965700694)) (node (node (lf 11879587985) (lf 1022413882771505178) (lf 11879587985) (lf 11879587985)) (lf 483373) (lf 17114718415) (lf 16912449564)) (node (node (lf 18143888236565) (lf 1044959921273897028) (lf 18143888236565) (lf 18143888236565)) (lf 127008023044291) (lf 140754603131118) (lf 9297996778346138517550)) (node (lf 8412526037914533249156) (lf 5839167571) (lf 3342663) (lf 12482936890))) (node (node (node (lf 13624254603) (lf 124803965763596) (lf 13624254603) (lf 13624254603)) (lf 1080961229026295952) (lf 1080992019110461640) (lf 10603446300)) (node (node (lf 99516071190675) (lf 1022438072430329888) (lf 99516071190675) (lf 99516071190675)) (lf 8523341883) (lf 2023669) (lf 9297942726354516951070)) (node (node (lf 34636831121435) (lf 1153022669206519822) (lf 34636831121435) (lf 34636831121435)) (lf 13490512069) (lf 3227913) (lf 102266661453876)) (node (lf 7046766631) (lf 1108004270019068102) (lf 3359079) (lf 117661569302606))))) (node (node (node (node (node (lf 155659) (lf 8855473096552094679118) (lf 155659) (lf 155659)) (lf 7046897705) (lf 1108003719927611542) (lf 3408241)) (node (node (lf 42333143965709) (lf 1022405085873045518) (lf 42333143965709) (lf 42333143965709)) (lf 3959873587) (lf 1080992018976014504) (lf 810743593928343580)) (node (node (lf 98966248267908) (lf 1022413883442593828) (lf 98966248267908) (lf 98966248267908)) (lf 8523341871) (lf 2023635) (lf 1144001175226859550)) (node (node (lf 34636831121423) (lf 7969786155846221561878) (lf 34636831121423) (lf 34636831121423)) (lf 14564270277) (lf 3244301) (lf 12080283700))) (node (node (node (lf 172037) (lf 139646433427540) (lf 172037) (lf 172037)) (lf 12550791339) (lf 120960373571738) (lf 3391869)) (node (node (lf 113811198713999) (lf 1022407285298987028) (lf 113811198713999) (lf 113811198713999)) (lf 1098977826827436180) (lf 8389501029) (lf 442396)) (node (node (lf 5972893719) (lf 140752723427366) (lf 5972893719) (lf 5972893719)) (lf 4228325409) (lf 8121147479) (lf 9371729710346070769708)) (node (node (lf 105014032031895) (lf 8560262115688654241824) (lf 105014032031895) (lf 105014032031895)) (lf 51132727140365) (lf 3211553) (lf 1080962874669400116))) (node (node (node (lf 204817) (lf 138553901154406) (lf 204817) (lf 204817)) (lf 26941189316623) (lf 1892579) (lf 95666437537838)) (node (node (lf 5435957261) (lf 1022421579084578838) (lf 5435957261) (lf 5435957261)) (lf 101716906541208) (lf 7584210991) (lf 125351037141020)) (node (node (lf 14564139161) (lf 972878682836893752) (lf 14564139161) (lf 14564139161)) (lf 8412634141899923931268) (lf 2072701) (lf 9371972904725949218860)) (node (lf 55528894341157) (lf 1071971074416656526) (lf 3473719) (lf 125352379449398))) (node (node (node (lf 1384601) (lf 1022401787203895308) (lf 1384601) (lf 1384601)) (lf 7583703087) (lf 9076870067985174806694) (lf 1106040)) (node (node (lf 1812111379) (lf 1022435873004388378) (lf 1812111379) (lf 1812111379)) (lf 434221) (lf 13577312605488510992432) (lf 1144039658134208540)) (node (node (lf 51129237069845) (lf 1044959921408114758) (lf 51129237069845) (lf 51129237069845)) (lf 1646665) (lf 141304291885296) (lf 125356003328046)) (node (lf 88859811084653856798556166) (lf 1728659) (lf 3391829) (lf 12483231802)))) (node (node (node (node (lf 548899) (lf 117655797940308) (lf 548899) (lf 548899)) (lf 15637749927) (lf 66526426865689) (lf 3359091)) (node (node (lf 81000834017453136398098436) (lf 1022418280012775438) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 12550824099) (lf 1941731) (lf 1144009971319816220)) (node (node (lf 84023517546404981246148614) (lf 1022431475628900388) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 105015911243935) (lf 1728691) (lf 113260301500446)) (node (node (lf 52228882882575) (lf 6789140497428692369440) (lf 52228882882575) (lf 52228882882575)) (lf 15638143177) (lf 3244303) (lf 117659824472116))) (node (node (node (lf 1220741) (lf 138552827412566) (lf 1220741) (lf 1220741)) (lf 3288703013) (lf 51132995575837) (lf 3383707)) (node (node (lf 6420178585566483398790) (lf 1022424877485293588) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 34638307581975) (lf 16980517101) (lf 13690830876)) (node (node (lf 3825475609) (lf 1022425978875985968) (lf 3825475609) (lf 3825475609)) (lf 3825606689) (lf 7986798679) (lf 1144008871808253996)) (node (node (lf 1318945) (lf 7010591501604692099110) (lf 1318945) (lf 1318945)) (lf 121510062301325) (lf 3195173) (lf 1144016568389681206))) (node (node (node (lf 598041) (lf 17046683768) (lf 598041) (lf 598041)) (lf 97318524477583) (lf 107598678076773038304280644) (lf 12080701492)) (node (node (lf 9731956877) (lf 1022435872735952918) (lf 9731956877) (lf 9731956877)) (lf 105015911211163) (lf 8523735087) (lf 139646433132572)) (node (node (lf 10671579283) (lf 1022431477373730878) (lf 10671579283) (lf 10671579283)) (lf 1630279) (lf 139104597410012) (lf 98967723868206)) (node (lf 88255274414894044227608580) (lf 12396716465226405969936) (lf 3522881) (lf 126451891093558))) (node (node (node (lf 1138699) (lf 1022413881831981068) (lf 1138699) (lf 1138699)) (lf 97318524526737) (lf 66528037642343) (lf 1035953267681312868)) (node (node (lf 10403111059) (lf 1022413883174158368) (lf 10403111059) (lf 10403111059)) (lf 1024045) (lf 132506789224625) (lf 131949449314332)) (node (node (lf 51129505521685) (lf 1044959922079203408) (lf 51129505521685) (lf 51129505521685)) (lf 7047028807) (lf 17249042672) (lf 837768490630168628)) (node (lf 8486285992611741450374) (lf 102762974726248130400632900) (lf 3318163) (lf 9372080998813587701818)))) (node (node (node (node (lf 1335431) (lf 16912449620) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 14564376776) (lf 3408249)) (node (node (lf 918828891648401540) (lf 1022431474152505358) (lf 918828891648401540) (lf 918828891648401540)) (lf 3825639445) (lf 1958059) (lf 12080021532)) (node (node (lf 711652314142883974) (lf 1022413883576811558) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015844126878) (lf 8389566565) (lf 10604183582)) (node (node (lf 86441664369572614550798350) (lf 7969822190140798730272) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1679563) (lf 3277077) (lf 12080578612))) (node (node (node (lf 188423) (lf 8855473100950141190230) (lf 188423) (lf 188423)) (lf 792728653582860428) (lf 16913244364) (lf 3506559)) (node (node (lf 7600842271574514024582) (lf 124804502634516) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 66524279136309) (lf 15906676909) (lf 963883575726948380)) (node (node (lf 10805780631) (lf 1044959919931719728) (lf 10805780631) (lf 10805780631)) (lf 14161600707) (lf 16577781975) (lf 117659287601196)) (node (node (lf 88521290481808) (lf 1153040263674527792) (lf 88521290481808) (lf 88521290481808)) (lf 1695823) (lf 3162407) (lf 126450682986550))) (node (node (node (lf 1384583) (lf 9372026978707803340900) (lf 1384583) (lf 1384583)) (lf 7010555477762724118670) (lf 9003074085041039229092) (lf 1089620)) (node (node (lf 10805715085) (lf 1022405086678351898) (lf 10805715085) (lf 10805715085)) (lf 102816283967642) (lf 16175194287) (lf 15435874332)) (node (node (lf 12550627475) (lf 1022435875822960708) (lf 12550627475) (lf 12550627475)) (lf 98531217785703672605851654) (lf 115457101795695841518534718) (lf 1080959575597170734)) (node (lf 125906229502117) (lf 1080978823360118928) (lf 3211591) (lf 1144052852273938486))) (node (node (node (lf 9597722763) (lf 1022425976460066828) (lf 9597722763) (lf 9597722763)) (lf 797232803100295312) (lf 66527500738633) (lf 1144052852877934716)) (node (node (lf 46732801187861) (lf 1022425977802244128) (lf 46732801187861) (lf 46732801187861)) (lf 4228341815) (lf 8892402629997261095088) (lf 94568603549726)) (node (node (lf 1302559) (lf 140752723837016) (lf 1302559) (lf 1302559)) (lf 5973352521) (lf 3547567) (lf 98964100005940)) (node (lf 2751782949) (lf 48934106488855) (lf 3424613) (lf 138552156323916)))) (node (node (node (node (lf 1335443) (lf 1144039658134208596) (lf 1335443) (lf 1335443)) (lf 3154485291) (lf 14832787611) (lf 3539321)) (node (node (lf 43433863667727) (lf 140752723230734) (lf 43433863667727) (lf 43433863667727)) (lf 828761849185206420) (lf 1071986468854513834) (lf 98964099989532)) (node (node (lf 1253401) (lf 1022425978204897318) (lf 1253401) (lf 1253401)) (lf 516153) (lf 16443547829) (lf 9298185920734395400222)) (node (node (lf 88521357582479) (lf 7969930276531855818784) (lf 88521357582479) (lf 88521357582479)) (lf 1663171) (lf 3277079) (lf 8855464075059188760628))) (node (node (node (lf 1237127) (lf 15301804132) (lf 1237127) (lf 1237127)) (lf 1062944631225090188) (lf 1576312102153994270) (lf 1089564)) (node (node (lf 3288473615) (lf 1022407285433204758) (lf 3288473615) (lf 3288473615)) (lf 101716906541208) (lf 1957999) (lf 1080977167783411740)) (node (node (lf 12416393365) (lf 1022425979412856888) (lf 12416393365) (lf 12416393365)) (lf 55531042086981) (lf 13872496543863466033208) (lf 11543707692)) (node (node (lf 10805772432) (lf 1153040264211398712) (lf 10805772432) (lf 10805772432)) (lf 52232104501263) (lf 3457327) (lf 16107044918))) (node (node (node (lf 1384581) (lf 9372081023002843512934) (lf 1384581) (lf 1384581)) (lf 8781505959783715618958) (lf 108203214782563847118798886) (lf 15301927012)) (node (node (lf 14027071633) (lf 1022418280818081818) (lf 14027071633) (lf 14027071633)) (lf 483357) (lf 17114718383) (lf 17046683676)) (node (node (lf 18143888236557) (lf 140752723673156) (lf 18143888236557) (lf 18143888236557)) (lf 127008023109831) (lf 140754603131070) (lf 9371783754641110941742)) (node (lf 8412526040113556504708) (lf 1761491) (lf 3457357) (lf 117660227125306))) (node (node (node (lf 10403045515) (lf 1044959917515800588) (lf 10403045515) (lf 10403045515)) (lf 1080961228892078224) (lf 1080992019110461608) (lf 810742494416699420)) (node (node (lf 810731505810817156) (lf 124805307940896) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228309039) (lf 2007267) (lf 9371729702649489375262)) (node (node (lf 52229017165851) (lf 5903633724897170210836) (lf 52229017165851) (lf 52229017165851)) (lf 14027399367) (lf 3260681) (lf 9371783757939645825076)) (node (lf 3825541157) (lf 972895731106496662) (lf 3457383) (lf 8412679181188222074958))))))
set_option maxRecDepth 524288 in
private def p17188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292614482d6948f075c22b4a4583c6092a521c5dd0a7d29062be858e88bb05640ab82cf08b9277e032834681e3156c2ac80f113bd28fe0a182c4947b075c25b845894770a242884a39844e0c7251bc4a70a2e150251ac225134128ce29984d90ab914ee10781ec86a70d4c29d8a318bde1852517c07f015d28ae0778a278272045a50ec21b0901286e289846d0a7927de2bd85b703c9277611382d0816f01fc05b49d983ae0a824ebc07f0161274e26f8626938f12ac2a049a78972152a26ec4dd0c4d263e10c84808c5f034c05a4629866a0d8a311c4dd0ab918860128a1c8c3711145154619808227da309c02d13b9183e01689d686a714bc1a9460d840e263a305c21713a5181601b89a6849b010412646018082271a2fec139057d0ffe2a183fe8beb04fc4ec444f8882113a07cc02701f1072e01481ca839b00a40e641c9805207221a1c02b06850d060158340811b00940464089804a0222045c0250115023e012808e821f00dc087410d806e0432088c0370221042e01b810a814300d405040a3806a028a052c0350149079e01c81e683d300e40f441e5807207920e7c029039d07ae01c81ea81f7009c07d435780760d5a1acc03b06b10d5601d835486b700ec1ad45558a86155222fc44308bd179e31485e68be318a42fa44fb8c5e13ea2f7c62f0bf916ce30285b28b1318142c445918c0a16422ecc6050bb116ee30985ba8b3b184c2ce45e18be217822d2c5f10b49122e306848a8bcb183430545dd8c3618622e6c5cd0bc917462e685dc8b8317bc30045bd8bde17022dbc5ef0b7916d62f785b48ae3188c2b845838c4617422c0c6210b6d13ee30784fa80a3160c028457b8b0201422bcc57b00a115ce2bc8050802315cc00845718ae200422a4c33f095214641d48085047e071422945418a8215222abc5430aad1146220845088a7110422949fb888e286a4fcc3d1144d279e10489e693eb11144fd49e5808627924f0c22513e9047601f811c939f08244f040ff805e03fa2eac21b0ba907b602081ec83df01040f741f1808207c20f9c04103e50d8e021836286cb010c1b2436180860d820edc03103b502560168094820b00bc0824101805e0402059c03d016502de01e80b688cf111c23349b9805e273a08cc03f0231046e01f811a816b00f405a40af807a02ba058c03d0161025e0168096820700bc0814117807e045a083c02f020d115e222845688cb111c2324463888e118a230c44708c1076601881d883bb00c40ee41df8062077a1a3c033068d0d160198344869700cc1a5434980660d221a6c033069911662228458802f00c400b49b7808227e24d9c9b9136e14e44d9433786c6112419b851087c70f841f18022945b126c24c808313e528ae225849b03ba08ea514c145037d289e26a8395078d005e02b801703b9289638c81b10db9132e22184cb0a62078c22f4a2382c6235a324c30705fa1922510c19b001517fe2ff8283056a0ac250fc1f71249286650c8050943b014450c808e9437134423145f98c1a17e22bec6130afa01422fbc5f70c3618aa126c24d03dd166631085988c2318a430884fa8b2b188c2ca4a19942e15ea4d3c0e5021916164d385848b8b186c2e2458b8c42162a50bc6230b09285606f806c942701440e585af0af5284614982be8b63184c2d84a0f81aa01b2506c14700d9282e03483d8941303740de45ff8b8e18342ff4a078852141c2b14a058a96140c168445d93e6127a1a9c35308b9280e10b82c68c0712bc2b645a38c42168a2bfc57f00a1122e301848a9403134c2ae46278a6a1572147c50f051e0a4419cc3390851105e20b82d08aeb15d431345018a02153a4ffc227093d14b605683c6845305641d08229045708ac0ac82d68833019403481b6882f140c2a7440589aa277a1ffc52d0aa90476077811c84f7105c034841884f309ec0318278873b101428383fe87330e741cc80228aa7150c29584c90aa527f610c848293f7083c104845693f3111c22581ee938f111428189c70006083c22b49f78966264c11c827103dd0ce61d08338810302040ab8339873e008a078c51101020ce4078802293eb12ec11c49f38892112c01145df8c1a177a4f8c14d02a2008a4f7c4e70c4e18a430349ed897a277a4f5c5430aa527a60aa82c28c5b18b431786248b7f18342df49e7808207b426d80028aff18142bf49e5866a0d82154c0310412070c0ee429f853e140c15449a78c46169a4d0c28905a1267e4d089a706f2267a4d0c37b06ee26824f1c02f027e01b24f0c1c303b5264e10582090471263e1028201132608d44c749df844a127a07fc0ed027e03fa4eec093012a088c25e8397093d26b6021838300d9268e4d684e51345276e22385330a212766076829d01fd275e0498095097a08e24eac0d70369274e27682c500d212122eac38d09d61212049c02d012516be31185ae80070824001400b828606f2001c041038607c2000c00b0006000402883550af218842ea49d1896a146c2a549cf81d604121ebc4e107910f4e1e9806507ad08a62878428837708a411581bb0851173e14482a688ab111422a45778aee173a0cac109032927361ef89cb8736108a4e4c39b08510b0e1ef842885830b0c03382c0938f0a3c0f8447f8c5e18b21f3c3df084506ee1f283e7004506e60dc8061037511f623e806b08fd) (ReplayFast.packedGroup 6 0x3e42cb8589011201c444e80d304a209f2583c16d16192c0e48088a510d205cc3654807959a0a74109880d088e112c0f8880696032c0c58348079602201c581c16d0d962c22403c49509320f0c223890111f223dc47688ff11de13944034b01892a12641e18b01116d1fee282850b07fa125424c83c3114a23e447b88fb158a1fec47f480d897613fc2a7849b101a2c0c5898239162b0a745664b13897613fc2a7880d16062c4609f8ad3842e0b12406c0430936111c224837f06c60f6c11f823d0062084c0708ad3101a01b2585c07701652c0e2238449160629e41b04993932607c2581cb0b16052c360b888629617098c1598445088e2c3458588b902da1b6c36b86d50db214942608a1b09422c3e2f084e69617085c2868445089613fc365816d02e22c2c4314b0d842e1434222844b09fe240445286cb02e621a4585ca6d054e0b02581c4bb093608f411c8213160509b6272826c840b081449b81f91249081610281fd122d2c261968936960f0cb44554b0592de22cc0b686ca960700b4021849509320f1c067807713e62c0c53980430a0a111c2248363003e01b2581c14707021072580c447117222cc45588a909ca22c4403c3b908b6201a57fc8f502ba238250ec4ef14392bf645883f711412bee365897a95f3018c03082c6907301a403582c6906f11142238831107211cc41b46cb888a111c36547fb87720fcc3fd4af7834206d230dc05b0c351b8e09e81068dc303b408246cb8d961b8c23784730dc12bd63d287a10f4f11ac3d3458582be1612579c44d0f411616061807302f202242c281b295e30dac2bc46e5888a111c22586e50c3606fc0348067027a077424186eb12922bbe15c877295db0e142ff4aeb888a111c10d848300d20b1a566c44508962b32574c445088e1b5c23686d490870fac362483d907a20ec2398842907b11b4237883c95cf250449e83a510e12b9634d846d0d312b8e22688f495c3048c086480d827225da405c445088e2034236880a92ef141428584008dd325ec4bb853912951b8e22284470dd211b43714adf888a112c10a81dc95bb257c1f58976958b23d41f588fa8bff1114224834884db091c13645318a620bfc26581e30bfd209604a807908510eae1d58385068d208615688bc903b00bc56246ef888e111423e8825103a1e2c410846b0dd7244c45c829912911b9602d805d037d1b2e22284470dca1bbc23586ea8d9304fc08346c7888a111c36586c908d61b1a56dc445088e1a7434d846b0d312b664a4832f126d2b5e484844d12792b5636b846b0db10f6e06d83da95a7051c0368217042608ea568c0db07a92b2e21c870e82a7054c5654acf887a1ff2566c21303b92b2e0a789f292e323c44758299114924e6481894b065e24e2468c96512e20fdc4684ac982922b1e24c850b08512b16076807913e52b0e24c850b0845186e03180dd01ae186a560c56514012afe28d854e957b130c29189ea8227147c0894abb866a0d2255cc20d03e114ee06c8092820704f4081446788ce14ec2304ab7897a08fa227c513089d2ad60688a2e948f06ec16b4a4382aa0b640ddc49d037513ee06e8a2887ff0c0c1ff82b9148618ca262c56509f511c6100847086a71314221846f06a5189609c811a8bdf17bc3124609893a0b5a1afc35f0a6e0ff22fdc4b9086a153a2f0c5dd0c1113ee269862687530ea42f085fa861b0e241a64283850613ea0cac30d032912de25b86348c0f0a242e782a1027e04022f8c5f10c0d187630e8632889f11cc22745e58be2185a23fc47f13d512de2f284e687c7055418e4113896e291a00fc01f0036044c1f14ab3821615ca558c13d02012abe2da85d2949b116c0f3410b8b32160408581e502ee090c057448584f610740338a4d09091ebe2e885a08b7b03d414c83eb054a1e22136c57b0b7a09b223ac30705f20bfc3d74471807200a40e0847103ce16042d6857308ea072a1edc3af07b5299e0338a66955b042c00681e49557050c0df4aa980ca06fa509c4df062a1582238c02908e211ac5094aa7828e0b12552c3df07f92a8e035806307b12a860758100953f037413e8a9d80ce06fa2a0c4a30a812a6e1b7857c9533124424e8238952f12ec54ac51d0a9d082609680e507ee043a0f6c20903d92a4e07c800701112a4607681008bdb16442f64a8f80f20252546c2ad038207a22c6c0710146022c50b858c951701dc06780b093df08440ee454193de1502544c21303b52a1e18c80ad06352a161f785e70c2d29fe53f82c48c3b177429e44898a26148c29e861d0c2a17e423f844f091227aa541c4fb0c291a561f5869495030ddc4b74a7f827e0a9a53ec9631246116c4b94a7b8b6a15ea53cc06900d60b1253ac06314e929de09c82c487c70f8c2004a7580c20b12539c069058918a61be862894e314ac2a98a1b0bba18ca537c1c1039129b611a81da94c722e414d89128d030b6c17382e90d0128e612880d304ed0b4e16b8a3905a5140e112850314c529ae0a081068a07140c16b4a6981ae025a533c06104f92996077811894c712ec2a54a61861a0ffa52fc51d0a952976111823c94b7088c12e4a598446127a52bc4df0622158a229c33f08a529560eb82a693b30ae429f462d8a3e27622aac5410c5a1552529c5370a21294628f8454949f01dc0114a4d8a6e119a525c135022d)) (q (ReplayFast.packedGroup 6 0x18343b08789046a1e9e11f81dd15220a8a35ac6b5129108d628684ff046a0a84328832b1292242414d8a7e8f131d840b8816d0ca20cac43846518a1a111427f822d046a2a3c40e82a1114e0ec41d78a0b117222b445988af03fe0a54226812f0196194450c476189361434222844b09fe08f411c881d0ec118360b4808f0c1a0cac3c447a582d218341b9808f097613fc2a78789101e1434222844909fe05c40b0886711d208d434a82a111b223845358295089a239c29c87a08f13058446f460d8a1a126c16b837302d2023c25d84ff0a9618343c489490d9615941388323063224ea3c4c32b02d11b9606186e380e60222306c169011e073a1b9c169011e12ec27f854b088a111c23e84ed039f0cac196892882d311142238169106627f404784bb09fe0dcc2a78833093614340b481cf05461ac411f80d91452240421a860c8d63111422589ee839f050420e41698892111425d84ff06e61b8c047849b0a1a112c032806900d6073c0b4823d047202540ee801b074b0404151416987160e041c7836700d601a40328445089608b43bb88f111ea240447c88f7040e00ec3068a6d0d6221a406383a50c36040445e80ed024a235c0b486208c1b23c424d850d09fe08fc15088eb151e29ac14a88d7114a059453f41cf86e60e2c1c0838f06ce01ac2248445097613fc371808f0932143422583a307661b9415181dd0eee23d447b897111d60ccc480822d0c1a11340e78aaf06851dde0348aa88dcb0dcc13d83810a0a142c30d84068dc70e1c1a44373811e12ec27f854f088a111c225844906e61b8c1a4806500d201ac1c4837d0dca09340df88f111f6240447688f70a72116c42246e5889211141b9834900d2019404786e5037e23c2372c6e506e51d8615181dc8dcb1114224834900ca01a43724751888a112434a46e5837e0c7c47946e38936111422486950479186e09a8aa086e7023c25d84ff0a9620cc3a886e311f623d42868445089613fc01583730c360a4c15082a303aa00c453686e50ddf037409e81be8dcb111c222847d089623c448088690266081c29c86cb02d2235c076810100aa04d44f988bd00fe00dc44380bb0afe172c15e82ad03e223b230dc4450896186c37188f1052e0a5445288eb15260772371c505092a2a7c0dc856d062b0c542b1461b8dde1b8c30d8a9c8dc71bbc37184450896077437246ef888e111423e88f10eee2402372c447088a11f43b08777120222e41f586e50ddd1dde22284470a722bd23bac7a70f491d8622288ad12920fac56b87888ea320cc04784bb09fe152c2868445088e112c276827309e209d413881ef0ec206fc09b813d054607743a88945127a22b44a4890907d62b5c14d87888ea3143427f82a3088a1e2c3a8891112e6255c49188cf089a0ab43ba47518dca1d443bb891d055a2322372c5390dc91e2e14b8295114d1d46223878b0eee1e943a883eb03c622a23b0c44b088e07bc24c844511e223ec47a890111f2267c47681330056081c29c8039158a29b40ee886907660a4c06383a50afe1fe43b085cb03c60af2562c8f10a1a111427f88eb05420a545794833811e12ec24d823d1066122409e80d7037d2a4e03381d5020d20ce25d849b0472023c27f850d088a112c15181dd00c6019c0df848991e20ca4477408f811e0f4e2238445043629cc241408f8976126c223844b1326023a163c3af0129023e25d849b09fe153c2a583d30912023c163849511da20cc27883af01b608e44778a8f012a2b3414e88d700ee2294443825b02ca091c34548338976126c27f83d3011e0b1c24a850d1525122604784bb09fe152c24d854f07a60b1c24a850d091220cc549c4f7042e08d453d4a7f888a111c572869e94f729fc1604a71840207f44824a1994f6073a421c02b0052242a41bc37906ea2552419c49b09e20ebc06d8239151e2b3414e86b5101f05b40b088a2891312ec27f854b09360f4c1638565091205b40b088b911d2203609f8a9089130acc22284470db61b5c36a86df064629c2047c4bb09fe152c24d83d3058e126411f823d04262b3414e84f1011e0ecc16286b1028e2c1c35a88b912ba210c4b9408f889612ec24d823f0426111c27f854b07a60b1c11e827103de2b34278829d0aca0acc2228449045a0cec40583a306920d9c1c38489120221a445288f911da23ec0128173018e023c01c81fd025a2862405c44508920d2a244cb070d6a1222403c0c3019621e235acae90db5122622286db0daa1b7c19184888d67165454946b1888a111c4808869114a23e447a8173074a1ad4359846d0d610f4e0a181bf01ba035c11e42c7897613fc2a7849b101a0f4c11c823f042e0b1c09f82c48d2b0ec41a542c78a1a111422484ff054e20e41638147027216241d883468b1314142858403088a162434a88b11172228445788b5114e0fdc2268837106a11bc419469589fe143415386948f0b202c407469582da1b2c4ae897314c61a522c4c50b09fe1414201850d054e229447b88eb117a2b1447d83f705361e121e9c80d097613fc2a784950932084c566829d0b12201c1d780db07a6025403b83c89417009c01588ae900f125424c849b047a2c0c0708b0704fa1b2c191895104a20b141e48a0a8b132b3414e8293042608b4403823516062c140658b070d9622e443f81290646254453b88d301ca) (ReplayFast.packedGroup 6 0x14540ad88290a6a088418a876684430ae4294828705ee088413384c708be092c41d81e109b2118c2348b0f09951166019803108b11a8e18889ec89bf0aec577431589be0c52315c52913b118a63f287ad02b61f8229fc4450691103e31585dd0711103617582f10d450e9627f844507490b1e206840f058d14f624c8510851b0a2c1464343889a0d0a296c31d1469149631483c2894714d4552448b8a5a128a227c46f0a4a14f21c4c5150a7d0d160ce81b484af075c17d801d0f41070e1118257137a070c11c433985b60ce210ec21d09150ce616f86a082b7145419f83390bca113a010c01d0042056a17dc9e702260e241a242f985f61c2c17c86fc85f70bec182875c93f7147c52a47a98f520ba437a45c38a6e27ea221c4430b85296e2f881d101021172524c21714ea09da523c21704ed27e61128a488a6311bc298445f83c6117a0ddc1bb13f1281e16c8497093a281a2e1c1e30b8527e614782d6936326c419689948be31e8403c823e89cf17c4273472b93f20bb4174872a94630c3c4f649f98d460b9c342453f8a4e102c29f435d80860d7401149f5843209fa42ac46f10a9095e11e8a9f04ad26f611e8a9f14b51786070827e8b9f173c18283010eb1173e37f82ff0e0d07be4fa81ee8b8f102c4de445f8a4a1304237845f146214f2296c5e109950d4e28a835289c3138429644b1844e0c3c16c4395872a12c44fc836907690e9614483a501da173c54482a2874b0a2430381db00ce084c1d2424b8562092c2df85c693db089c4d0461d82aa291a08cc0eb0231046e312811b026a0a8a2abc39709621172287c4a70a2e114219cc47309950a36287828d0671128e26384a287cb0f941cf8422899714a458c44c3872e27b214fc03100be00bc02e82c5053d1286011804308cd101620285230652128225bc4b3044a08e2250c4730c3a2af2202c4c309422af423984b6873711b4265419789660e6c202409f899e10f404f81970aad281625d8225140916262398588890b0e3c24243ff8a460ffa19bc043066d128e2518a60829703a40a549ef80ea27ba00fc05d003d292e0758a4a88cf13642334b0d86da2c3250ac03f1429140621a8500906704ac419408d818a023250cc0c114310d5e1ba8356906f049c41b423583ee08d22c2c1230b09163605d858c949b07f45264a1b8a4a286a549c0cf15252a6e09a8a9a94df07dc537444f8942113a372c15f0dc929b61088a6c8c0b0484302424d841609322fac02f0be90da603b836895770df455d4b0b819e2c2a51ec3870bfd279e28f8a3c8387070c4f349e586fa27924e7c031139d14ce27080ad04c1119e2998466963711ec2b64b19857214f252ec27114b9118619a8460962f1cd417686c496270ae43d94a0d842e2832243c38d09de086424345c38c22170c158409781b6025a586c3f307720d52232c53708c9294601b81270af907660ec8a5103b52c26099857c960b12cc27b4b0381b2024a580c0df037d2afe06d83af151d12362468497047107b60e181ec942b04dc50a4a6184ce139a31bc449088e142c28283fd0b4b0dfc1b0452f89be1574282849e84bf04f40da425784be125c12b4501872e12e42808422886712d455f4195887606520cbc433032d065653081950867169431b409380f2024a1a9c52f08160d4a218c4310d8a10b43574431886610c43f84ae98afe17ac20945ab80e202ec04545a3801e072a0a5c15f00e60094065812302f200dc2b985a30295124e57480f8858f15fc2d581b28483036c1634237846e124c1204af5821e2bce3d7835895d30a4c1604ae58036024a56ac16315410d261c48348958b0e0c1b14aaf87620252554c0d701290cd619a837d06892a86039808a94cb066453240a38176028a54fc077019e025254dc0eb03560462549ca8b061e2c2a53fc0790c1d1f0e07687c2802b00ec54d4013802600540364a7186d60ee41e646b3942e1aca1eac38b01be0f5250fc21b090501f60c28ae080f701ec03e849e94330ef40c480a293fb092405049ef8316091c05043578666116c1ab499f835228ba1b4c0cf01250d061b4833306aa0d042c185d6906f0fdc086483381ce0a6407c408d8462023240dc5b703d11f0e0a081008f4f07dc0e081cc8f4b01d405047a1847208fc06c80948f3f085c2fe479d80fe27ca3c5cad50da91d863e182f70fd51ad63c58909053622b2328c0bd112d183627288f88b1311bc40d4373888a111c3ce87a108de1e7a1b8c83712ba0dc44b7427394e2287c4894235853629ba0d7c4ed08f905a609881291169023e0478169039e1e9424d84bb046a06bc11f8211047906be25d849b046a019c03180570892111427f854f0c1a0d241b98169035e1e2424a8079151e20744f983af01de1074139821109ee2c02139c49b0a0a142c2238449047209cc2c4840106c508d625d84ff0a9e023c11a80530ca210d4547465180aa005425d84ff09361434222844b047e0e940ee4235888a12ec27f808f093614342258761046a018406c87a6846b12ec04787610892111427f854f0c1a0d241b981690d6a2a3c1d78651046a20dc19589488ca32a3c1d7881d02da194445c837911651ad6047837302d21ad419587f982e221c235ac32b0d691e26018802d047d18361b98169011e12ec27f854f09361434222844b00b20194034806b06ce))) (q (q (ReplayFast.packedGroup 6 0x141429b81570842181c0e28003043e1cb434187430dee1cec18182b90362154c31985dd1436113c39c873d096a099c18e872503c6264210fc0b70a2a0bb435386af0dbe1b5c18182b9095a154c26486350c6617e42df85dd08a6113c36a86d9096a099c345821f04ca291222bc1550c1227a208dc309086a0b9c144829f08ae09ec08d86450e5a1a0c230c7370572102c2b0861d0ded046e21a830905ce115c13d86a30a3a0a2417686a70d161b4415c826505fe102c4208313023619f408489891492261a22bc3df0a6a0e92221c27b016e1ec43f986af0e1a0ae42058560874b0a2428e83a50a21110621887f7085e1b72173c61f0d2e0b9c34143a58896126c1d282d6887300c401782a6886b131c39882ed0d551096269856e823304d408c43958582137c4e0430986120e521a9c4d106a50fbe25d89e109da115a1ccc2910a120894138826709ae08f41cc83531526180412d43a98a9a180c2a743958e820bc4341421d8bbe17e422084a9043a15221c8c33f0f210d4e23d846108a90c56254833f095e135c138831504460e4454c823d038a02141d4845286730cec19f89e70fc10c1e17882df0fd102de28080b685b71d9c3be40b7816e1d74312425387e2102c13d89be816f0d4c19c8289072a0c1c1cb8523016e145414f830904a60bc433587c10e820ae425e8a3513f211740aa84bf063a27ac26b84db0c66212c42385dd089d094e144822b053e0c1c1cb8683044a12f451a89f902aa055c1f7831d0c8227cc24f82db04a6075c24643ef851208ac14f82d302ae190434189f3080a28d2184c2ef05da1b72183c30306120c1c38183ef0ea91016133831c87df055425843e18b861b5a1cac0b70dbe0bc41a98850867302dc28a8395072e0f843d686ab07de10d44da8a970ada0f9c3ef840b06720ffa1f7c2f10fd10f8638c82df073b0b8436e4395816e1fac16f86de867310e41ca87da85f30be421d8aca85f32b3c3894285899e0a1204fc1b1013d0b6e36c84050da90b2618483070df50b0e0d889aa850b13343b2426789ae27fa07bc41d08020e741f08360816f110c1cb82670582137c05b827b059210d414282c3084a1b840aa877d0fbe1aac07b840b13010b0e13380b704f6137c160851505860f742058947128613640dc898d0362265a161c78f05d21b42142c267016e09ec161854509be0b0428a83dd0816149c1c489430c2e118c30882850ee50b2613d84df058215bc4df840b0f1e0bac417428387ba102c4a38282816f099c26f82c1072e110c29a83df07ce10a421a86e10ade270c311898313a60b2405b89e90efa03dc35540b7816e06e44be899b03122894175870085930b8419c42c385b61e3a133c3970886145416182f904ce0d4c2b7848b059210ac1f782890e150fbe3f487df07ba0fba164ca330846109428381550c460b22245c27b037211bc20589a9144a0bc4334867c88df179c4174353886a12e454a4267872e14d41ef83e7085210ac21a856f0c46189c3c58a3313a612fc24a826713d21fa43ad87ad0fc611bc24542678ade0f7c18b81b902ae28ec28f847d04ce0d4c20482f10f821dac512861486a71004513811700d2018453383d913660cb44d142f98586110c33086630fca1efc14482b90db20be413d882d0816158437e871485f31b641cb83e7086a0bc442542c98fbe1f6c1a987e285870e5c221851509fa1ca44da852f058609ec41d83dd081625d423182e10f810b0e1648a33098e145426e853507ce0f7c31382c30f1610ac25f81a7080e27944f382df04cd0b2616483170f16261417082f8930b09ec4e2840b10751e2e29a855e8a5f0e5c26384bd044614ba133c68b04ce1b743c5854090770b844174729888615bc38cc435152e131a27ec44309870b7c36c4443898613f422187290c4b1e6417486dc8887110c26984c30c4e09ec39489b50fd220bc20587c105721b742b0883b0e3115860bb8109036206e44c28625132d110e261844309fb269c27e8a008887151426984c30c4e09ec3948515105e0f74205852713761c642b08a3314261f0417a88470ed60ae41438442937705dc0dc8a25135126d628e89a6931b1c04174867c8ecf0b6c3b34841937629244da476785be1a5a394c76705e218fc394483b862615823b3c4d30986189c13d81770372179c20589a9036219a635382b9021226fc312898c8bcf0bc436843ef8a8e1f7c20583ef05de1cc2261c5650bce1b7426182e90f31130e2f3856509861c643b387e9062619ac33482891485130e0bb81b90aca179c36e81b109a620ec13d882f081623ec42087e909860bb43a048418aca1d9a41dc5650bce19ac33484d30a6a1d9c3f4839707be158c2ab84288ecf0b7c36e45e78bce1d76178872985d61a5a385c31302aa281a31fc63f0c8219f417086ab05121bf61898a428bcf0bc4269863f0c820b8435582ef0d0628d42ab89f8872b0f441ca428392860a0a2bac515150a18aa1f7c3ef0f820b843d643ef8a2a18ac30b85e70aea0fbc19d89e70dfa0b84231844110811bf63f48a370fc1185615c86148c3f0bb417487288c2b18ac17f82670c3e15dc19844d98d4e0a0c34b44c785be0b743414283850618aa0a2c14503790a0e141861486230c444ee42838a520a0a231c545050e14a4541862a862b12ec0478a58849714d418a4221894a) (ReplayFast.packedGroup 6 0x744078856c845301e4011409f8966027c14286670cca08a204fc6db09a6213c26888450a56135440284d70ed228d417a89f90292055404f8716850b28d44fc86670cca155a141c1130d5a0bc43f74281849600c401782a484f7092c14484390451099e2598a5c84cb0bc43764229845227e2125c24b002e099207bc0f70fb9099628e8257902e0bc43624229845228d206cc0d9151d092e125825385e21b6a0f6c1ed08fe17ca125c51d109908ae1cb842884530b3c52d422387020d8a110c59d0b762ab210fc387006600f40698a0c843b143c2fb8a3683df0b7c16e8684803b111400e40198a1a00620f6c51908a5074e1ba8342838702fc4f7401f80aa007a0cbc0391565056e15985bc812b11b404a8a1a823b11b442b411b946e17bc1cd411385be0b8437a410984e2096a04ac5e5012903de00b80b785be1b1204ac51309521142040c4bb14bd0086223802080f70a2415380ed0c0d00861ef8a52803b111c23e897a803313fc22289cf0541005e00c807b0582137c00b8283003a15b412982e90f1d007600c84df058201ec04a801d0236023c25d80b7004202040aa831d02122812040c0b70236006400e807b012a12ec0478021032e0b0426f80170506089416a82d705ea0a04174827b0a2a1e6c3c785430a460a144f583dd081618c44a18610802f006426f807b012a007408d80b70102005c2b689d105d21a9c35786d502b61b6200bc08f0976008400b850307c6281200bc4bb011e008416082250f1203dc084815508ae27a41d0828f002e1e82084c08f0976089418e8109082d03de0478197044a12ec3c4851b086604240aa84570a120a3c1a980f68213089418e81b905aa108424f84e913620b242e74021832e089413384d704e200841d084b7047a2a4c309825b01b6000c15484f916362c12040c09500f6006405b87810ee602042b6879513a2056c3c84081816e00643c0807b012a007408d8697085e1e6c3b983030a46150c32784df0582023c25d8515032e1e0c266839313d618d4319821d0b8a17743c884cb0a36274423483ef08aa074c19a80810e9e07b4232879303c626bc158831d0502115a040c2250f12099c0108081061e0e64169409580f615a400c80b7086e11041ca407b8236007411280190a2a01ec25d87890582137c04a827b05060ba432787730f1e14a41ee840b0712250c4a385610c2e1c0430882810c39025600e811b00f6089425d87890aa202dc1ef853514ae08a43d0810905d21a9c35783ff0d16056c29886d5012a1b5a084c07b003a046c11284bb016e08a43d085351582295c1ef801909be1e2428a87810ee61e543a7815b08be1e443c980958a36074c23389db05220d7203dc0950032137c03d82c105d20ea204ac01d003202dc29a821f0582137c1898095086e11040dc899905d6289204ac79905e21a5a03dc019016e14543c087990f1e103c03d401d803a00643be82e90d5501ee21689c6803b1d9c00cc11b0212147425d808f152e152c00c8a3513f2055420f842114761564202856c8033042408d8a97085602dc00c801d0fb21eb43ef83dd08160ce42ba401d80320b7c084811b152e10ac05b86a70da20f7420585750676279c1d240198212147408d84bb0a962a5c21580b70a2a0f7c00c856d012a1f643d687eb0a520ae42a18303003a01ec3ad84cf13d618d431985dd099618ac234840902261f8450d821d0fc60e4c1af87da803b02543d680190fd60c0c15c85290236042435580b70fb2147425d854b0ada14540dc831b0e1200840d8875b132a133c53a89eb003a18d431c87e10bf215dc19f84a908a60cc44ce81c504c6123418640958212147408d84bb0a9600642b68a97085602dc28a843508620b7c35386df050e02543458223062a095c2124095857214a426789eb0c6617142ee82b1099607840f1846907c101ee54b842b011e12ec111831504e2135c12b823d0472197c24f8a9f00f62aa40e88421073e04540d6402184e2070a00ec11305f6075c276801d012a08da00cc3df0212147408d84bb0a96023c05b85350aca144414580190fb218a44f3811304ae0cd424b82230946119c0f7848480330f7c08d8109011e147429a8511051612ec2a585650aa20fc405b851508620b7c35383ff05720064110824b13ce1a2c19a845f08ce1b5a00cc1090a3a046c25d80b70986056c1a682fb08b20064010828c8213046c05b8515060e27e40aa81b9086e1104115827b023a11bc221840b134a262c1958a25091609941788569021218fa115c9f9086e05540dc8a3505ea0a7c4e6822b0ad20b0c4d58523073a289425582f10aaa1ae421e867c845727344fc8157051208ac11283110a6a0f9c1f284910f42074404084a101ef016401f805501ed10d617e876088631abc16f87d8873b1abc17887f6860f0c1c1ce86aa884b1f841a6c2df0da90c36186834d070a13da1cfc49d073e0e843c48022850709ec28a86a70da20a0c34b43ff8dbe131436c43a984f602dc21b86dd0d4e1b4421882b90b8d0b0e0dc843710a21c6c36f843105850e96357833f0da9099628a87c10f72103c4e3421f8abe10942b1411b886a046c1738289053e087c13d826505da1914230872c84cb145435386410dbe1b4420583ff0876187433e421f8612046c21a82e70a3a0ea4144851507be115c1d281b905a6)) (q (ReplayFast.packedGroup 6 0x1fb439982ff0ebe00640ef82b10efd006624a849b0a1a13fc00c82a105a609620e3c29d038e1f5c15a821d0eb2159c13882ef0e5d071e15a8109011e0bcc12f894b09fe0ad404782d30e5e015c22287cb0212143419389151206071c3bd86ef05490bce179805702120c7c4a442f3888e1f4422282fb0f950ad622387d1088a1f2c02b8109056a0bec4a48325126d0ad602b82f5092a126c10782590eb20876329865500ae0bd424d850d08ea0c1416c814d0e0d015e10e8057053b123c27f854b056a1f5a132c81d158d097e2768264843b0bcc02b84450212143422584ff061a08743eb808f01e20a8412f421d88d2111c3e884450f96145c10e81c5053a098c27687d309821502186c0570d52015c24784ff0856153c17887d685e7111c02b87d1088a1f2c17982fb88da1f52179c05705e61f5c04781091292143427f825f06520dec15042f38a8e15a215ac2f10d510a76084849b0a1a123c27f823905421cbc179877a823b1114223847d02390a0e223844b0503082c0f8426f856a23c20c5c8bd0316221a133c02f0896112403f80ed0045099617d89f4841f111c225820f03e1015e02b825f84be023c395425f881a1ea20f7c8c111a6116c465405789fe042428682a1088a112c0f7805703b6023c1cf41ef8a1a099414e849b03de0b5c12f85470505097e286849b053a09940f782d7088e13fc08482a100061254089875f0fde023c16981cf04b609640d1831a83df099c12f811383de023c089425f82121434140849b04be1d7c168814d0639097e084850d050213fc15180ed13e601fc22382a10006125424d825b04c20b4c137808f0fde1bd418787231496097c0d88389056b208447642678212143414084ff054603b44f9807f103a111c1508003038a125424d844505e20bbc34786e70d0a096c253826704c61bc418684c109ce143a132c44704ca111c047874b088e0bb4376429d888e112c12181f3053a0c6448d810912760ae41ba42b1856a071c484429d958e111c225824303e6042414e891912360c740ce832b11d90a7615882430212111c14e81e30ce6053418e87210dda24ec0d882ad11e6231c09b8a088563090c0848447074a0a740f18673158e053418e82b112562ad41238890874b111c225824303e6245c084832912310e26478816d0ff22074456437b85a624da1bac85d0faa078c3b6431586fa17fa16fc31511ed047608e897a8213042453c85fe823b0b7c2228447013e047442d433186620dec1bc896a86632a044b94321888a11241d5431591da116c480427586ea0dec4ab420d92161e9c48e41d5888e112c55c415192a611344864109821205441e98495091e075413a820c852324441f588a684eb04242b4808f0662111422382ed0521083627a8ad3027e0e242228447062a207a084c10903ab051c162806b083904260ea8a73021107561e984950936123c22380630426085c1068913126e249411c822f0e5e1d2c196832103c624044a887270732096a084c3d312ba25cc0a883a5088e112c0f883d3124a04240ea8143027e240445c816d07d61b3a0eac1d5057d042624a849b088e00f4084829c83ab123c24d8789092a01b413a8b0503aa08e21d2c3a9092a126424d850d091e0e94017828305a20b5c22e839f873e19da1d2c3d3089611140ed8973074a25721d4c50d088a112c27f808f03b629ea14ec6550cea078c3264151889611140a8821303b6023c566829d088e000c01883d3093614342b5897b124e22ec14182d704ca116c4b48043029a06e4481816d061b0c34378426584ca217a1d2c50d09fe0a9c53188b907d61e321d0c2170bc105462b6815085ab0c4c480415187a611144bd895f122a113416a8856829b05340a889f2873f0bc43214307860e24ca1cec445088e0e3450e439b833607421ccc1a300150c063ac83010dfd0e5e24d850d0896112432587590c9a0bdc3af89f105b10e5606f8aaa86a70d4c0b5815f11450a7e24a848f09ea13e449c821b84360a7a0abc21902ad0cc6222844706621d1a169c44508960b4a1c9c22f11dd0e2656e88ba870f21fc469858511d10d7e43488ef046223aa1aec8eb052a23c21a9ca2311490d3615d8ae686870194031815683ab00c424d848f047a075406d806c867f0eb41a34339888e11241fd8362866b2414226891c86631d34236874a862b208c236882686272b8c475431181560f1a186c445088e1bb423586e6860f22ac1f5892c85f71114223806500c61202170c4c10a2e150216fc44705aa11cc235885c85ab1114223885510b1073e0e7848885a708440ed42cf9202183447742c9893211142478449070a0ed41a540b5876e02d2161c0ef0f390ac649d892b065e23ca14fc38d02ad0a4637986e708da1bb2146c0dd148d0a2e1c58a0e850f220445d816b12050a1600b865684f7015402c841a84a700fc021840683db005c04f41d786fe0d8a0e8c53d0851055e22384450905027e04f87e705be1b6a078c21503b5027e36d809f05da1cfa04fc6db013e0ba43cb409f8cce1994125828913f228d404f81570fea12f40e8808f010203c403d415993f20a244fd880d0c59055e0e886650cce27e40ac815713e6027c42484a5074628d417a824b044a020425d8a9704f617c420f84bf0ab607140eb88151476213c41f852103d90746129884c81e3) (ReplayFast.packedGroup 6 0x28fa007c59b00260354464891d0b72175c031838b06fe0e344ab895312ba0fdc526845b001e0d62031c91d002623240908103004e00e42cd80d50af20394282850d088e13fc031895712ee0cdc4a98209106e0abc0bb894d014a24b406480dc80c7247400988c90242040c01380390b3603542bc8063028e03940908605021e05dc157894d014a071c49640d59192111c2248367014e086c4ae836f12a60d841b183c107e2256c449818f0c09029e2228447034d018e07f895a8027004c099892c8027004c4a68139123a00e401384950936111c224826303f2018c12d81ab03c6078403280a701a203541b088f512aa254c0948af083c304e4009894d09361254131806304b606ac0f1891d03f200e40138445088e079447a812903c1079609c8013129a126c24a826300c6096c0d581bc83c702e40e3c0c9037a23d2031c013129a018c05c80c5019202fc43a88f5112601dc0d080ae80c724740fc80630026253448e8039004e111422381c703c315e41b38249143e25720e3c13902522bdc47a40638272018c16241a7943e0dc2099c21714ed004e09c891d00260914569892c80270bd428284950936123c009892d04b2069c4aa81c70ac604cc00c84f706061d5a0e3c445088e138c272847d12b9069e4af891d002624b40fc81390072009c22385d512ba09240d385790172032405f88f51126067c0de41a782520e5447a401385ea141424a80130ac60062009c95f042e0bd409c891d007216e401384470c1609744ae82bf154e07f44ab812d0af202e40d3895509e20e8413e8013146a254c22d81eb06161f8a009c49b088e11241bf801306c214cc08b41a78196031c06088f510ea224c0cf89d48267256c4a68505092a257c48e84990a16126c22284470baa287c0d7895507060e3c496825912a60f0c1fe8957048a0fcc1dc8762820707e40fe892d03e6257207fc3f1088e11241fa83f912ae088c4a940a582ee029444980d304a2267c470817901bb002c47a40a5831e256a041c03903fa15e2004c8af05062474286844709fe0acc004820d03c6242c15282990d35013e00480dd009e0ab44648137014a06d2027c08303e6257429c804e814b06840cf894d038e224a041c08312ba111422387cf02121f1a041c0dd0012090c10c895f09da09f2004c95f001204bc09988f5009f13ec4ab4009814a25740818083009e07ec01c8445089603fc1698a6d0d6208b40478875052600942bc85730afe285c2c085cb03ca07ac15e800908da022417887c881ff00e44858843038227da041c04f03c200bc0fd80390932126c222844b055a0aac464894d007e03ac52589f304be05dc0d581a7010623d444988e114da04bc13487a510862902052c445088e06ba027c1fb088a111c1b3895f04ba232415680ff04ba2324027804b06ce25741b8836f01c213c44a983d9076e0f044ad8893031e0294110858e84d302f4061889310ea06ac1288077017202ba130c46d12b90786159820d03c222bc48582990a1a13fc15282b90f2d0976222844706ce092407f895c84930d9c13a836f043b0ce44a9420d8a1a13fc15186b083c322bc0958a0b03f6078401c890b03820a640f285b90b0216bc2e4820d057a040c0f9857308ee25720f9c445088e06bc4af411186ce055c1b8410383f602e410e890b03820444496832b020623d42c081f303ca2324155813715ee2532088c0c9017e0c9447a8893129a068c0dc41038b5a04442e4821d1216011c0fd832b11ea092444980bb10ea097429d801b04be0af41498299020622ba12fc2ad055623244a681370342045a12ec22d052a29ba124c32b11ea02e4124831f1299092628581a304a218bc51789c88223044410ec21d065224b210ec2b30a1a111422584ff14da1ac443a82a306560c7c05d88f5129a224c09e817183462822088c1e105720aec485820d14de08b4134892d02222554063887502460304449412380ee14ea088c445088e121c4ae846d08e6257c27887cc81ff0864276848081430b4c11681710111017e44980bb010a00d40bb800d014208740d3819d1192256c47a80e5024622bc051858f0b7603fc02f891c814701c422384491432028c4aa83b7077e16944a940ff804a16c408880ff127904462ce85050a1a111c27f81fb055a07a42be811106ce0fc41a8833712a5087607188e101ce03a445788c9005e00fc51640ff8bea03fc4858293046629ba0f9c1fb055a079202fc0a101c60214223844b008207c40ea828300be24f44968a2d033a053619788f48143125424d80a104c20a0c12e40a1912625340e38071017605dc050858f0b760034223844b03e624740a688c901d2039415788e1115e07940fd81f7127a17d4485414d912625340e380e3010a00fc0a688e1145a039c01788ae829b00fc4a68505092a158c00c814d0606191a0a6c14d05fa0c0c3a941c7888e112c1218249038d0286223844b014227f412181c783e624720c5c949052a244a08ec0bd01922232084c46d013d015e0c5817902f6220a00cc057038e0474084801905ee1dfc17587ee823b015c17a849b0a1a0b42084c1c700ae0bfc084805705ea0e5c18041098032015c17a84950936111c084800304b20b4c138856702390426084850d09fe0a82089c2af118900660478113038e015c17a810909361434222844b05a2)))) (q (q (q (ReplayFast.packedGroup 6 0x256c00188af06ee003c07f800901d62322007c411002e104a004c95b000622bc01784950932111c22483f101fe0fcc4648953007e04641b2831113e5001600188af005e06140c488c9112600fc1614003801e24f4004892d029a0024496800f127a004c001887501ae0024496800f127a04ac223844b037205dc0ce81a103462384464889312b6039c07f810d0b3e06fc2c8806703e2070c48e4003800a000c0b1816b11c223d401a819d037100d60078009125a24f4009c32512990026007893d088e112c004804f05022472004c005000605b447a4005801e24f407a820303fe24b4106890a8007004c4aa800f127a04ac00188c901ca014c07c8597000a16cc031400581ca00dc4aa800f127a04ac01384470892164c2cb85990afe0d9c1b8836b12a60d8c1f8810f055a083c48e400380262554007893d025603d4013850d088e13fc01f805b0006172c2cb80a1000a224c01a85790b5e017448582a5053220cc07c88e101c600340e481cd011221d4118892d0d36002415e81f304c102262258449005a08a202ec01312aa0284013805b001e24f40958005112600d42bc8a170006165c01f80f5092a126c222848f08961124018820d125a017414980f901c6001c073802311c201e443a8089045a03c44e7895d09ee247412d84e5048e1a3202ec00f01ea08344968035127a04ac013844508960aa456f81df123a2574116826c800b000c2cb803f001e24f40958005121600c416188e101ce0a5c07c40058006165c02e892d00262554050805b007e003c49e812b004e0a6441980f911c2001400682c30af200b42d788750462072202ec03f001e24f409580f5041a242c14c883301f22384071805d05850286007893d0172033406080c7019624b4449887511ea013c03b819f123a093c0574003802625542d9800300c703340608063125a224c48e809b841601c612789b68007009c009895500b6003c49e812b0afe00e448e800f127a111400182a912160a6431d400381ea143422384ff00060a9202dc36706ee0dac10e895680a7003c14b893c8027003c49e84450896004c47a80df00a60a4c14c890b153a0772029c00f01ea143427f82a30d2d004e007832b1279003e007892d00a60e54009400f80260384007805b155623d202dc09b002605ac0b78875157e2562007c09b001e165407a850d088a112c27f805b10ea00b403c8a6d12160a9c14d80a911ea04a407c80e301ca27cc01f88c880b7004c0078a17016a016c44980710142022202dc05b0136003c2ca803d00fe029447a812901f2038c07289f31192017602e81a5022d02d604d80c3017623d444980a58286066c504405b8026038404d805b018602ec47a8a211125016e1498acd1216004c1ce895d0402003c50b80a50112001c4ad805b1405029e128899e80b7016c0078595004e047c0a38139028603ec4ab8275119223d407f8185058e2ba2052c013014308b4052409b816a029c47a800f142e238404d887502c60284496814301ce004c2ca8495093203e4023812d02422b54371895711920e8c116838b07aa0ce41e4828d015a282205ac00f142e238404d887502c6028405a892c8143031405086e2816b029c47a82930153050c50140a791c2026c43a8013001e285c372822d014224b4052c21701c209fc278895e8137029404d405b8072016a052c01301b62aaa04dc8e101ce003c2ca88f515fe04a4249405b83aa2472009c09b125a004c029c32d11e9004e555809b125a075448e8013129a091424a849b04b2003c2d78063142e016c02980d701a221d444980a100e202240b188e102a6224c4aa84950932256c1e38193077a1be2009c0a50026035c0b988748027050c0ea891d013624b40fc800f0b5e018c01c8013004e0d140da88e10342068c4648893024229040e140a58286026c496800f0b5e075448e8063142e029443a80d7125a24744aa84950932126c0da81a31126096c4ad83c7048e0ef434440a581420224371807111c2224c0ce80d100150286222844b045a08c4544890a813704cc04d8893014e21d4038800f0b5e075448e80630072004c50b8027025202840b5890b03ee15f42d481b3030e25340bb80a502f6232451588e0814f112c2228a6d1216085c0ea891d001e16bc2ca80f50a1a13fc153829b046a08b429d807911c2039c0b280f9024217f4464409b801e16bc0ea891d00c6165401e80a71216026c47a8129015200b403b89f301c60a6c0b680f88153075448e800f0b5e018c053890b016a21d2053c03d042e003c50b8445089600c456681db14da0a4c116887502e61acc371812111c20b0c464409b81a6085c00785af03aa24740318013121607040fb809b04ee28e44a680a9014d02d611982348153009c0cd819f0152238446480e702420abc0cb40a78286282204dc91d121607dc0e08143042e08b450881c880c72554222844b019a0304063892d112621d45368123121608b411a401386ce029a007c1d50b36009c48e803900262324090810301aa15e400781a712a9003e007891d002623240908103004e00e42cd80d50af202e40728063048602e42cd85d707160dfc1c6895712a6257441b83f708b605dc04d835b016a224a007c91d002623240908103004e00e42cd80d50af202e40d3800f12a9069e06680cb125a04ce47a80dd842e) (ReplayFast.packedGroup 6 0x28c47440fb809e000c07d810102d6057c45680a311bd04060018ac3064203ec4a0804f018600940688331062a24fc01d80150bc6111422485ff0696019403583a30c420f3c116826b09c609fc49440ff91662a4447240fb8656013a075c86b162a21c202ec03f00b9038606480c310dd036e01d8039123d0346098812f128902d60fa89b704e502660658650811b005c3c34085892a12641e18b0a80ff2464089893a80e713c42b74071888e0dcc06d810908e61e8a027c00301a2026400184450892221c1a48aed120201c44758201005200f40198447089623e41bc807f147a23ec04288ef059e038406680730b62294445e80eb13e601dc1af8ab911da013c5374073819a014c46b85870bc601cc05a88fc80e711142248695069621a41d18073011902d61e783a3074e2a7c4344085947a23ec4808085010623c2042c07f007a1124225803311f20214063886900ee008c07588bd147a23ec04d80d30a0a142c223821713c60df447b82df08060fdc415408580e223ac04d88ed0382034c03f8a3d11f6240447c8379040200a401e803308961124042886900ee008c07180eb117a049c0cb82ad162223c2042c8ed0072240447c837911d6080401480b50af616dc04288f111da240410084451576186c16f8a8d11790216480837911d608044768039005202d42bd85b7010a070424d821713c60df447b8a4d1016090c55b8276816b28f447d81270c3622f203fc90111f20de445280b510d2031c07d807f025604b4478821f11f501fe03888eb013623b40e08039120208040148033088a11242bc8a1700fe235c0678ad480ff026c47680d3007a112c224807f0586008c45e80e3032e0abc05388f281f702d44808071092a126c222848f088e0b3c27b835f04761d140848748819f0e8c1a540b5914a02d409680fa816b00f4224844b006601dc01180e3019e229447c890100e223ac100844501fe0334477809b11da0704080824304a2040c16188d7022e046407c85930b02293405a411985261e7c4b8411782ce2abc47e410391e623ac04d88ed0382038c03b80cf114a126c28684ff117a0abc08582a705a2164c2d6829b046a03e4171876e8203026c476803d0892112c01980770046033c45288eb0a16143427f8b0b015e2a7c1d888fd020222f4079899f054e23cc14d8175055e1a42080c4950932111c08a852481ff2a7c480807111d6080401488f906f203fc2bf85eb0afa178c1d183b1147a23f44528379088a111c47d83e9079e162420a40ff888a00ec05a40fb947a23ea070c8f101062402038c90100e223c451e88fb010714e404f407192022bb447c84450896084c5668b1503b60a4c4528a3d11f604b4070807107622a7a038c027045a0de424d848f10d208f406381730d66020c03888ec81c323ec4528901092a1264222848f089623f440583e902ea0ed43638a6d1609037e285850d033e066c07940db888e1dd41b9405f80be027a04cc003088e02641db89e50bfe0e1405040d18eee17fa052c877077e21f204cc0a50006034404c8445016b2aec47b4099800611142248099070a037c05a83470746038443b858d02ee036a070c44508920e141a3844713ca0f441d180b501be036c0bb858d08fa1b2c43f4099888a112400183490132125424c80e1078a259c222844701fd034605280990006125424c8445088e0d3c06880fb15da0f144b780ff8d7a1aec23686c081f7112429f40db81b606da077c445088e03ba07ac36d161103be277898e81a30d3c0528099092a12641e583c501a2000c1a7844508920d2422386bd088a1aec24a848f12020b7c23586bf050613da073c7511585034600180a509320d3c24a809907960f145638a3d0a0a142c1fe80d101aa1ada070c4950932111c1e389e481b701a42ff40a5814a2b1a05ac44508920e1419f40a5814a036c2858003093202d421140db8006036c16485fe81b7026400184950932111c19083c713ca036c050c0a112da0eec4b240db800628f422389e50a1614141fe80d101aa1ff206bc46d1005035646880d507e60fd446540d592c60fe446740d1826e2992052c0a50006229456180b502e621a205ac445089201e41d889df155d02a601f80ef0111029600180a381da17fc034810081430ef41df896080cf00f45274063875e10da02fc445088e20f202ec0eb13e5016e16582af0d49013e14989b8806b13ac23e400f875e025a001c4990a16000c2114005827a2c02001c95b000a003c4ab804f000622bc282850b0a1a13fc0e88abf10ea014c449803500ce2a42029c03d04cd013e1f883f30026254a01ac95b088e112401a86370ffa0d941df8952806b02644ad8003115e00bc24a8499076e0f241bf801312ee285447a8189014617b421f4013888e11240eb400f800622bc004c5050a16143427f804e800b1414285850d09fe074400988f512aa256c00188af005e03b43e189570262002400785e90b161664002803f058627cc449806f143100164ad8005000622bc07685050a162324200803515c1004e4aa895b000622bc28284950932142c2238449027a06e40df817700ca03445648893078e23841de83610026254c20388c907f21ff2027c7c303a100d632d87130112099c02f8874802725544ad8003115e00bc24a8499007e0b0c0cc8893078e0ef4387400f92aa)) (q (ReplayFast.packedGroup 6 0xbe000805110ee0ccc029886310fa06141fc8af30c0900a60618003002a201c013887f017a218404d886d00a221dc22d802f007a0b0c014402f800211142238031006619b2014c0030186005405e8861013621b4403802710fe014443b845b007a0004282850b09361434222844710ce00a4017813505ae1f8c165887303562a6c1fe887d051605fc108871d0067113443540298186000c00a80bd10c2201c05c886710c6057404d886d004e21fc24d850d09fe0b5c014801b006621cc0d58a2710fa083415086b502fe19e2019c447059605f43f1867b08b602ac01988768053026c436802710fe00f4223802910e60b2c0be863d0fc619ec4f9845b022a004c43b4003802a032c05c803b013200f403b809b1242017402d800300520c8c4a7405b88961114536890f103a22cc11a822d1605000e065803b119a0054000844b088a29b44878003089a25bc04c809b124200f4016807713e602e4285849b0a1a239416b80f302c2019402d894e80cb086401685050a16111c2248251010a2b144d6814108010176065803b0002112c00a844514da243c001844d12de026404d8921038200f4016807713e6038c02380490172141424d850d088e16b42d9859700ba23340858069055a253c4a082510c16267c059862305ae2a1a02ec02d00b9000e065844b002a1114536803b121e026404d8921038200f4016807713e6038c0238003129e01942d685b30b2e01a4466805d8152017440788b3053603e2034c047009202e4157810a80cb070402481cb045a14ea001c0150006085c065844b088a29b401d890f0132026c49081c1007a00b403b89f301c6011c02480b90a16143412880291472267c0578085119a03cc116817713c6072c4b683810b5a25ac2cc83f50219000e01d80cb000500ee00a8283017a00ec0348065112a000400a8027113a112c2228a6d11121134445845b00de085c225844514da143427f8a7a80df226444e8445088e223c036c53910a501a605e803b00ca22540008015004e2274225844514da2224226802d0172111c1c5806911060a0c445845b0cde283444782ad0f8901a61c58069000202f401d8065112a0ccc00a8027113a112c2228a6d1112113401680b9007e04ec506806d111e082c445845b00de174c0e983a315a101be0e0804b009216dc2da85c103d21e9c15b847880d300ec032849509320f22012c04700960092032c015017a00ec009837f006627341ed84f1113d01461e08032807700ec027cabf15850136000833b02a2116c19a403b80ee126428580358482109a019c44708921692014c1ab04a202ba013c38d01dd0096086859f0bb20d5200ac0c901960474070893100ee00541208934802b10ac064811d01c2142c00a89cb1515005621584990a160c8c49581a9084d001e22284470069000e19589408003000c51e8003088a11241a4800101060094000800703fa0054041804f004e07540414027804e013402481f5088a112c454820510da09cc460816b159a076c149822d0d6616142d388db036606040c1888b0052246a013c04d009207d4222844b03aa22a44368273159a076c149822d040a05ac35985a703660754191891b02ee126c28684470896093451582d711b60c5c0bd82511115001e00a8001009a01240fa8083009e126c222848f089622e40038acd03b60a4c116816d004e21fc11e86b30b4e06cc191895114ee234c1c38181113a00a606980a6804f020c0008025800e11142258a6d03aa081200ac00101062c54003c1d504e50006041800315860c84198804f088a1124000896b000e1a5409f887b1522239c0a5861b119d001e000806f12c6020c058804f00062b0c190896b019625cc1988445089205a445a8027002a15e42c3859506960e8c1d8800710f5000600184450892033c0018ac30642013c0518ac300060c841988083007601bc00080b1009e04c4159806901160094019857900a2285c2e6802900ca22c440688e280cb0c840688b15027e17fc07f8a9100ca01ac1e783bb11b2221427184e511ba09fc04d827d045a236c121847081a322cc1dc88b6806702c402781310566009402885cd0065022e3a8800280d32b0c00183210662020c03780b1009e04c42228449004e15e40288a170b2a173400386950067000c190887910ee29c443e40078106013c001816b0116001c07c8293107217fa000c0b1009e04c41598003064200cc22284490bfe0d2c02c80690762201c012857900a2285c2e683cd12c221e401480ff11ca05ac04585ab0002225c1fb82c3119900a60af8aa0804b009c014802501d6218a058c1d501b5028e05c8099100e01dc557406f862a000a01dc003088a2aec027800315860c844b780cb02620cc4222844912ce00ec068887f004a028c2bc80510afa285c2e685a9036605dc2ff834b00ca0e8c04585ab079a01bc44e83b70161034607380028107000c5618445089203d406880830d2a21fa041c003158603d4068844508920d2c1d8887b010621c207ac49b088a123c223844b03ea03d4103820103fa242448c899303b503d60fa8447089625240fd81f11249034602780d100062b0c190833101f625cc4b780a31292013c06180250006111422485ff06962aec032806b0746259c01d80f50c42178c56c822d079e138c13f40a3809e000c0b5815f1172) (ReplayFast.packedGroup 6 0x5543228010805f142c282850d005e0742022c00106760112029c2e90f0d007602f801c80a309441eb404f813e005c3f840298052027a026c48f093608fa025caa30bc101261668510808f000411b886f126e00cc4834035824a00d2022c48f09320eca020c6810d260b7433f403d8e0206c434b403b87ee2c343d7807c806b04ac097897e806708cc2268738806303c400a4011802206ea017c01102a500b6008828e801b08040064029802e03da012c24b054d008e12582a28037092c03d401584960a82008c2850cc9003622685a303a5002e0f686c4800b08ac21b40038006002c45e80050172003446680c111062a7c1b481bf027a0042006c003001622f40028ac3075e29a404784368017001405c84990a16209400580b9037e0014006800b017200440498ac680230154286802d0a1602444f980f3029e06e2006c00b156203b4563400b800a000c285849b0a1a1114225800d0046004447c80c1019a221c477809b001629b407982d7002a1b241ae826f0ede0b9434840118006008c46b80e9000a1264285801b0006235c002802d0172000419d84450896002c4438057017e01d44778a6d004e23ac16a82830022010c009837f12ee06b4506826f0e090046000800311ee0ccc4808045009200ac47682df038200442b885d10b720d5c04e81e68047000c0028023009e23e2011c0050006011c02480b9088a112c012400d800a000c023804901721114225800d004623e4012c0c1019a221c477800b00a629b405381028047001405c800d0126023c0018001157e23f401180ed114a0fb40ba86cc8047000c22380890016016402080430ce2221c16f80bf01de23ba006c0050006000419d8445091e112c27f800d0046002c44380bf11de29b401382d5004a023c04b83af0a9d009646b8057088a06b438f4023801a001424c850b0037006c01a400d80060014285850d088a112c47c80c1019a221c477809b00160da453680f3011e003400ac50d09fe0a8407e8ad2801b1b24137835d0ef1002e016844b0892019a002c00b018a008c01789770026001449788c3018a24cc1fb80bb111a1414285850d09fe005406280bb111a000c47780b900020cec45583070d86058c04388dd0682066c1db89d6800b00bc01189770026002c05d80030172000419d8445088e009c002800d0506037445e888711f6240447682df11ee0abc1fb88f310620944189899f162a0d4c369400d800a002c05d80030172003404d8aab110d0036002802f004e008c4bb80130006011c02580490002009406e88fb11da0b7c47b833307ee0d6457a85db001a206a012c02f004e008c4bb8013088e07bc06a87ba800b00bc013802312ee004c00580bb00060a0c0128005006623c2002c283004e25dc0098031000a00a2019c44711f6240416f85390f9d00c6169808f004e25dc00980730dd203543de40258506009c4bb801304de00cc01e802505a6023c03988d5055a249a012c445088e00c446788d303de00940364031807600c201ec283111e05c403f403b80020cec22282ad123e249419a83f70a7220d2019c283004e04f44bb820d002600a401980010a1a111427f88cf11a6228445f88c5004a056a019c031006600ec49282ad129100ee06a878480670004222829107d6005c45c8afd089a20d2018c945055a248a014c001088a111c0198291006229f401489728067143427f82a5088a111c3da87b70ee20134375403180020fac00b8afd0f7900be011800b018a02ec06380030172000428684ff11f2233444b893112d6026c490803112820ab4017813d1166083415283eb121e0a643b8402f92d6233428284950a16126c28681bd0346066c4b684010ac600bc4a74031813624844b588cd0a0a1254285849b0a1a050c1cc81bd129e066c157896d0802158c017c2d907ea1eac17e80188047002c01180c7000623e406284fb126100a622687c4804702e45148022804b000419d844d066a2b5c15688be8047002c06280bb0006221c47780510006009c04d82df120223dc01e88bd071602e4000833b0a0a142c222844711fe101c1fc88310cba0c4c5068211041a0504145400b804a002c43b8865000621a4282850b088e1124017840100520e041b0802310c202fc27d886e8047010c00188690a0a125424d850d089611240d1819b01be02ac056887305b2158c0118649003100be43e8505092a12642868447089213fc0098365066e0f1c270806b0702068c4db887b10e621b41fa82af0f7100a60018869027a02e40df4025801621dc0018869017214142858025028a1002012c5050a1a111c27f8419066d002e4328001066600a443180e510fa0fe40178ac7001621840c783bf0049002e1fc80010666000c4348047009602e455a89d7076e00941aa81910ba221cc2d08255021e21b4156800b10e100be1fc800106660d3c00188690a0a142c28684ff02ee0094052839b10c100a6432803100020ccc432802910f20304430805310ce03a443e83b9031a0092014c02910c202fc437887d004e21fc430834f0a0a125424c850b088a111c1df840707921ffc06b880080531414285850d09fe005602981d08007012c00080c3017a0054001880710c2009c04d887f10da014443b833308b600a4432802f10ce03a40bc803306b21ebc570403380a221dc018c3f910f9))) (q (q (ReplayFast.packedGroup 5 0x125424c8445088e06bc013815707060f0c282850b07fa12542ae80190022016a001c003002206e2001c003011e002c0078005000d002e0028495091e13dc02f8937065a2402004c009000100160008003001600c409f800480172bac0e74005800212642858074800700bc0018005000f000402e8445008d00160018077000e01aa001c265000300bc0008055001500060028445089629b4286802500022c0c02b849b0a1a0b5c0204001800a11142258a6d00461434012842b011e0b0435a8069000a11142258a6d0a1a00940478039004600a413882c10d6a02d4223849b0c32000419d8111045a00ac02b801107120364054803d006a0e8c0018037120223ac0068578805315bc00e40238a1a00942228447035e019c0144005893611142478005004608f40308046804700140118061011e019424a848f00d9008e002803b0a1a008c02c86b50936123c11c8495001e13dc0388937122622e4117816d0d0500ee0028065092a123c01d8061011e01b601c807c8077001424a849b0a1a123c11c8025001e13dc01d82d700ae1b2c53182da807701e4036400580ca001c002804500de10da002c065000e142c2228447089601ec0788215011e120c1c78383000a004401d407b86861414285849b0a1a13fc53f81d080cb01dc0328039050e01ea032c495091e13e400e4063891e13fc031404f80020cec04f8065069a013a034c6b104c6111422386a10d3e1a6434d8691023601a4138868680c7023c031854a80d3143400a86cb031601a203ec4f70add016624d848f0472000419d844500b101862868445089601840ef407b892a123c27a8afa80df023c03781ce80ef111c222829f08f900ce58a803280eb2a44214406f8a1a111422580f1004a2baa030c061004501b624d8acd15f2183a017c4ff005d01ae022843680d3111422386990d361a8456d82e10d3900ce0268001088a25ec44080331229019e45d829b1229019600084450f0e0e443c0405991d60b541c98738808f0164196804680c7085c27885e080b30134000844500b10186000833b091e112c10981d880bb2c540e7405b85f225e2018c50d088a112c047803080b323ac4348033120100be01781b88077142c28280a90802000419d8495093211143fd83c301aa2a2c414865b10121ff419e80890142038c44b889b112a220c01d88988073018c047800e801b16bc2c1800c806f00e401b88c080af203c46b81651149005e04f801716250156583886902e62292016c107020a01845724029811a027a00fc107020a29ac00f4011801600b40088028805b0b9c0148155044a07b416b8659005900460aa89f905da) (ReplayFast.packedGroup 3 0x1f74144824b044e1a8c16b8a310f66005c40c81490e221b1400d81b1038a065440480210bf6204c3f8809510220bb40ac8734800300042ac80488003126428584230002010c01f85050a16094c13d80d50cb5000600180010a0a125424c850d000a001c04782d30012018c2788015003e004c13c856d009601442b140098006001c04782d3000214340048015005a0114027400980062c440004007800a000c0398309000a000c0148569088a112c138800714da01aa003c505092a158c000849b0a1a013440e801105ae0c5a002c0050012000400580390066001a005c495091e13cc00e40078dd2027a002c0090006)) (q (ReplayFast.packedGroup 1 0x14c12589a113f2020454b841f0001000e00180110e21000e36281770aa2000c05b87dd05d20bb43c3852d0e69000e00180530d89000e12b809f016e) (ReplayFast.packedGroup 0 0x3da2c5c12b80b70fba089400188190d8a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17188 : (runProg 6 (evenMask 217) (s17188,get4 s17188 0) p17188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h78 h91 h96 h106 h109 h111 h112 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s17188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5720,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u4 Z986 4),(R Z2238 u111 111),Z3799⟩,⟨⟨(R u65 Z219 65),(R Z6026 u64 64),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1235,Z2715,(R Z4754 u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6342,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u32 Z1559 32),(R u121 Z2933 121),(R (R Z4945 u48 48) u112 112)⟩,⟨⟨Z710,Z7123,Z710,Z710⟩,(R u68 Z1853 68),Z3357,(R (R Z5356 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5780 u106 106) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u53 Z1038 53),(R u109 Z2330 109),Z3866⟩,⟨⟨Z302,Z6102,Z302,Z302⟩,(R Z1336 u94 94),(R u53 Z2754 53),(R Z4797 u78 78)⟩,⟨⟨(R u4 Z548 4),Z6426,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 (R u30 Z1608 30) 32),Z2999,Z5050⟩,⟨⟨Z737,Z7477,Z737,Z737⟩,(R u117 (R u109 Z1917 109) 117),Z3430,(R Z5405 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5841 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1128 u94 94),(R u57 (R u53 Z2512 53) 57),(R (R (R Z4024 u48 48) u78 78) u112 112)⟩,⟨⟨(R u4 Z341 4),Z6182,(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u53 Z2807 53),(R (R Z4856 u78 78) u124 124)⟩,⟨⟨(R u68 Z587 68),Z6510,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1734,(R u57 (R u53 Z3110 53) 57),(R (R Z5176 u48 48) u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z7729 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2010,Z3550,(R (R (R Z5492 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5954,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1181,Z2660,(R (R Z4658 u48 48) u112 112)⟩,⟨⟨(R u68 Z379 68),Z6262,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 (R u30 Z1504 30) 32),(R u117 Z2848 117),(R Z4889 u78 78)⟩,⟨⟨(R u30 Z655 30),Z6630,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1814,(R (R Z3261 u111 111) u125 125),(R Z5255 u124 124)⟩,⟨Z917,(R u121 Z2123 121),Z3677,(R (R Z5566 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u68 Z999 68),Z2242,Z3828⟩,⟨⟨Z249,Z6046,Z249,Z249⟩,(R u121 Z1268 121),(R u53 Z2721 53),(R Z4773 u78 78)⟩,⟨⟨Z512,Z6358,Z512,Z512⟩,(R u32 Z1563 32),(R u121 Z2938 121),(R (R Z4972 u48 48) u112 112)⟩,⟨⟨Z714,Z7243,Z714,Z714⟩,(R u68 Z1860 68),Z3376,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5796 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u117 Z1067 117),(R (R (R u109 Z2347 109) u111 111) u125 125),Z3875⟩,⟨⟨Z321,Z6118,Z321,Z321⟩,(R Z1340 u94 94),(R u53 Z2759 53),(R (R Z4812 u78 78) u91 91)⟩,⟨⟨(R u4 Z557 4),Z6450,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u32 (R u30 Z1617 30) 32),(R u57 Z3003 57),(R (R Z5081 u48 48) u112 112)⟩,⟨⟨Z745,(R Z7482 u64 64),Z745,Z745⟩,Z1949,Z3471,Z5417⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1146,(R u121 (R u117 Z2550 117) 121),Z4198⟩,⟨⟨(R u4 Z351 4),Z6202,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1447,(R u53 Z2817 53),(R (R Z4863 u78 78) u106 106)⟩,⟨⟨Z599,Z6526,Z599,Z599⟩,(R Z1762 u106 106),(R Z3179 u64 64),Z5183⟩,⟨Z885,(R Z2029 u111 111),Z3581,(R Z5497 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5970,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1196 32),Z2666,(R (R Z4666 u48 48) u112 112)⟩,⟨⟨(R u1 Z398 1),Z6286,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 (R u30 Z1512 30) 32),Z2894,(R Z4894 u78 78)⟩,⟨⟨(R u30 Z660 30),(R Z6650 u64 64),(R u30 Z660 30),(R u30 Z660 30)⟩,(R u4 Z1822 4),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z5295 u48 48) u112 112) u124 124)⟩,⟨Z941,Z2149,Z3725,(R (R Z5570 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5768 u48 48) u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u68 Z1008 68),(R Z2264 u48 48),Z3835⟩,⟨⟨Z264,Z6066,Z264,Z264⟩,(R u121 Z1280 121),(R u117 Z2740 117),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨Z518,Z6382,Z518,Z518⟩,Z1594,(R (R u121 Z2945 121) u125 125),(R (R (R Z5014 u48 48) u106 106) u112 112)⟩,⟨⟨Z724,Z7414,Z724,Z724⟩,Z1871,Z3386,(R (R Z5397 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5802,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1088,Z2367,Z3882⟩,⟨⟨Z329,Z6142,Z329,Z329⟩,Z1363,(R u117 Z2782 117),(R Z4843 u78 78)⟩,⟨⟨(R u4 Z564 4),Z6470,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R u32 Z1631 32) u64 64),(R u57 Z3014 57),(R (R Z5108 u48 48) u112 112)⟩,⟨⟨(R u32 Z761 32),Z7634,(R u32 Z761 32),(R u32 Z761 32)⟩,Z1968,Z3491,(R (R (R Z5447 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5852 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1163,Z2582,Z4291⟩,⟨⟨(R u68 Z365 68),(R Z6222 u111 111),(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R Z1495 u94 94) u125 125),(R u117 Z2833 117),(R (R (R Z4869 u48 48) u78 78) u112 112)⟩,⟨⟨Z639,Z6594,Z639,Z639⟩,Z1773,Z3211,(R Z5205 u124 124)⟩,⟨Z895,Z2059,Z3633,(R Z5502 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5986,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1212,Z2672,Z4704⟩,⟨⟨(R u65 Z431 65),Z6306,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u32 (R u30 Z1516 30) 32),Z2905,(R Z4900 u78 78)⟩,⟨⟨(R u30 Z666 30),(R Z6678 u111 111),(R u30 Z666 30),(R u30 Z666 30)⟩,(R u4 Z1831 4),Z3319,(R (R Z5317 u91 91) u106 106)⟩,⟨(R Z967 u91 91),Z2189,Z3763,(R (R (R Z5665 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u68 Z1015 68),(R (R (R Z2291 u106 106) u112 112) u124 124),Z3860⟩,⟨⟨Z281,Z6082,Z281,Z281⟩,Z1302,(R u117 Z2747 117),(R Z4793 u78 78)⟩,⟨⟨Z541,Z6406,Z541,Z541⟩,(R (R Z1601 u91 91) u96 96),(R u57 Z2954 57),(R (R Z5040 u48 48) u112 112)⟩,⟨⟨Z732,Z7440,Z732,Z732⟩,(R u117 Z1909 117),Z3422,(R (R Z5401 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5808 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1124 u94 94),Z2418,Z3886⟩,⟨⟨Z334,Z6162,Z334,Z334⟩,(R u32 Z1401 32),(R u117 Z2787 117),(R (R (R Z4852 u48 48) u78 78) u112 112)⟩,⟨⟨(R u68 Z580 68),(R Z6490 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u65 Z1703 65),Z3072,(R (R Z5172 u48 48) u112 112)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z7687 u64 64),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,Z1982,Z3500,(R (R (R Z5474 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5861 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1177,Z2611,(R (R (R Z4564 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z372 68),Z6238,(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1499 u125 125),(R u117 Z2843 117),(R (R (R Z4885 u48 48) u78 78) u112 112)⟩,⟨⟨(R u109 Z645 109),Z6614,(R u109 Z645 109),(R u109 Z645 109)⟩,Z1789,Z3244,(R Z5221 u91 91)⟩,⟨Z911,(R Z2081 u112 112),Z3647,(R (R Z5525 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6006,(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1230 u96 96),Z2690,(R Z4735 u78 78)⟩,⟨⟨Z461,Z6326,Z461,Z461⟩,(R u32 Z1555 32),Z2909,Z4926⟩,⟨⟨Z706,(R (R Z6706 u64 64) u111 111),Z706,Z706⟩,(R u4 Z1837 4),Z3351,(R Z5325 u91 91)⟩,⟨(R u4 Z976 4),Z2207,Z3780,(R Z5699 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5722 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u4 Z987 4),Z2239,Z3806⟩,⟨⟨Z225,Z6034,Z225,Z225⟩,(R u57 Z1239 57),(R Z2716 u124 124),(R (R (R Z4761 u48 48) u78 78) u112 112)⟩,⟨⟨(R Z490 u106 106),(R Z6346 u64 64),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u32 Z1560 32),(R u121 Z2934 121),(R (R (R Z4959 u48 48) u91 91) u112 112)⟩,⟨⟨Z711,(R Z7127 u64 64),Z711,Z711⟩,(R u68 Z1854 68),Z3359,(R (R Z5366 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5782 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u117 Z1053 117),(R (R (R u109 Z2342 109) u111 111) u125 125),Z3868⟩,⟨⟨Z303,Z6106,Z303,Z303⟩,(R Z1337 u94 94),(R u53 Z2755 53),(R Z4798 u78 78)⟩,⟨⟨(R u4 Z551 4),Z6430,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u32 (R u30 Z1609 30) 32),(R u57 Z3000 57),Z5056⟩,⟨⟨Z739,(R Z7478 u64 64),Z739,Z739⟩,Z1924,Z3441,Z5408⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5843 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1129,(R u57 (R u53 Z2518 53) 57),(R Z4048 u78 78)⟩,⟨⟨(R u4 Z345 4),Z6186,(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u53 Z2808 53),(R (R Z4859 u78 78) u106 106)⟩,⟨⟨(R u68 Z589 68),Z6513,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1735,(R u57 (R u53 Z3116 53) 57),(R (R Z5177 u48 48) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z7731 u64 64) u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2024 u111 111),Z3574,(R (R (R Z5493 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5958,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1182,Z2661,(R (R Z4660 u48 48) u112 112)⟩,⟨⟨Z387,Z6266,Z387,Z387⟩,(R u30 Z1508 30),Z2859,(R Z4890 u78 78)⟩,⟨⟨Z657,Z6634,Z657,Z657⟩,Z1815,(R (R Z3263 u111 111) u125 125),Z5259⟩,⟨Z935,(R u121 Z2125 121),Z3691,(R (R Z5567 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5755 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u68 Z1002 68),Z2245,Z3829⟩,⟨⟨Z250,Z6050,Z250,Z250⟩,(R u121 Z1270 121),(R u53 Z2736 53),(R (R (R Z4777 u48 48) u78 78) u112 112)⟩,⟨⟨Z514,Z6370,Z514,Z514⟩,Z1566,(R u121 Z2942 121),Z4977⟩,⟨⟨Z716,Z7283,Z716,Z716⟩,(R u68 Z1862 68),Z3382,(R (R Z5379 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5797 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u117 Z1069 117),Z2348,Z3876⟩,⟨⟨Z322,Z6122,Z322,Z322⟩,Z1346,(R u53 Z2761 53),(R (R (R Z4819 u48 48) u78 78) u112 112)⟩,⟨⟨(R u4 Z560 4),Z6458,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u32 (R u30 Z1618 30) 32),(R u57 Z3010 57),Z5087⟩,⟨⟨Z748,(R Z7485 u64 64),Z748,Z748⟩,Z1961,Z3472,(R Z5422 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5848 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1151,(R u121 (R u117 Z2551 117) 121),Z4250⟩,⟨⟨(R u4 Z352 4),Z6206,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u30 Z1450 30),(R u53 Z2819 53),(R (R Z4864 u78 78) u106 106)⟩,⟨⟨(R Z621 u45 45),(R Z6530 u64 64),(R Z621 u45 45),(R Z621 u45 45)⟩,(R Z1763 u106 106),(R (R Z3206 u94 94) u125 125),Z5186⟩,⟨Z887,Z2030,Z3585,(R Z5498 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5974,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u32 Z1197 32),Z2667,(R (R Z4668 u48 48) u112 112)⟩,⟨⟨(R u65 Z415 65),Z6294,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 (R u30 Z1513 30) 32),Z2902,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨Z663,Z6654,Z663,Z663⟩,(R u4 Z1825 4),(R (R Z3314 u96 96) u112 112),(R (R Z5296 u48 48) u112 112)⟩,⟨Z942,Z2151,Z3729,(R (R Z5571 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u68 Z1010 68),(R Z2267 u48 48),Z3854⟩,⟨⟨(R Z275 u78 78),Z6070,(R Z275 u78 78),(R Z275 u78 78)⟩,Z1288,(R u117 Z2741 117),(R Z4785 u78 78)⟩,⟨⟨Z523,Z6394,Z523,Z523⟩,Z1595,(R u57 Z2948 57),(R (R Z5022 u48 48) u112 112)⟩,⟨⟨Z725,Z7423,Z725,Z725⟩,(R u53 Z1874 53),Z3412,(R (R Z5398 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u30 Z1093 30),Z2368,Z3883⟩,⟨⟨Z330,Z6146,Z330,Z330⟩,Z1394,(R u117 Z2783 117),(R Z4844 u78 78)⟩,⟨⟨(R u4 Z566 4),Z6474,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u1 Z1663 1),(R u121 Z3036 121),Z5114⟩,⟨⟨(R Z780 u48 48),(R Z7642 u64 64),(R Z780 u48 48),(R Z780 u48 48)⟩,Z1973,Z3493,(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5854 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1164,Z2585,(R Z4366 u91 91)⟩,⟨⟨(R u68 Z366 68),Z6226,(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R Z1496 u94 94) u125 125),(R u117 Z2834 117),(R Z4871 u78 78)⟩,⟨⟨(R u109 Z640 109),Z6602,(R u109 Z640 109),(R u109 Z640 109)⟩,Z1782,(R Z3233 u64 64),(R Z5208 u91 91)⟩,⟨Z897,(R Z2077 u112 112),Z3639,(R Z5505 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5994,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1221,Z2677,Z4706⟩,⟨⟨Z436,Z6314,Z436,Z436⟩,(R u30 Z1518 30),Z2906,(R (R Z4902 u78 78) u124 124)⟩,⟨⟨(R u30 Z669 30),Z6682,(R u30 Z669 30),(R u30 Z669 30)⟩,(R u4 Z1833 4),Z3327,(R (R (R Z5320 u48 48) u91 91) u112 112)⟩,⟨(R Z969 u91 91),Z2194,Z3775,(R (R Z5673 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5774 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u68 Z1016 68),(R (R Z2293 u112 112) u124 124),Z3861⟩,⟨⟨Z289,(R Z6090 u111 111),Z289,Z289⟩,(R u30 Z1305 30),(R u117 Z2748 117),(R Z4794 u78 78)⟩,⟨⟨(R Z544 u91 91),Z6414,(R Z544 u91 91),(R Z544 u91 91)⟩,(R (R Z1602 u91 91) u96 96),(R u121 Z2977 121),(R (R Z5041 u48 48) u112 112)⟩,⟨⟨Z733,(R Z7443 u64 64),Z733,Z733⟩,(R u117 (R u109 Z1911 109) 117),Z3424,(R (R Z5402 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5838 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1125,Z2420,(R Z3987 u78 78)⟩,⟨⟨(R u4 Z335 4),(R Z6166 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u32 Z1407 32),(R u117 Z2788 117),(R Z4853 u78 78)⟩,⟨⟨(R u68 Z581 68),Z6498,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1712,(R Z3073 u64 64),(R (R Z5173 u48 48) u112 112)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z7700,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,Z1984,Z3501,(R Z5476 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5865,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1178,Z2623,(R (R Z4596 u48 48) u112 112)⟩,⟨⟨(R u68 Z373 68),Z6242,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 (R u30 Z1501 30) 32),(R u117 Z2845 117),(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124)⟩,⟨⟨(R Z646 u78 78),(R Z6618 u111 111),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1790,Z3246,(R (R Z5228 u48 48) u112 112)⟩,⟨Z913,(R Z2082 u112 112),Z3649,(R (R Z5535 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6010,(R u65 Z207 65),(R u65 Z207 65)⟩,(R Z1232 u96 96),Z2693,(R Z4737 u78 78)⟩,⟨⟨Z462,Z6330,Z462,Z462⟩,(R u32 Z1556 32),(R u57 Z2929 57),(R (R Z4930 u48 48) u112 112)⟩,⟨⟨Z707,(R Z6710 u64 64),Z707,Z707⟩,(R u4 Z1838 4),Z3352,(R Z5326 u91 91)⟩,⟨(R u4 Z978 4),Z2224,Z3782,(R Z5708 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5735 u48 48) u112 112) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u4 Z989 4),(R Z2240 u111 111),Z3823⟩,⟨⟨Z228,Z6038,Z228,Z228⟩,(R u57 Z1242 57),(R Z2717 u124 124),(R Z4767 u78 78)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6350,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u32 Z1561 32),(R u121 Z2936 121),(R Z4960 u91 91)⟩,⟨⟨Z712,Z7197,Z712,Z712⟩,(R u68 Z1857 68),Z3373,(R Z5373 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5783 u106 106) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u117 Z1058 117),(R (R (R u109 Z2345 109) u111 111) u125 125),Z3873⟩,⟨⟨Z306,Z6110,Z306,Z306⟩,Z1338,(R u53 Z2756 53),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R u4 Z554 4),Z6442,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u32 Z1611 32),(R u57 Z3001 57),(R (R Z5066 u48 48) u112 112)⟩,⟨⟨Z742,Z7479,Z742,Z742⟩,Z1937,Z3465,(R Z5409 u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,Z1134,(R u121 (R u117 Z2538 117) 121),(R (R Z4164 u48 48) u112 112)⟩,⟨⟨(R u4 Z346 4),Z6190,(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u53 Z2809 53),(R (R (R (R Z4861 u48 48) u78 78) u106 106) u112 112)⟩,⟨⟨(R u68 Z590 68),Z6514,(R u68 Z590 68),(R u68 Z590 68)⟩,(R Z1760 u106 106),(R u57 (R u53 Z3123 53) 57),Z5179⟩,⟨⟨Z864,(R Z7790 u64 64),Z864,Z864⟩,Z2026,Z3575,(R Z5494 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5962,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u32 Z1184 32),Z2663,(R (R (R Z4662 u48 48) u112 112) u124 124)⟩,⟨⟨(R u1 Z389 1),Z6270,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u30 Z1510 30),Z2878,(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R u30 Z658 30),(R Z6642 u111 111),(R u30 Z658 30),(R u30 Z658 30)⟩,Z1817,Z3292,(R (R Z5261 u48 48) u112 112)⟩,⟨Z938,(R u121 (R u109 Z2126 109) 121),Z3696,(R (R Z5568 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5756 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u68 Z1004 68),Z2256,Z3830⟩,⟨⟨Z251,Z6054,Z251,Z251⟩,(R u121 Z1271 121),(R u117 Z2737 117),(R Z4780 u78 78)⟩,⟨⟨Z515,Z6374,Z515,Z515⟩,Z1572,(R u121 Z2943 121),(R (R Z4995 u48 48) u112 112)⟩,⟨⟨Z718,(R Z7286 u64 64),Z718,Z718⟩,(R u68 Z1863 68),Z3384,(R Z5381 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5798 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1076,Z2365,Z3880⟩,⟨⟨Z327,Z6126,Z327,Z327⟩,Z1349,(R u53 Z2763 53),(R Z4825 u78 78)⟩,⟨⟨(R u4 Z561 4),Z6462,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 (R u30 Z1620 30) 32),(R u57 Z3012 57),(R (R (R Z5095 u48 48) u91 91) u112 112)⟩,⟨⟨(R Z753 u111 111),(R Z7488 u64 64),(R Z753 u111 111),(R Z753 u111 111)⟩,Z1963,Z3488,(R (R (R Z5424 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1160,Z2576,Z4252⟩,⟨⟨(R u4 Z353 4),Z6210,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1485,(R u53 Z2820 53),(R (R Z4866 u78 78) u106 106)⟩,⟨⟨Z637,Z6570,Z637,Z637⟩,(R Z1764 u106 106),(R (R Z3207 u94 94) u125 125),(R Z5191 u124 124)⟩,⟨Z888,(R Z2052 u48 48),Z3613,(R Z5499 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5978,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1205,Z2668,Z4674⟩,⟨⟨(R u65 Z418 65),Z6298,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 (R u30 Z1514 30) 32),Z2903,(R Z4897 u78 78)⟩,⟨⟨(R u30 Z664 30),(R Z6662 u111 111),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u4 Z1827 4),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z5311 u124 124)⟩,⟨(R Z964 u91 91),Z2154,Z3754,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u68 Z1012 68),(R Z2268 u48 48),Z3858⟩,⟨⟨(R Z276 u78 78),Z6074,(R Z276 u78 78),(R Z276 u78 78)⟩,(R u30 Z1299 30),(R u117 Z2742 117),(R (R Z4789 u78 78) u106 106)⟩,⟨⟨Z532,(R Z6398 u64 64),Z532,Z532⟩,Z1599,(R u57 Z2949 57),(R (R Z5038 u48 48) u112 112)⟩,⟨⟨Z728,Z7435,Z728,Z728⟩,(R u117 Z1900 117),Z3413,(R (R Z5399 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5804 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1114,(R u109 Z2382 109),Z3884⟩,⟨⟨Z332,Z6150,Z332,Z332⟩,(R u32 Z1395 32),(R u117 Z2784 117),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u68 Z574 68),Z6478,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u65 Z1689 65),(R u121 Z3037 121),(R (R (R Z5150 u48 48) u106 106) u112 112)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7655,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z1974,Z3495,(R (R Z5467 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5856,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1172,Z2607,(R Z4368 u91 91)⟩,⟨⟨(R u68 Z367 68),(R Z6230 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1497 u94 94) u125 125),(R u117 Z2835 117),(R (R (R Z4883 u48 48) u78 78) u112 112)⟩,⟨⟨(R u109 Z641 109),Z6606,(R u109 Z641 109),(R u109 Z641 109)⟩,Z1787,(R Z3234 u64 64),(R (R (R Z5215 u48 48) u91 91) u112 112)⟩,⟨Z901,(R Z2078 u112 112),Z3642,(R (R Z5507 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5998,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1224,Z2678,Z4708⟩,⟨⟨Z440,Z6318,Z440,Z440⟩,Z1553,Z2907,(R Z4903 u78 78)⟩,⟨⟨(R u30 Z671 30),(R Z6685 u64 64),(R u30 Z671 30),(R u30 Z671 30)⟩,(R u4 Z1834 4),Z3331,(R Z5321 u91 91)⟩,⟨Z970,Z2196,Z3776,(R (R (R Z5690 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5776 u106 106) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1023,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3862⟩,⟨⟨Z291,Z6094,Z291,Z291⟩,Z1328,(R u117 Z2751 117),(R Z4795 u78 78)⟩,⟨⟨(R Z545 u91 91),Z6418,(R Z545 u91 91),(R Z545 u91 91)⟩,(R (R Z1604 u91 91) u96 96),(R u121 Z2979 121),Z5042⟩,⟨⟨Z734,Z7453,Z734,Z734⟩,(R u117 Z1913 117),Z3425,Z5403⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5839 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1126 u94 94),Z2421,(R Z3994 u78 78)⟩,⟨⟨(R u4 Z339 4),Z6174,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1418,(R u117 Z2789 117),(R Z4854 u78 78)⟩,⟨⟨(R u68 Z583 68),Z6502,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1720,(R Z3074 u64 64),(R (R Z5174 u48 48) u112 112)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7723,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1986,Z3505,(R (R Z5478 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5867 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1179,Z2634,Z4602⟩,⟨⟨(R u68 Z377 68),Z6246,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 (R u30 Z1502 30) 32),(R u117 Z2846 117),(R (R (R Z4887 u48 48) u78 78) u112 112)⟩,⟨⟨Z653,Z6622,Z653,Z653⟩,Z1805,(R (R Z3258 u111 111) u125 125),Z5233⟩,⟨Z914,(R u57 Z2086 57),Z3651,(R (R (R Z5544 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6018 u111 111),(R u65 Z208 65),(R u65 Z208 65)⟩,(R Z1233 u96 96),(R Z2713 u124 124),(R (R (R Z4744 u48 48) u78 78) u112 112)⟩,⟨⟨Z469,Z6334,Z469,Z469⟩,(R u32 Z1557 32),(R u121 Z2930 121),Z4935⟩,⟨⟨Z708,(R Z6991 u64 64),Z708,Z708⟩,(R u68 Z1848 68),Z3353,(R (R Z5333 u48 48) u112 112)⟩,⟨(R u4 Z980 4),(R Z2236 u111 111),Z3784,(R (R Z5718 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5743,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u4 Z990 4),(R Z2241 u111 111),Z3827⟩,⟨⟨Z243,Z6042,Z243,Z243⟩,(R u57 Z1248 57),(R Z2718 u124 124),(R Z4768 u78 78)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6354,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u32 Z1562 32),(R u121 Z2937 121),(R Z4965 u91 91)⟩,⟨⟨Z713,Z7233,Z713,Z713⟩,(R u68 Z1859 68),Z3375,(R (R (R Z5375 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5787 u106 106) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u117 Z1064 117),(R (R u109 Z2346 109) u125 125),Z3874⟩,⟨⟨Z317,Z6114,Z317,Z317⟩,(R Z1339 u94 94),(R u53 Z2758 53),(R (R (R (R Z4806 u48 48) u78 78) u91 91) u112 112)⟩,⟨⟨(R u4 Z555 4),(R Z6446 u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u32 Z1612 32),(R u57 Z3002 57),Z5072⟩,⟨⟨Z743,Z7481,Z743,Z743⟩,Z1939,Z3470,(R Z5412 u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5845 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1135,(R u121 (R u117 Z2544 117) 121),(R Z4194 u91 91)⟩,⟨⟨(R u4 Z347 4),Z6198,(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R Z1446 u96 96) u124 124),(R u53 Z2810 53),(R (R Z4862 u78 78) u106 106)⟩,⟨⟨(R u68 Z592 68),Z6515,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1761,Z3158,Z5182⟩,⟨Z882,(R Z2027 u111 111),Z3577,(R (R Z5496 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5966,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1191 32),Z2665,(R (R (R Z4664 u48 48) u112 112) u124 124)⟩,⟨⟨(R u1 Z392 1),Z6274,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 (R u30 Z1511 30) 32),(R Z2881 u64 64),(R Z4893 u78 78)⟩,⟨⟨Z659,Z6646,Z659,Z659⟩,Z1818,(R (R Z3312 u96 96) u124 124),(R (R Z5292 u48 48) u112 112)⟩,⟨Z940,(R u121 (R u109 Z2128 109) 121),Z3708,(R (R (R Z5569 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5758 u106 106) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u68 Z1006 68),Z2258,Z3833⟩,⟨⟨Z254,Z6058,Z254,Z254⟩,(R u121 Z1279 121),(R u117 Z2738 117),(R Z4783 u78 78)⟩,⟨⟨Z517,Z6378,Z517,Z517⟩,Z1593,(R u121 Z2944 121),(R (R Z5005 u48 48) u112 112)⟩,⟨⟨Z723,Z7400,Z723,Z723⟩,(R u68 Z1864 68),Z3385,(R (R Z5383 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5800 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u30 Z1087 30),Z2366,Z3881⟩,⟨⟨Z328,Z6138,Z328,Z328⟩,Z1358,(R u117 Z2781 117),(R (R (R Z4842 u48 48) u78 78) u112 112)⟩,⟨⟨(R u4 Z563 4),Z6466,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u32 Z1623 32),(R u57 Z3013 57),(R Z5101 u91 91)⟩,⟨⟨Z758,Z7579,Z758,Z758⟩,Z1965,Z3489,(R Z5430 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,Z1161,Z2581,(R (R Z4288 u48 48) u112 112)⟩,⟨⟨(R u68 Z361 68),Z6214,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1487,(R u53 Z2821 53),(R (R Z4867 u78 78) u106 106)⟩,⟨⟨(R u109 Z638 109),Z6578,(R u109 Z638 109),(R u109 Z638 109)⟩,Z1765,(R (R Z3209 u94 94) u125 125),(R (R Z5201 u48 48) u112 112)⟩,⟨Z890,(R Z2056 u48 48),Z3619,(R (R Z5500 u91 91) u124 124)⟩⟩,⟨⟨⟨Z175,Z5982,Z175,Z175⟩,Z1211,Z2671,Z4676⟩,⟨⟨(R u65 Z424 65),Z6302,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 (R u30 Z1515 30) 32),Z2904,(R (R Z4898 u78 78) u124 124)⟩,⟨⟨Z665,Z6666,Z665,Z665⟩,(R u4 Z1828 4),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z5313 u91 91)⟩,⟨Z966,Z2157,Z3756,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u68 Z1013 68),(R (R (R Z2289 u106 106) u112 112) u124 124),Z3859⟩,⟨⟨(R Z280 u78 78),Z6078,(R Z280 u78 78),(R Z280 u78 78)⟩,(R u30 Z1300 30),(R u117 Z2745 117),(R (R (R Z4792 u48 48) u78 78) u112 112)⟩,⟨⟨(R Z540 u91 91),Z6402,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R Z1600 u91 91) u96 96),(R u57 Z2951 57),(R (R (R Z5039 u48 48) u112 112) u124 124)⟩,⟨⟨Z729,Z7439,Z729,Z729⟩,(R u117 (R u109 Z1905 109) 117),Z3417,(R (R (R Z5400 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5807,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1123 u94 94),(R (R (R Z2400 u78 78) u106 106) u112 112),Z3885⟩,⟨⟨Z333,(R Z6158 u111 111),Z333,Z333⟩,Z1398,(R u117 Z2786 117),(R Z4850 u78 78)⟩,⟨⟨(R u68 Z577 68),Z6486,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u65 Z1700 65),(R u121 Z3039 121),(R (R Z5158 u48 48) u112 112)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z7681 u64 64),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z1977,Z3498,(R (R Z5468 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5859,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1176,Z2608,(R (R (R Z4562 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z371 68),Z6234,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1498 u94 94) u125 125),(R u117 Z2836 117),(R (R (R Z4884 u48 48) u78 78) u112 112)⟩,⟨⟨(R u109 Z644 109),Z6610,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1788,Z3237,(R Z5218 u91 91)⟩,⟨Z908,(R Z2080 u112 112),Z3644,(R Z5508 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6002,(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1229 u96 96),Z2680,Z4732⟩,⟨⟨Z459,Z6322,Z459,Z459⟩,(R u32 Z1554 32),Z2908,(R (R Z4914 u48 48) u112 112)⟩,⟨⟨Z705,(R Z6686 u64 64),Z705,Z705⟩,(R u4 Z1836 4),Z3339,(R (R Z5324 u91 91) u124 124)⟩,⟨(R u4 Z973 4),Z2198,Z3778,(R (R Z5691 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5778 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u53 Z1027 53),(R u109 Z2328 109),Z3864⟩,⟨⟨Z301,(R Z6098 u64 64),Z301,Z301⟩,(R Z1335 u94 94),(R (R u117 Z2752 117) u125 125),(R (R Z4796 u78 78) u124 124)⟩,⟨⟨Z546,Z6422,Z546,Z546⟩,(R u32 (R u30 Z1607 30) 32),(R u121 Z2981 121),Z5045⟩,⟨⟨Z736,Z7474,Z736,Z736⟩,(R u117 (R u109 Z1914 109) 117),Z3427,Z5404⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1127 u94 94),(R (R Z2423 u45 45) u48 48),(R (R (R Z4022 u48 48) u78 78) u112 112)⟩,⟨⟨(R u4 Z340 4),Z6178,(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R Z1441 u91 91) u96 96),Z2806,(R Z4855 u78 78)⟩,⟨⟨(R u68 Z586 68),Z6506,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1729,(R Z3075 u64 64),(R (R (R Z5175 u48 48) u112 112) u124 124)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z7726 u64 64),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z1995,Z3540,(R (R (R Z5490 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5868,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1180,Z2635,(R (R Z4652 u48 48) u112 112)⟩,⟨⟨(R u68 Z378 68),Z6250,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 (R u30 Z1503 30) 32),(R u117 Z2847 117),(R (R (R Z4888 u48 48) u78 78) u112 112)⟩,⟨⟨Z654,(R Z6626 u64 64),Z654,Z654⟩,Z1808,(R (R Z3260 u111 111) u125 125),Z5234⟩,⟨Z915,(R u121 (R u109 Z2121 109) 121),Z3675,(R (R Z5552 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6022,(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1234 u96 96),(R Z2714 u124 124),(R Z4752 u78 78)⟩,⟨⟨(R Z487 u78 78),(R Z6338 u111 111),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u32 Z1558 32),(R u121 Z2932 121),Z4936⟩,⟨⟨Z709,Z7038,Z709,Z709⟩,(R u68 Z1851 68),Z3355,Z5339⟩,⟨(R u4 Z984 4),(R Z2237 u111 111),Z3789,Z5719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17188 ok17188)
